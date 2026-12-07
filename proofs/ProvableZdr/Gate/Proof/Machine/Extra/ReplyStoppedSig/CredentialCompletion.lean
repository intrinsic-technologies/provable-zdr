import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialReturn
import ProvableZdr.Gate.LinuxLemmas.Fvpl

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame VM

/-- Credential projection for an arbitrary task, following Pid1Credentials.run and completion. -/
def TaskCredentials (tracked : Tid) (k u : KernelData) : Prop :=
  (u.task? tracked).map Task.credentials = (k.task? tracked).map Task.credentials

variable {tracked : Tid}
local notation "Kept" => TaskCredentials tracked

theorem set {k : KernelData} {tid : Tid} {old fresh : Task}
    (row : k.task? tid = some old) (credentials : fresh.credentials = old.credentials) :
    Kept k (k.setTask tid fresh) := by
  unfold TaskCredentials
  rw [task?_setTask]
  split
  · rename_i eq
    subst tid
    simp [row,credentials]
  · rfl

theorem modified (k : KernelData) (tid : Tid) (f : Task → Task)
    (same : ∀ t, (f t).credentials = t.credentials) : Kept k (k.modifyTask tid f) := by
  unfold TaskCredentials
  rw [task?_modifyTask]
  split
  · cases h : k.task? tid <;> simp_all
  · rfl

theorem run {k u} (edits : RunEdits k u) : Kept k u := by
  induction edits with
  | generated frame =>
    obtain ⟨b,eq | ⟨tid,t,trap,_,row,_,eq⟩⟩ := frame.changes
    · rw [eq]; rfl
    · rw [eq]; exact set row rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    exact modified _ _ _ (fun _ => rfl)
  | growth grow =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grow
    unfold StackGrowth.grow
    split <;> exact modified _ _ _ (fun _ => rfl)
  | syscall caller entry => exact set (TaskAt.lookup caller.toTaskAt) rfl
  | groupExit => exact Sub.KfFields.Pid1Credentials.groupExit ..
  | trans _ _ a b => exact Eq.trans b a

theorem network {s u : KernelState} {id ev es} (mi : MachineInv s) (edge : Engine.step P s (.network id ev) = .next u es) :
    Kept s.external u.external := by
  obtain ⟨sock,_,_,rfl,_⟩ := KernelFrame.accepted mi edge
  exact LinuxLemmas.Fvpl.networkResult_preserves (P := Kept s.external) _ _ _ rfl
    (fun _ _ _ h => h)

theorem scan {k u} (frame : Scan k u) : Kept k u := by
  induction frame with
  | refl => rfl
  | clearWake => exact modified _ _ _ (fun _ => rfl)
  | dequeue ready row info =>
    unfold Files.dequeueSignal
    split
    · exact Eq.trans (modified _ _ _ (fun _ => rfl)) (set row rfl)
    · exact modified _ _ _ (fun _ => rfl)
  | fatal ready ran =>
    obtain ⟨_,_,_,eq⟩ := fatal_group ready ran
    rw [eq]
    exact Sub.KfFields.Pid1Credentials.groupExit ..
  | trans _ _ first last => exact Eq.trans last first

theorem delivery {p : Machine.Platform} {s u : KernelState} {tid es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s tid es intr growth = .next u out) : Kept s.external u.external := by
  obtain ⟨v,events,frame,refresh⟩ := delivery_end ready ran
  apply Eq.trans _ (scan frame)
  simp only [Rseq.onUserReturn] at refresh
  cases check : Rseq.refreshIfNotified v.external tid with
  | error stop => rw [check] at refresh; cases stop <;> contradiction
  | ok after_ =>
    rw [check] at refresh
    cases refresh
    unfold Rseq.refreshIfNotified at check
    split at check
    · exact Files.refresh_relation Kept (fun _ => rfl) (fun a b => Eq.trans b a)
        (fun copied => by cases Procs.MemoryFrame.of_stores (.copy copied); rfl)
        (fun _ _ => modified _ _ _ (fun _ => rfl)) (fun _ _ => modified _ _ _ (fun _ => rfl)) check
    · cases check; rfl

theorem completion {s u : KernelState} {platform tid es} {r : Syscalls.Result}
    (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (ran : Engine.completeSyscall platform s tid r = .next u es) : Kept r.kernel u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    -- lean-x86: the restart-code branch is an `if unsignalledCloneRestart` of two gaps.
    split at ran <;> try first | contradiction | exact absurd ran LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
      have live : Files.DeliveryReady resumed.external := by
        refine ⟨ready.root, ?_, ready.actions⟩
        change ((r.kernel.setTask tid {c.task with phase := .user}).task? pid1).map _ = _
        rw [task?_setTask]
        split
        · subst tid
          have old := ready.init
          rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
          exact old
        · exact ready.init
      have stage : Kept r.kernel resumed.external := set (Option.get_mem c.present) rfl
      exact Eq.trans (delivery live ran) stage
  | executes ip sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first | contradiction | exact delivery ready ran | split at ran
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first | contradiction | (cases ran; first | exact (rfl : Kept _ _) | exact modified _ _ _ (fun _ => rfl)) | split at ran



end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime

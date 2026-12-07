import ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

theorem scanAt (q : Tid) {k u} (frame : Scan k u) : KeptAt q k u := by
  induction frame with
  | refl => rfl
  | clearWake => exact modifiedAt q _ _ _ (fun _ => rfl)
  | dequeue ready row info =>
    unfold Files.dequeueSignal
    split
    · exact Eq.trans (modifiedAt q _ _ _ (fun _ => rfl)) (setAt q row rfl)
    · exact modifiedAt q _ _ _ (fun _ => rfl)
  | fatal ready ran =>
    obtain ⟨_,_,_,eq⟩ := fatal_group ready ran
    rw [eq]
    exact groupExit ..
  | trans _ _ first last => exact Eq.trans last first

theorem deliveryAt (q : Tid) {p : Machine.Platform} {s u : KernelState} {tid es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s tid es intr growth = .next u out) : KeptAt q s.external u.external := by
  obtain ⟨v,events,frame,refresh⟩ := delivery_end ready ran
  apply Eq.trans _ (scanAt q frame)
  simp only [Rseq.onUserReturn] at refresh
  cases check : Rseq.refreshIfNotified v.external tid with
  | error stop => rw [check] at refresh; cases stop <;> contradiction
  | ok after_ =>
    rw [check] at refresh
    cases refresh
    unfold Rseq.refreshIfNotified at check
    split at check
    · exact Files.refresh_relation (KeptAt q) (fun _ => rfl) (fun a b => Eq.trans b a)
        (fun copied => by cases Procs.MemoryFrame.of_stores (.copy copied); rfl)
        (fun _ _ => modifiedAt q _ _ _ (fun _ => rfl)) (fun _ _ => modifiedAt q _ _ _ (fun _ => rfl)) check
    · cases check; rfl

theorem completionAt (q : Tid) {s u : KernelState} {platform tid es} {r : Syscalls.Result}
    (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (ran : Engine.completeSyscall platform s tid r = .next u es) : KeptAt q r.kernel u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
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
      have stage : KeptAt q r.kernel resumed.external := setAt q (Option.get_mem c.present) rfl
      exact Eq.trans (deliveryAt q live ran) stage
  | executes ip sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first | contradiction | exact deliveryAt q ready ran | split at ran
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first | contradiction | (cases ran; first | exact (rfl : KeptAt q _ _) | exact modifiedAt q _ _ _ (fun _ => rfl)) | split at ran


theorem completion {s u : KernelState} {platform tid es} {r : Syscalls.Result}
    (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (ran : Engine.completeSyscall platform s tid r = .next u es) : Kept r.kernel u.external :=
  completionAt pid1 ready noRestore ran

end ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials

import ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.SignalScan
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Machine.ChildKept
import ProvableZdr.Gate.Proof.Files.PrivateReturn
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Signal delivery can edit tasks, process signal state, pending execs and the CPU selection.
All remaining kernel components, including VM, VFS, pipes, sockets and clocks, are compared together. -/
def storage (k : KernelData) : KernelData :=
  {k with tasks := {}, processes := {}, pendingExecs := {}, current := none}

structure Stored (k u : KernelData) : Prop where
  fields : storage u = storage k
  limits : ∀ pid, (u.process? pid).map Process.limits = (k.process? pid).map Process.limits

namespace Stored
theorem refl (k) : Stored k k := ⟨rfl, fun _ => rfl⟩

theorem trans {k v u} (a : Stored k v) (b : Stored v u) : Stored k u :=
  ⟨b.fields.trans a.fields, fun pid => (b.limits pid).trans (a.limits pid)⟩

theorem modifyGroup (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, (f p).limits = p.limits) : Stored k (k.modifyProcess pid f) := by
  refine ⟨rfl, ?_⟩
  intro q
  rw [Procs.process?_modifyProcess]
  split
  · rename_i eq
    subst q
    cases k.process? pid <;> simp [same]
  · rfl

theorem groupExit (k : KernelData) (pid proc status members) :
    Stored k (VM.startGroupExitMembers k pid proc status members) := by
  let R (v : KernelData) := storage v = storage k ∧
    ∀ q, (v.process? q).map Process.limits = (k.process? q).map Process.limits
  have modify (v : KernelData) (id : ProcessId) (f : Process → Process) (same : ∀ p, (f p).limits = p.limits)
      (old : R v) : R (v.modifyProcess id f) :=
    ⟨old.1, fun q => ((modifyGroup v id f same).limits q).trans (old.2 q)⟩
  suffices row : R (VM.startGroupExitMembers k pid proc status members) from ⟨row.1, row.2⟩
  unfold VM.startGroupExitMembers
  change R (List.foldl _ _ members)
  apply List.foldlRecOn (motive := R)
  · let prepared := {k with pendingExecs := k.pendingExecs.filter fun t _ =>
        !((k.task? t).any (fun (member : Task) => member.process == pid))}
    exact modify prepared pid (fun p => {p with groupExit := some (proc.groupExit.getD status)})
      (fun _ => rfl) ⟨rfl, fun _ => rfl⟩
  · rintro v prior ⟨id, task⟩ _
    have next := Procs.retarget_invariant R (fun _ _ h => h) v id task (~~~task.blockedSignals) prior
    unfold Syscalls.Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' split
      all_goals dsimp only [pure]
      all_goals first
        | exact next
        | exact modify _ task.process (fun g =>
            {g with groupExit := g.groupExit <|> some (proc.groupExit.getD status)}) (fun _ => rfl) next


theorem writer {k u} (h : Stored k u) : Files.writerLimits u = Files.writerLimits k := by
  apply Prod.ext
  · have row := congrArg (fun x : KernelData => x.hostFacts.fileIdentitiesMapped) h.fields
    exact row
  · have row := h.limits .namespaceInit
    cases before : k.process? .namespaceInit <;> cases after : u.process? .namespaceInit <;>
      simp_all [Files.writerLimits]

theorem spaces {k u} (h : Stored k u) : u.spaces = k.spaces := by
  have row := congrArg KernelData.spaces h.fields
  exact row
theorem backing {k u} (h : Stored k u) : u.backing = k.backing := by
  have row := congrArg KernelData.backing h.fields
  exact row

end Stored

/-- Fatal delivery stages exit work in precisely the selected non-init group. -/
theorem fatal_group {s u : KernelState} {pid status es out}
    (ready : Files.DeliveryReady s.external)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    ∃ g, s.external.process? pid = some g ∧ pid ≠ .namespaceInit ∧ u.external =
      VM.startGroupExitMembers s.external pid g status (s.external.threadsInOrder pid) := by
  by_cases init : pid = .namespaceInit
  · subst pid
    exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init) ready.root ran).elim
  obtain ⟨task, found, identity⟩ := Option.map_eq_some_iff.mp ready.init
  have permitted : pid.requireNotGlobalInit s.external.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  rw [Files.fatal_delivery_eq] at ran
  change (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  cases group : s.external.process? pid with
  | some g =>
    rw [fatal_with_peer _ _ group (Procs.fatal_has_peer found identity init) permitted] at ran
    cases ran
    exact ⟨g, rfl, init, rfl⟩
  | none =>
    have missing (c : Syscalls.Context) (same : c.kernel = s.external) :
        (Syscalls.Exit.fatal pid status).run c = .error (.invariant "an exiting thread group is missing") := by
      unfold Syscalls.Exit.fatal
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, same, permitted,
        Syscalls.liftRequire, StateT.run_pure, Files.commit_group_eq, group]
      rfl
    simp only [Syscalls.runOutcome, missing {kernel := s.external, answers := []} rfl] at ran
    contradiction

theorem Scan.stored {k u} (scan : Scan k u) : Stored k u := by
  induction scan with
  | refl => exact .refl _
  | clearWake => exact ⟨rfl, fun _ => rfl⟩
  | @dequeue k id t _ row info =>
    unfold Files.dequeueSignal
    split
    · exact ⟨rfl, fun _ => rfl⟩
    · exact (Stored.modifyGroup k t.process (fun p => {p with sharedPending := p.sharedPending.erase info})
        (fun _ => rfl)).trans ⟨rfl, fun _ => rfl⟩
  | fatal safe edge =>
    obtain ⟨_, _, _, eq⟩ := fatal_group safe edge
    rw [eq]; exact .groupExit ..
  | trans _ _ a b => exact a.trans b

theorem Scan.unregistered {k u} (scan : Scan k u) (tid : Tid)
    (old : ∀ t, k.task? tid = some t → t.rseq = none) : ∀ t, u.task? tid = some t → t.rseq = none := by
  induction scan with
  | refl => exact old
  | clearWake =>
    intro t row
    rw [task?_modifyTask] at row
    split at row
    · rename_i eq
      subst eq
      obtain ⟨v, was, rfl⟩ := Option.map_eq_some_iff.mp row
      exact old v was
    · exact old t row
  | dequeue ready row info =>
    have kept := (privconst% ProvableZdr.Gate.Proof.Machine.ChildKept ProvableZdr.Gate.Proof.ChildKept.dequeue)
      (info := info) row
    intro t found
    obtain ⟨b, was, kept⟩ := kept.tasks tid t found
    exact kept.2.2.2.2 (old b was)
  | fatal safe edge =>
    intro t found
    obtain ⟨b, was, kept⟩ := (ChildKept.fatal_delivery safe.root (Option.map_eq_some_iff.mp safe.init) edge).tasks tid t found
    exact kept.2.2.2.2 (old b was)
  | trans _ _ a b => exact b (a old)

theorem unregistered_refresh {s u : KernelState} {tid es out}
    (inactive : ∀ t, s.external.task? tid = some t → t.rseq = none)
    (ret : Rseq.onUserReturn tid (.next s es) = .next u out) : Stored s.external u.external := by
  cases row : s.external.task? tid with
  | some t =>
    rcases Files.unregistered_user_return row (inactive t row) ret with eq | eq <;> rw [eq] <;> exact ⟨rfl, fun _ => rfl⟩
  | none =>
    simp [Rseq.onUserReturn, Rseq.refreshIfNotified, row] at ret
    obtain ⟨rfl, _⟩ := ret
    exact .refl _

theorem delivery_storage {p : Machine.Platform} {s u : KernelState} {tid es out intr growth}
    (ready : Files.DeliveryReady s.external) (inactive : ∀ t, s.external.task? tid = some t → t.rseq = none)
    (ran : Engine.deliverSignals p s tid es intr growth = .next u out) : Stored s.external u.external := by
  obtain ⟨v, events, scan, refresh⟩ := delivery_end ready ran
  exact scan.stored.trans (unregistered_refresh (scan.unregistered tid inactive) refresh)

theorem schedule_storage {s u : KernelState} {tid es}
    (ready : Files.DeliveryReady s.external) (inactive : NoRseq s)
    (step : Engine.step P s (.schedule tid) = .next u es) : Stored s.external u.external := by
  have stored {k u} (sw : Switch k u) : Stored k u := by
    rw [sw.fields]; exact ⟨rfl, fun _ => rfl⟩
  have ending := switch_end step
  generalize endEq : u.external = last at ending ⊢
  cases ending with
  | switched h => exact stored h
  | @delivered v w platform t events emitted intr h edge =>
    apply (stored h).trans (delivery_storage (h.ready ready) _ edge)
    intro task hit
    have same := h.rseq t
    rw [hit, Option.bind_some] at same
    rw [same]
    cases row : s.external.task? t with
    | none => rfl
    | some b => exact inactive t b row
  | killed h ran sel =>
    obtain ⟨_, _, _, eq⟩ := fatal_group (h.ready ready) ran
    rw [eq]; exact (stored h).trans ((Stored.groupExit ..).trans ⟨rfl, fun _ => rfl⟩)

/-- Completion with unregistered tasks preserves the handler's VM and filesystem
even when delivery stages a fatal signal. It also preserves the limits of every group. -/
theorem completion_storage {s u : KernelState} {platform tid es} {r : Syscalls.Result}
    (ready : Files.DeliveryReady r.kernel) (inactive : ∀ id t, r.kernel.task? id = some t → t.rseq = none)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (ran : Engine.completeSyscall platform s tid r = .next u es) : Stored r.kernel u.external := by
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
      have stage : Stored r.kernel resumed.external := ⟨rfl, fun _ => rfl⟩
      apply stage.trans (delivery_storage live _ ran)
      intro t found
      change (r.kernel.setTask tid {c.task with phase := .user}).task? tid = some t at found
      simp only [task?_setTask, ite_true, Option.some.injEq] at found
      subst t
      exact inactive tid c.task (Option.get_mem c.present)
  | executes ip sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first | contradiction | exact delivery_storage ready (inactive _) ran | split at ran
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first | contradiction | (cases ran; exact ⟨rfl, fun _ => rfl⟩) | split at ran

end ProvableZdr.Gate.Proof.KernelFrame

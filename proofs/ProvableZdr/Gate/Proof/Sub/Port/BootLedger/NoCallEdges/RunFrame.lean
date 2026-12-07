import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.ReceiveEndSilent
import ProvableZdr.Gate.Proof.Files.AttemptProcesses
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import ProvableZdr.Gate.LinuxLemmas.Socket

/-! # Boot ledger: the kernel frame of a PID-1 instruction

An accepted `.run` decision with PID 1 current emits no event and keeps PID 1's descriptor table,
the open files and the sockets: an instruction attempt changes only backing pages, page tables
and task phases, the `SYSCALL` issue only PID 1's phase, and a trap is rejected (init has only
default signal actions). -/

namespace ProvableZdr.Gate.Proof.Boot.K1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The kernel parts that PID 1's descriptors and socket peers read. -/
def fview (k : KernelData) :=
  ((k.task? pid1).map Task.fileTable, k.fileTables, k.openFiles, k.sockets,
    fun t => (k.task? t).isSome)

theorem fview_setPhase (k : KernelData) (tid : Tid) (t : Task) (phase)
    (found : k.task? tid = some t) :
    fview (k.setTask tid {t with phase}) = fview k := by
  simp only [fview, Prod.mk.injEq]
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · rw [task?_setTask]
    split
    · rename_i eq; subst eq; rw [found]; rfl
    · rfl
  · funext other
    rw [task?_setTask]
    split
    · rename_i eq; subst eq; rw [found]; rfl
    · rfl

theorem fview_modifyPhase (k : KernelData) (tid : Tid) (phase) :
    fview (k.modifyTask tid (fun t => {t with phase})) = fview k := by
  simp only [fview, Prod.mk.injEq]
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · rw [task?_modifyTask]
    split
    · rename_i eq; subst eq; cases k.task? pid1 <;> rfl
    · rfl
  · funext other
    rw [task?_modifyTask]
    split
    · rename_i eq; subst eq; cases k.task? tid <;> rfl
    · rfl

theorem generated_fview {k u} (frame : Files.GeneratedExternal k u) : fview u = fview k := by
  obtain ⟨back, change⟩ := frame.changes
  rcases change with rfl | ⟨tid, t, trap, _, found, _, rfl⟩
  · rfl
  · exact (fview_setPhase _ tid t _ found).trans rfl

theorem cow_fview {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) : fview u = fview k := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := ran
  rw [fview_modifyPhase]
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
  rfl

theorem stack_fview {k u : KernelData} {tid trap fails}
    (ran : Attempt.growStack? k tid trap fails = some u) : fview u = fview k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some ran
  rw [fview_modifyPhase]
  unfold StackGrowth.grow
  split <;> rfl

theorem attempt_fview {s u : KernelState} {tid}
    (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) :
    fview u.external = fview s.external :=
  Files.attempt_relation (fun k v => fview v = fview k) (fun h h' => h'.trans h)
    (fun s u tsc fault step =>
      generated_fview (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s u tsc fault step))
    cow_fview stack_fview i task ran

theorem descriptor_of_fview {s u : KernelState} (same : fview u.external = fview s.external)
    (fd : Nat) : descriptorFile? u pid1 fd = descriptorFile? s pid1 fd := by
  unfold fview at same
  simp only [Prod.mk.injEq] at same
  obtain ⟨tab, tables, opened, _, _⟩ := same
  unfold descriptorFile?
  simp only [KernelData.fileTable?, tables, opened]
  cases hu : u.external.task? pid1 <;> cases hs : s.external.task? pid1 <;>
    simp_all [bind, Option.bind]

theorem peer_of_fview {s u : KernelState} (same : fview u.external = fview s.external)
    (f : OpenFile) : installed.vsock.peer u f = installed.vsock.peer s f := by
  unfold fview at same
  simp only [Prod.mk.injEq] at same
  obtain ⟨_, _, _, socks, _⟩ := same
  rw [LinuxLemmas.peer_eq, LinuxLemmas.peer_eq]
  unfold KernelData.socketForTarget? KernelData.socket?
  rw [socks]

/-- An accepted PID-1 instruction: no events, same descriptors and socket peers. -/
theorem pid1_run_frame {s u : KernelState} {i : StepInputs} {es : List Event}
    (mi : MachineInv s) (cur : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ fview u.external = fview s.external := by
  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false] at step
  cases user : s.external.userExecution? pid1 with
  | none => rw [user] at step; contradiction
  | some task =>
    simp only [user] at step
    cases ran : Attempt.run P s task i with
    | completed next =>
      rw [ran] at step
      cases step
      exact ⟨rfl, attempt_fview i task (.inl ran)⟩
    | syscall next =>
      simp only [ran] at step
      cases callerFound : next.external.userExecution? pid1 with
      | none => rw [callerFound] at step; contradiction
      | some caller =>
        rw [callerFound] at step
        cases step
        refine ⟨rfl, ?_⟩
        have row : next.external.task? pid1 = some caller.task := Option.get_mem caller.present
        exact (fview_setPhase _ _ _ _ row).trans (attempt_fview i task (.inr (.inl ran)))
    | trap fault next =>
      simp only [ran] at step
      cases reached : next.external.taskAt? pid1 with
      | none => rw [reached] at step; contradiction
      | some ref =>
        rw [reached] at step
        obtain ⟨root, groups, threads⟩ :=
          Files.attempt_processes ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i task
            (.inr (.inr ⟨fault, ran⟩))
        obtain ⟨init, found, group, _, _⟩ := mi.pid1.pid1Process.task
        have g := threads pid1
        rw [show next.external.task? pid1 = some ref.task from Option.get_mem ref.present, found] at g
        exact ((privconst% ProvableZdr.Gate.Proof.ReceiveEndSilent
          ProvableZdr.Gate.Proof.ReceiveEndSilent.trapped_init_rejected) ref ((Option.some.inj g).trans group)
          (root.trans mi.pid1.pid1Process.rootNamespace)
          (fun p lookup => mi.defaultActions .namespaceInit p
            (by simpa only [KernelData.process?, groups] using lookup)) step).elim
    | reject | gap => rw [ran] at step; contradiction

theorem sockets_of_fview {s u : KernelState} (same : fview u.external = fview s.external)
    (t : OpenTarget) : u.external.socketForTarget? t = s.external.socketForTarget? t := by
  unfold fview at same
  simp only [Prod.mk.injEq] at same
  obtain ⟨_, _, _, socks, _⟩ := same
  unfold KernelData.socketForTarget? KernelData.socket?
  rw [socks]

theorem onlyTask_of_fview {s u : KernelState} (same : fview u.external = fview s.external)
    (only : VM.OnlyTask s pid1) : VM.OnlyTask u pid1 := by
  intro t task found
  unfold fview at same
  simp only [Prod.mk.injEq] at same
  have some := congrFun same.2.2.2.2 t
  rw [found] at some
  cases hs : s.external.task? t with
  | none => rw [hs] at some; cases some
  | some old => exact only t old hs

end ProvableZdr.Gate.Proof.Boot.K1

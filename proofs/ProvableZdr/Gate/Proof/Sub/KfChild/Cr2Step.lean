import ProvableZdr.Gate.Proof.Sub.KfChild.Cr2Exec
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.Fields.Seccomp
import LinuxUserProofs.Step.Growth
import LinuxUserProofs.Step.Tasks
import ProvableZdr.Gate.Proof.JointHistory
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.LoadInit

/-! # Every accepted step keeps every saved fault address at 0

`Engine.trapped` is the only writer of `Task.signalFault`, in its handler branch, which default
dispositions rule out (`accepted_trap_groupExit`). Every other step keeps a task's record or
copies one: fork copies the parent's (`Procs.ForkRows.fault`), exec keeps the caller's
(`Installed`), and the handlers, exit stages and retries keep each surviving task's
(`HandlerTasks`, `Departs.taskRows`, `Resume.Resumed.tasks`). Signal delivery, syscall completion
and a switch keep every record (`FaultRows`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-! ## The loader -/

private theorem loader_clear {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    ∃ t, s.external.task? pid1 = some t ∧ t.signalFault.cr2 = 0 := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  exact ⟨_, rfl, rfl⟩

/-- The loader's only task inherits the default fault record. -/
theorem boot_clear {b s} (loaded : sBoot installed gateElf b = some s) : Clear s.external := by
  intro tid task found
  have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have init : tid = pid1 := by simpa using (ProcessDomain.boot loaded).task tid member
  subst init
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    obtain ⟨t, at1, zero⟩ := loader_clear (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) loaded
    cases Option.some.inj (at1.symm.trans found)
    exact zero

/-! ## Page-fault retries (as in `LinuxUserProofs.Process.TrapHistory`, which the main proof does not build) -/

private theorem phase_only (k : KernelData) (tid other : Tid) :
    ((k.modifyTask tid fun t => {t with phase := .user}).task? other).map Task.signalFault =
      (k.task? other).map Task.signalFault := by
  rw [task?_modifyTask]
  split
  · subst other
    cases k.task? tid <;> rfl
  · rfl

private theorem repairWrite_faults {k u : KernelData} {tid : Tid} {trap : Trap}
    (repair : Attempt.repairWrite? k tid trap = some u) : FaultRows.Same k u := by
  intro other
  unfold Attempt.repairWrite? at repair
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repair
  obtain ⟨_, _, t, _, _, _, _, _, copy, copied, rfl⟩ := repair
  rw [phase_only]
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copied
  rfl

private theorem growStack_faults {k u : KernelData} {tid : Tid} {trap : Trap} {fails : Bool}
    (growth : Attempt.growStack? k tid trap fails = some u) : FaultRows.Same k u := by
  intro other
  obtain ⟨_, _, t, start, count, perm, kind, _, _, rfl⟩ := growStack?_eq_some growth
  rw [phase_only]
  unfold StackGrowth.grow
  split <;> rfl

/-! ## Run -/

private theorem attempt {s u : KernelState} {tid} (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) : Clear s.external → Clear u.external := by
  apply Files.attempt_relation (fun k v => Clear k → Clear v) (fun a b => b ∘ a) _ _ _ i task ran
  · intro s v tsc fault step old
    obtain ⟨b, change⟩ := (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s v tsc fault step).changes
    rcases change with eq | ⟨tid, t, trap, _, found, _, eq⟩ <;> rw [eq]
    · exact old
    · exact FaultRows.Same.clear (k := {s.external with backing := b})
        (FaultRows.set_task _ tid {t with phase := .trapped trap} found rfl) old
  · intro k v tid trap repaired old
    exact (repairWrite_faults repaired).clear old
  · intro k v tid trap fails grown old
    exact (growStack_faults grown).clear old

theorem run_clear {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) (old : Clear s.external) : Clear u.external := by
  rcases Files.run_relation_or_trapped (fun k v => Clear k → Clear v)
      attempt (fun caller entry prev old => FaultRows.Same.clear
        (FaultRows.set_task _ _ {caller.task with phase := .syscall entry} (Option.get_mem caller.present) rfl)
        (prev old)) step with
    kept | ⟨tid, task, mid, trap, ref, _, _, ran, _, kept, edge⟩
  · exact kept old
  · obtain ⟨proc, sig, _, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    exact (FaultRows.group_exit _ _ proc _ _).clear (kept old)

/-! ## Reply -/

private theorem grows_sockets {k v : KernelData} (growth : KernelFrame.Grows k v)
    (old : OnlyVsockSockets k) : OnlyVsockSockets v := by
  induction growth with
  | refl => exact old
  | grow _ id start count region _ ih =>
    exact fun sid sock got => ih sid sock (KernelFrame.grow_socket _ id start count _ _ sid ▸ got)

private theorem device_clear {nr a k u} (sockets : OnlyVsockSockets k)
    (device : KernelFrame.Device nr a k u) (old : Clear k) : Clear u := by
  obtain ⟨before, after, grows, body, quiet⟩ := device
  have c0 : Clear before := (FaultRows.Same.of_tasks grows.quiet.tasks).clear old
  have socks : OnlyVsockSockets before := grows_sockets grows sockets
  apply (FaultRows.Same.of_tasks quiet.tasks).clear
  cases body with
  | dup h =>
    rcases h with rfl | ⟨table, caller, d, _, _, _, rfl | ⟨released, es, rel⟩⟩
    · exact c0
    · exact FaultRows.Same.clear (k := before) (FaultRows.Same.of_tasks rfl) c0
    · have q := Quiet.releaseChecked (k := before.modifyFileTable caller.fileTable _)
        (fun id s got => socks id s got) rel
      exact (FaultRows.Same.of_tasks q.tasks).clear ((FaultRows.Same.of_tasks rfl).clear c0)
  | socket h =>
    rcases h with st | ⟨mid, caller, fd, file, sockets', st, _, rfl⟩
    · exact (FaultRows.Same.of_tasks st.tasks).clear c0
    · exact FaultRows.Same.clear (k := mid) (FaultRows.Same.of_tasks rfl)
        ((FaultRows.Same.of_tasks st.tasks).clear c0)
  | pipe h =>
    rcases h with q | ⟨mid, caller, fd1, fd2, f1, f2, pipes, q, _, rfl⟩
    · exact (FaultRows.Same.of_tasks q.tasks).clear c0
    · exact FaultRows.Same.clear (k := mid) (FaultRows.Same.of_tasks rfl)
        ((FaultRows.Same.of_tasks q.tasks).clear c0)
  | arch h =>
    rcases h with handled | ⟨tid, task, entry, _, found, rfl⟩
    · exact rows_clear handled.tasks c0
    · exact (FaultRows.set_task _ _ {task with phase := .syscall entry} found rfl).clear c0

private theorem fork_clear {k u : KernelData} (frame : ForkRows.Frame k u) (old : Clear k) : Clear u := by
  cases frame with
  | unchanged => exact old
  | @allocated u id parent child group newGroup other found _ _ rows =>
    intro q task hit
    rw [rows.task?_eq] at hit
    split at hit
    · cases hit
      rw [rows.fault]
      exact old pid1 parent found
    · split at hit
      · -- The caller's settled row (`forkSettled`, lean-x86) keeps its fault state.
        obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp hit
        exact old q y was
      · exact old q task hit

theorem reply_clear {s u : KernelState} {answers es} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (old : Clear s.external) : Clear u.external := by
  have ready0 := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  cases KernelFrame.reply mi step with
  | syscall call r pending ran done_ allowed kept ready noRestore init common fork openRows
      ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
    have mid : Clear r.kernel := by
      rcases child_reply_census_split _ allowed with closed | field | rest
      · exact rows_clear (common closed).tasks old
      · exact device_clear mi.sockets (devices field) old
      · simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at rest
        rcases rest with o | f | e | x
        · exact (FaultRows.Same.of_tasks (openRows (BitVec.eq_of_toNat_eq o)).1).clear old
        · exact fork_clear (fork (BitVec.eq_of_toNat_eq f)) old
        · exact exec_clear mi call (BitVec.eq_of_toNat_eq e) ran old
        · exact rows_clear (exitGroup (BitVec.eq_of_toNat_eq x)).taskRows old
    exact (FaultRows.complete ready noRestore done_).clear mid
  | exit r current found phase ran done_ stage release notify stored timers outcome after =>
    exact (FaultRows.complete (stage.ready ready0) outcome.1 done_).clear (rows_clear stage.taskRows old)
  | @start tid task ctx addr r current found phase ran done_ stores noStore started tasks groups
      stored timers rows =>
    have mid := rows_clear started.tasks old
    have live := (started.started tid).2 ready0
    exact ((FaultRows.modify_task r.kernel tid (fun t => {t with phase := .user}) (fun _ => rfl)).trans
      (FaultRows.delivery live done_)).clear mid

/-! ## The other decisions -/

theorem resume_clear {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) (old : Clear s.external) :
    Clear u.external := by
  obtain ⟨_, _, _, _, _, _, _, _, _, made, _⟩ := (KernelFrame.resume mi step).trace
  exact rows_clear made.tasks old

theorem schedule_clear {s u : KernelState} {tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) (old : Clear s.external) :
    Clear u.external :=
  (FaultRows.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).clear old

/-- Every accepted step from a state satisfying `MachineInv` keeps every saved fault address at 0. -/
theorem step_clear {s u : KernelState} {d es} (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (old : Clear s.external) : Clear u.external := by
  cases d with
  | run inputs => exact run_clear mi step old
  | reply answers => exact reply_clear mi step old
  | resume tid answers => exact resume_clear mi step old
  | schedule tid => exact schedule_clear mi step old
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | network id event =>
    have same := congrArg LinuxUserProofs.EngineProjection.EngineSocketView.machine
      (LinuxUserProofs.EngineProjection.network_view step)
    have tasks : u.external.tasks = s.external.tasks :=
      congrArg (fun k => k.external.tasks) same
    exact (FaultRows.Same.of_tasks tasks).clear old
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

end ProvableZdr.Gate.Proof.Sub.KfChild

import ProvableZdr.Gate.Proof.Machine.Extra.ChildSignalRow
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRun
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentialRet
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitArgs
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- While the same entry is blocked or interrupted, the reporter keeps
its caller word, status fd, marker arguments and physical byte. -/
theorem SavedOperands.of_saved {s u tid p} (old : SavedOperands s tid p)
    (same : taskResume? u tid = taskResume? s tid) (bytes : ∀ a, taskByte u tid a = taskByte s tid a) :
    SavedOperands u tid p := by
  refine ⟨?_,?_,?_,?_,old.markerArgs.of_saved same,?_⟩
  · simpa only [DupNumber,same] using old.dupNumber
  · simpa only [ServiceNumbers,ServiceNumber,same] using old.serviceNumbers
  · simpa only [ReporterFd,same] using old.reporterFd
  · simpa only [ReporterReturn,same,taskBytes,bytes] using old.reporterReturn
  · simpa only [MarkerByte,same,bytes] using old.markerByte

theorem reporter_of_park {s u : KernelState} {tid p j} (old : Holds rules tid p (.reporter j) s)
    (same : taskResume? u tid = taskResume? s tid) (byte : ∀ a, taskByte u tid a = taskByte s tid a)
    (block : BlockedAt u tid p) (rows : SetupTable u tid j.val ∧ SetupChannels u tid p j.val) :
    Holds rules tid p (.reporter j) u := by
  have region : ∀ t, taskResume? u tid = some t → InRegion u tid failPcs failWrappers t := by
    simpa only [same,InRegion,taskBytes,byte] using old.1.1.1
  have load : ReporterLoad u tid p := by simpa only [ReporterLoad,same,taskBytes,byte] using old.1.1.2
  exact ⟨⟨⟨region,load⟩,fun _ => block⟩,⟨fun t ht =>
    ⟨rows.1,.inr (.inr (.inr (region t ht))),rows.2.cwd,rows.2.input,rows.2.output,rows.2.status,rows.2.flag⟩,load⟩⟩

theorem reporter_entry {s : KernelState} {tid p j} (svc : ChildService) (side : svc.region = .reporter)
    (old : Holds rules tid p (.reporter j) s) {r : Resume} (atTask : taskResume? s tid = some r) (pending : r.pending = true)
    (number : (Engine.syscallNumber r.ctx).toNat = svc.wrapper.nr) : r.pc = svc.wrapper.sys + 2 := by
  rcases old.1.1.1 r atTask with ⟨bad,_⟩ | ⟨w,mem,_,_,_,⟨bad,_⟩ | ⟨_,ip,nr⟩⟩
  · simp [pending] at bad
  · simp [pending] at bad
  · have n : ((r.ctx.get .rax).setWidth 32).toNat = svc.wrapper.nr := by
      simpa only [Engine.syscallNumber,BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using number
    have unique : ∀ a ∈ failWrappers, ∀ w ∈ failWrappers, w.nr = a.nr → w.sys = a.sys := by decide +kernel
    have member : svc.wrapper ∈ failWrappers := by simpa only [side,WrapperRegion.wrappers] using svc.member
    rw [ip,unique _ member w mem (nr.symm.trans n)]

theorem pause_entry {s : KernelState} {tid p j} (old : Holds rules tid p (.reporter j) s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 34) :
    call.entry.returnPoint.rip = 0x4001b6 := by
  let r : Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have atTask : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  exact BitVec.toNat_inj.mp (reporter_entry .pause rfl old atTask rfl (by change (Engine.syscallNumber call.entry.context).toNat = _; rw [number]; rfl))

/-- A pause reply releases the CPU, leaving the same child parked on its
pause entry. Both rseq branches of the model preserve its resources. -/
theorem pause_reply_row {s u : KernelState} {tid p j answers es}
    (old : Holds rules tid p (.reporter j) s) (mi : MachineInv s) {call : KernelData.PendingSyscall s.external tid}
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 34)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Holds rules tid p (.reporter j) u ∧ taskResume? u tid = taskResume? s tid ∧
      (∀ a, taskByte u tid a = taskByte s tid a) ∧ u.external.current = none ∧
      ∃ task, u.external.task? tid = some task ∧ task.phase = .blocked call.entry .pause := by
  have ip := pause_entry old call nr
  have allow : Engine.seccompVerdict s.external call = .allow := by
    simp [Engine.seccompVerdict,mi.seccomp tid call.task (Option.get_mem call.present)]
  have accepted := step
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,allow,nr] at accepted
  cases run : Syscalls.execute s.external 34 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | error stop => rw [run] at accepted; cases stop <;> contradiction
  | ok result =>
    rw [run] at accepted
    obtain ⟨eq,blocked⟩ := KernelFrame.pause_kernel call run
    let t := {call.task with phase := Task.Phase.blocked call.entry .pause}
    let k := s.external.setTask tid t
    have cases_ : u.external = {k with current := none} ∨ u.external = {Rseq.scheduleRefreshFor k tid with current := none} := by
      simp only [Engine.completeSyscall,blocked,Rseq.guardTransition] at accepted
      rw [eq] at accepted
      repeat' first | contradiction | (cases accepted; first | exact .inl rfl | exact .inr rfl) | split at accepted
    obtain ⟨_,source,sys⟩ := pendingSyscall_lookup call
    have kt : k.task? tid = some t := by simp [k,task?_setTask]
    have finish (after : Task) (hit : u.external.task? tid = some after) (phase : after.phase = .blocked call.entry .pause)
        (space : after.space = call.task.space) (files : after.fileTable = call.task.fileTable) (fs : after.fsContext = call.task.fsContext)
        (current : u.external.current = none) (spaces : u.external.spaces = s.external.spaces) (back : u.external.backing = s.external.backing)
        (tables : u.external.fileTables = s.external.fileTables) (opened : u.external.openFiles = s.external.openFiles)
        (contexts : u.external.fsContexts = s.external.fsContexts) :
        Holds rules tid p (.reporter j) u ∧ taskResume? u tid = taskResume? s tid ∧
          (∀ a, taskByte u tid a = taskByte s tid a) ∧ u.external.current = none ∧ ∃ task, u.external.task? tid = some task ∧ task.phase = .blocked call.entry .pause := by
      let r : Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
      have entry : taskResume? s tid = some r := by simp [taskResume?,source,sys,r]
      have same : taskResume? u tid = taskResume? s tid := by rw [entry]; simp [taskResume?,hit,phase,r]
      have byte (a : Nat) : taskByte u tid a = taskByte s tid a := by
        simp only [taskByte,hit,source,Option.bind_eq_bind,Option.bind_some,space,KernelData.space?,spaces,back]
      have wait : BlockedAt u tid p := by
        intro v e w hv he
        cases Option.some.inj (hit.symm.trans hv)
        obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (phase.symm.trans he)
        exact .inl ⟨ip,nr,rfl⟩
      have rows := resources_of_task (u := u) (fun v hv => by
        cases Option.some.inj (source.symm.trans hv); exact ⟨after,hit,files,fs⟩)
        tables opened contexts (old.2.1 r entry).1 (SetupChannels.of_row old.2.1 entry)
      exact ⟨reporter_of_park old same byte wait rows,same,byte,current,after,hit,phase⟩
    rcases cases_ with h | h
    · exact finish t (h ▸ kt) rfl rfl rfl rfl (by rw [h] <;> rfl) (by rw [h] <;> rfl)
        (by rw [h] <;> rfl) (by rw [h] <;> rfl) (by rw [h] <;> rfl)
        (by rw [h] <;> rfl)
    · have final : u.external.task? tid = some (Rseq.scheduleRefresh t) := by
        rw [h]
        change (Rseq.scheduleRefreshFor k tid).task? tid = _
        simp [Rseq.scheduleRefreshFor,task?_modifyTask,kt]
      exact finish (Rseq.scheduleRefresh t) final rfl rfl rfl rfl (by rw [h] <;> rfl)
        (by rw [h] <;> rfl) (by rw [h] <;> rfl) (by rw [h] <;> rfl)
        (by rw [h] <;> rfl) (by rw [h] <;> rfl)

end ProvableZdr.Gate.Proof.Extra.ChildTrack

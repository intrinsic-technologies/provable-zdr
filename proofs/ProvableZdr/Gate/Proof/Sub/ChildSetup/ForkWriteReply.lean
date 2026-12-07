import ProvableZdr.Gate.Proof.Pid1Prov.ForkFill
import ProvableZdr.Gate.Contracts.Launch.ForkReply

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Recover the raw write from an accepted input-write reply. PID 1 sees exactly its
return value and the syscall completion preserves every pipe. -/
private theorem inputWrite_reply_tables {h s w u es answers input fd count} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pend : Launch.PendingPipeWrite input fd count s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ mid : Context, (Write.execute ⟨BitVec.ofNat 32 fd,0x447bb0,count⟩).run
        ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = .ok (.returns (u.regValue .rax),mid) ∧
      u.external.pipes = mid.kernel.pipes ∧
      (u.external.task? pid1).map Task.fileTable = (s.external.task? pid1).map Task.fileTable := by
  obtain ⟨c,pending,nr,a1,a2,a3,_⟩ := pend.call
  obtain ⟨r,dispatch,done_⟩ := launch_reply_dispatch inv pending step
  have handler : catalog.lookup 1 = some (fun raw => growingStacks (Write.execute (Write.Arguments.decode raw))) := rfl
  have args : Write.Arguments.decode (Engine.syscallArguments c.entry.context) =
      ⟨BitVec.ofNat 32 fd,0x447bb0,count⟩ := by
    unfold Write.Arguments.decode
    rw [a1,a2,a3]
    congr 1
    apply BitVec.eq_of_toNat_eq; have := pend.pipe0.fd0Lt; simp [BitVec.toNat_ofNat]
  unfold Syscalls.execute at dispatch
  rw [nr,handler] at dispatch
  dsimp only at dispatch
  rw [args] at dispatch
  let ctx : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let body := Write.execute ⟨BitVec.ofNat 32 fd,0x447bb0,count⟩
  have frame := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.pipe_write_bss_outcome)
    inv (call := c) pend.countPos pend.pipe0 {ctx with failedGrowths := some []} rfl rfl
  have grow := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.growingStacks_single_prep)
    body ctx frame.1
  cases raw : body.run {ctx with failedGrowths := some []} with
  | error e =>
    exact ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.runOutcome_err)
      ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.withDriverRelease_err)
        (grow.1 e raw)) dispatch).elim
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    obtain ⟨ev,cur,tasks,_,_,_,_,_,safe,_,v,rfl,_⟩ := frame.2 out mid raw
    have selected := cur.trans c.selected
    have old : s.external.task? pid1 = some c.task := Option.get_mem c.present
    have present : mid.kernel.task? pid1 = some c.task := by
      simpa only [KernelData.task?,tasks] using old
    have ran := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.withDriverRelease_noop_returns)
      (grow.2 _ mid raw) safe.allKvmReferenced ⟨c.task,by simp [KernelData.currentTask?,selected,present]⟩
    have result := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.runOutcome_returns)
      (mid := {mid with failedGrowths := none}) ran dispatch
    change r = ⟨.returns v,mid.kernel,mid.events⟩ at result
    rw [result,ev] at done_
    obtain ⟨returned,_⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
      ProvableZdr.Gate.Proof.Launch.completeSyscall_return_prep) inv mi selected present done_
    refine ⟨mid,?_,by rw [returned]; rfl,?_⟩
    · rw [returned,(privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.returned_rax)]
    · rw [old,returned]
      simp [VM.returned, task?_setTask]

theorem inputWrite_reply {h s w u es answers input fd count} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pend : Launch.PendingPipeWrite input fd count s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ mid : Context, (Write.execute ⟨BitVec.ofNat 32 fd,0x447bb0,count⟩).run
        ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = .ok (.returns (u.regValue .rax),mid) ∧
      u.external.pipes = mid.kernel.pipes := by
  obtain ⟨mid,raw,pipes,_⟩ := inputWrite_reply_tables inv mi pend step
  exact ⟨mid,raw,pipes⟩

/-- A write to the launch input pipe retains all exact PID-1 pipe descriptions. -/
theorem inputWrite_reply_files {h s w u es answers input fd count}
    (inv : Invariant installed h s w) (mi : MachineInv s) (pend : Launch.PendingPipeWrite input fd count s)
    (step : Engine.step P s (.reply answers) = .next u es) {n f id}
    (held : descriptorFile? s pid1 n = some f) (pipe : f.target = .pipe id) :
    descriptorFile? u pid1 n = some f := by
  obtain ⟨_,_,_,task⟩ := inputWrite_reply_tables inv mi pend step
  obtain ⟨⟨g,mapped⟩,tables⟩ := Launch.pipe_write_reply_step_files inv mi pend step
  obtain ⟨c,_⟩ := pend.call
  have before : s.external.task? pid1 = some c.task := Option.get_mem c.present
  cases after : u.external.task? pid1 with
  | none => simp [before,after] at task
  | some t =>
    have tid : t.fileTable = c.task.fileTable := by simpa [after,before] using task
    simp only [descriptorFile?,before,after,Option.bind_eq_bind,Option.bind_some,
      KernelData.fileTable?,tables,tid,Option.bind_eq_some_iff] at held ⊢
    obtain ⟨table,got,entry,slot,file⟩ := held
    refine ⟨table,got,entry,slot,?_⟩
    rw [mapped]
    exact (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
      ProvableZdr.Gate.Proof.Launch.mapEpolls_get?_pipe) _ _ file pipe

end ProvableZdr.Gate.Proof.Sub.ChildSetup

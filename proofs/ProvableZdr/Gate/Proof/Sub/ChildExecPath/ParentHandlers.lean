import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentWrite
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentTime
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRandom
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentMmap
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentIoctl
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentKill
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentOpen
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentConnect
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileRows
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkEmpty

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Extra

/-- The measured PID-1 census covers every initial syscall reply within
the recorded lifetime. The monitor excludes a second fork at entry. -/
theorem parent_handler_memory {h s w tid answers r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (live : outstandingChild h = some tid) (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentFileMemory s.external r.kernel := by
  have mi := src.machine
  have pk := (src.extra.prefixData mi).bssValid
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending row phase
  have allowed := regs.1.allowed
  by_cases admin : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33,34,41,117,119]
  · obtain ⟨same,pages⟩ := SameMemory.handler mi call admin ran
    exact .of_parent (.of_same pages same)
  have cases_ : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,2,9,16,42,57,61,62,228,230,293,318] := by
    revert admin
    exact (by decide : ∀ n ∈ ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat),
      n ∉ [3,33,34,41,117,119] → n ∈ [0,1,2,9,16,42,57,61,62,228,230,293,318]) _ allowed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases_
  rcases cases_ with nr|nr|nr|nr|nr|nr|nr|nr|nr|nr|nr|nr|nr
  · exact .of_parent (parent_read_handler mi pk call (BitVec.toNat_inj.mp nr) ran)
  · exact parent_write_handler mi pk call (BitVec.toNat_inj.mp nr) ran
  · exact parent_open_handler mi pk call (BitVec.toNat_inj.mp nr) ran
  · exact .of_parent (parent_mmap_handler inv src call (BitVec.toNat_inj.mp nr) ran)
  · exact .of_parent (parent_ioctl_handler mi pk call (BitVec.toNat_inj.mp nr) ran)
  · exact .of_parent (parent_connect_handler mi pk call (BitVec.toNat_inj.mp nr) ran)
  · have empty := ChildTrack.empty_at_pending_fork inv mi src.extra.transfers src.prefixMachine call (BitVec.toNat_inj.mp nr)
    cases live.symm.trans empty
  · exact .of_parent (parent_wait_handler mi pk call (BitVec.toNat_inj.mp nr) ran)
  · exact .of_parent (parent_kill_handler inv mi call (BitVec.toNat_inj.mp nr) ran)
  · exact .of_parent (parent_time_handler mi pk call (.inl (BitVec.toNat_inj.mp nr)) ran)
  · exact .of_parent (parent_time_handler mi pk call (.inr (BitVec.toNat_inj.mp nr)) ran)
  · exact .of_parent (parent_pipe2_handler mi pk call (BitVec.toNat_inj.mp nr) ran)
  · exact .of_parent (parent_random_handler mi pk call (BitVec.toNat_inj.mp nr) ran)

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

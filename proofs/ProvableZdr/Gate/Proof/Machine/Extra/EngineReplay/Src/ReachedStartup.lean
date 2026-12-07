import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedEvent
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkPackets

/-! # musl's two startup calls at a pending site

`set_tid_address` and `arch_prctl(ARCH_SET_FS)` pointwise: the standalone step is the startup
call's own (`StartupCall.step`), so the event latch comes from its return and the main proof
`startup_pair` closes the reply. No site fact beyond the paired pending contexts is read. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

/-- A startup call pairs at a pending site of a launch. -/
theorem startupReply {b req weights run loaded j s jt st e past answers finish events}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSite run j s jt st e) (call : StartupCall e)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  have bounded : run.tid.val ≤ pidMaxLimit := Nat.le_of_lt launch.2.1.child.2.1
  have empty : answers = [] := by
    have js := call.step site.joint bounded answers
    by_cases none_ : answers = []
    · exact none_
    · rw [js,ite_eq_right none_] at actual
      cases actual
  have ss := call.step site.solo bounded answers
  rw [ite_eq_left empty] at ss
  have current : (call.kernel s.external run.tid st).current = some run.tid := by
    cases call <;> exact site.solo.current
  exact startup_pair site call bounded
    (eventOfSavedReturn (k := call.kernel s.external run.tid st) (t := call.task st) (saved := call.entry)
      (v := call.value run.tid) launch ready site hist live current ss) actual

/-- `set_tid_address` at a pending site. -/
theorem setTidAddressHandler {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (ready : Sub.GenModel.EngineUserReady) : ReplyHandler run loaded Llama2c.SYS_set_tid_address := by
  intro j s jt st e answers finish events past site nr hist live actual
  exact startupReply launch ready site
    (.setTid ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr))) hist live actual

/-- The engine rule for `arch_prctl` fixes the option to `ARCH_SET_FS`. -/
theorem archSetFsOption {args : RawArguments}
    (ok : Llama2c.argsOk Llama2c.SYS_arch_prctl args = true) :
    args.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by
  have h : args.arg1 = Llama2c.ARCH_SET_FS := by
    simpa [Llama2c.argsOk,Llama2c.SYS_arch_prctl,Llama2c.SYS_read,Llama2c.SYS_write,Llama2c.SYS_open,
      Llama2c.SYS_close,Llama2c.SYS_lseek,Llama2c.SYS_mmap,Llama2c.SYS_mprotect,Llama2c.SYS_munmap,
      Llama2c.SYS_brk,Llama2c.SYS_ioctl,Llama2c.SYS_readv,Llama2c.SYS_writev] using ok
  rw [h]
  rfl

/-- `arch_prctl` at a pending site: the base selects the return path. -/
theorem archPrctlHandler {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (ready : Sub.GenModel.EngineUserReady) : ReplyHandler run loaded Llama2c.SYS_arch_prctl := by
  intro j s jt st e answers finish events past site nr hist live actual
  have args := site.call.args
  rw [nr] at args
  have mask : e.context.get .rax &&& 0xffffffff = ArchPrctl.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  by_cases valid : (Engine.syscallArguments e.context).arg2.toNat < Syscalls.Memory.Range.taskSize
  · exact startupReply launch ready site (.setFS mask (archSetFsOption args) valid) hist live actual
  · exact startupReply launch ready site (.refusedFS mask (archSetFsOption args) (Nat.le_of_not_lt valid))
      hist live actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

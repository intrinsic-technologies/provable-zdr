import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EnabledAtSource
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.PairAtSource

/-! # H8: the reply-handler table at a reached site

`ReplyHandlersSrc run loaded` holds one reached-site handler (`ReplyHandlerSrc`) for each number
of `Llama2c.allowedNumbers` other than `exit_group`. It is the reached-site form of the main proof
bundle `ReplyHandlers` (`ProvableZdr.Gate.TraceProofs.ChildReplySite`): a handler here reads the site's origin,
descriptor targets and input pipe, which a bare `ChildSyscallSite` does not carry.

A table at every launch is `ReachedReplyDispatch`, the hypothesis of the paired reply
(`engineReplyPairOfReached`) and of the enabled run (`engineRunEnabledOfReached`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- One reached-site handler per number of `Llama2c.allowedNumbers` other than `exit_group`. -/
structure ReplyHandlersSrc (run : ChildRun) (loaded : KernelState) : Prop where
  read : ReplyHandlerSrc run loaded Llama2c.SYS_read
  write : ReplyHandlerSrc run loaded Llama2c.SYS_write
  open_ : ReplyHandlerSrc run loaded Llama2c.SYS_open
  close : ReplyHandlerSrc run loaded Llama2c.SYS_close
  lseek : ReplyHandlerSrc run loaded Llama2c.SYS_lseek
  mmap : ReplyHandlerSrc run loaded Llama2c.SYS_mmap
  mprotect : ReplyHandlerSrc run loaded Llama2c.SYS_mprotect
  munmap : ReplyHandlerSrc run loaded Llama2c.SYS_munmap
  brk : ReplyHandlerSrc run loaded Llama2c.SYS_brk
  ioctl : ReplyHandlerSrc run loaded Llama2c.SYS_ioctl
  readv : ReplyHandlerSrc run loaded Llama2c.SYS_readv
  writev : ReplyHandlerSrc run loaded Llama2c.SYS_writev
  archPrctl : ReplyHandlerSrc run loaded Llama2c.SYS_arch_prctl
  setTidAddress : ReplyHandlerSrc run loaded Llama2c.SYS_set_tid_address

/-- The handler of an allowed number other than `exit_group`. -/
theorem ReplyHandlersSrc.dispatch {run loaded} (handlers : ReplyHandlersSrc run loaded) {n : Nat}
    (allowed : n ∈ Llama2c.allowedNumbers) (notExit : n ≠ Llama2c.SYS_exit_group) :
    ReplyHandlerSrc run loaded n := by
  simp only [Llama2c.allowedNumbers, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact handlers.read
  · exact handlers.write
  · exact handlers.open_
  · exact handlers.close
  · exact handlers.lseek
  · exact handlers.mmap
  · exact handlers.mprotect
  · exact handlers.munmap
  · exact handlers.brk
  · exact handlers.ioctl
  · exact handlers.readv
  · exact handlers.writev
  · exact handlers.archPrctl
  · exact handlers.setTidAddress
  · exact (notExit rfl).elim

/-- A table at each launch, the family `ReachedReplyDispatch` quantifies over. -/
def ReachedReplyTable : Prop :=
  ∀ {b req weights run loaded}, runqLaunch gateElf b req weights run loaded → ReplyHandlersSrc run loaded

/-- H8 in the form its two consumers take. -/
theorem reachedReplyDispatchOfTable (table : ReachedReplyTable) : ReachedReplyDispatch :=
  fun launch _ allowed notExit => (table launch).dispatch allowed notExit

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

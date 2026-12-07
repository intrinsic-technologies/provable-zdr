import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! Own-history frame premises shared by the site proofs and their crypto callers. Both are
projections of the single history induction's record (`Invariant.extra`): the live return slots
(`liveFrames`) and the history-aligned stack at a selected gate RET (`stack`). -/

namespace ProvableZdr.Gate.Proof.ZdrInstance

/-- The return slots of the invariant's own call stack are live (`InvariantExtra.liveFrames`). -/
theorem pid1LiveFramesOwn : Coverage.Pid1LiveFramesOwn := fun inv => inv.extra.liveFrames

/-- At a selected gate RET the head slot of the own call stack is RSP: the record's
`StackSwitchR12` alignment at the visible context, read at the RET row. -/
theorem pid1RetAlignedOwn : Receive.Pid1RetAlignedOwn := fun inv active lo hi opcode =>
  (privconst% ProvableZdr.Gate.Census.StackAligned
    ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) inv.extra.stack.toSS inv active lo hi opcode

end ProvableZdr.Gate.Proof.ZdrInstance

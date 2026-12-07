import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrLeg
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrBounds
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrStores

/-! The text-string decoder contract at the two document key sites. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Tstr

private theorem textSteps : PostSteps := by
  intro C F q notRet
  cases q
  case p0bd => exact (notRet rfl).elim
  case loop => exact loop_post
  case p078 => exact step_078 F
  case p07d => exact step_07d
  case p07f => exact step_07f
  case p084 => exact step_084
  case p086 => exact step_086
  case p088 => exact step_088 F
  case p08d => exact step_08d F
  case p08f => exact step_08f F
  case p094 => exact step_094 F
  case p098 => exact step_098 F
  case p09c => exact step_09c
  case p09f => exact step_09f
  case p0a2 => exact step_0a2 F
  case p0a5 => exact step_0a5
  case p0be => exact step_0be
  case p0c1 => exact step_0c1 F
  case p0c4 => exact step_0c4
  case p0ca => exact step_0ca F
  case p0cd => exact step_0cd
  case p0d3 => exact step_0d3 F
  case p0d6 => exact step_0d6
  case p0a7 => exact step_0a7 F
  case p0ad => exact step_0ad F
  case p295 => exact step_295 F
  case p0ab => exact step_0ab
  case p299 => exact step_299
  case p0b0 => exact step_0b0
  case p0da => exact step_0da F
  case p28c => exact step_28c F
  case p290 => exact step_290
  case p0b2 => exact step_0b2 F
  case p0b5 => exact step_0b5
  case p0b9 => exact step_0b9 F
  case p0ba => exact step_0ba F
  case p0bc => exact step_0bc F

/-- A returned text decoder either produces a bounded text slice and advances the decoder,
or writes a null result. The saved registers and the caller's frame are restored in both cases. -/
theorem tstrLegP (retAligned : Receive.Pid1RetAlignedOwn) (liveFrames : Coverage.Pid1LiveFramesOwn)
    (head : MapMaxDraft.HeadLegP) : TstrLegP :=
  leg_of_steps retAligned liveFrames head textSteps

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc

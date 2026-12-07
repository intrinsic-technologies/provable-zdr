import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutCharge

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

/-- Account from the empty literal through the pop_arg stores, the string
scan and the empty prefix. A final writer may return with F_ERR set. -/
theorem chargePiece {s sink} {w : WriterChoice sink (stdoutWriter s)} {c B ap f total R fmt m start p bs}
    (h : EmitReady w c B f total R [.arg (.str p bs)] fmt 0 0 m)
    (layout : MeterLayout m B ap) (va : memLoad m (B+120#64) 64=ap) (spent : outputUsed s m≤start) :
    EmitReady w c B f total (charged s (start+bs.length) R) [.arg (.str p bs)] fmt 0 0 m := by
  obtain ⟨input,fit,issue⟩ := h
  refine ⟨input,fit,?_⟩
  intro v origin regs d site
  have use := issue v origin regs d site
  have fr := input.region.ofSpace site.footprint.space
  have g := layout.move site.footprint.space
  have same := layout.quiet (s:=s) site.footprint (by meter_range)
  apply meterWrite use site.length (same ▸ spent)
  intro o rs post after_ cost
  obtain ⟨view,vaKept⟩ := emptyWriterMemory use fr site.sp site.length post
  have old := literalVa layout input.region va site
  have g' := g.move view
  refine ⟨after_.1,?_⟩
  intro v' orig next
  obtain ⟨arg,base,i,src,writes⟩ := after_.2 v' orig next
  have argEq : arg=ap := src.parser.va.symm.trans (vaKept.trans old)
  subst arg
  refine ⟨ap,base,i,src,?_⟩
  intro mid prefixCall changed text precision prefixSite
  have first := dispatchedWritesMem (ap:=ap) (k:=ArgKind.pointer) (i:=i) (base:=base) src.parser.room src.parser.stack
  have e₁ := g'.quiet (s:=s) first (by meter_range)
  have g₁ := g'.move first.space
  have e₂ := g₁.quiet (s:=s) changed (by meter_range)
  have g₂ := g₁.move changed.space
  have e₃ := g₂.quiet (s:=s) prefixSite.footprint (by meter_range)
  apply chargeStringPrefix (writes mid prefixCall changed text precision prefixSite)
    (g₂.move prefixSite.footprint.space)
    (src.parser.room.ofSpace (prefixSite.footprint.space.trans (changed.space.trans first.space)))
    prefixSite.sp prefixSite.length
  change outputUsed s o.store≤start+0 at cost
  omega

end ProvableZdr.Llama2c.Musl.Fmt.Print

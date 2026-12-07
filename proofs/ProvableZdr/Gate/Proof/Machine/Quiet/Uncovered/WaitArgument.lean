import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.RequestPointer

namespace ProvableZdr.Gate.Proof.QuietRest.WaitAfter
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census Census.Prov Sub.Kept
open Sub.Kept.PhaseSrc (anchor_step pc_of_at)

private def waitArgument : Row where
  anchors := [Span.at 0x403892]
  live := [Span.at 0x403895, ⟨0x400260, 0x400270, [0x403895]⟩]
  regs := [.rdi, .r13]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem waitArgument_closed : waitArgument.closed = true := by kept_closed waitArgument

/-- The normal parent wait compares its return value with precisely the PID
passed to wait4. The cleanup caller uses a different register. -/
theorem argument_eq_r13 {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (issue : ctx.RIP.toNat = 0x400270)
    (caller : [0x403895] <+: callSites h) : ctx.get .rdi = ctx.get .r13 := by
  have pos : ∃ p ∈ waitArgument.live, onSpan h ctx p :=
    ⟨⟨0x400260,0x400270,[0x403895]⟩, by decide, by simp [issue], by simp [issue], caller⟩
  obtain ⟨h0,e,w0,rest,i,cut,inv0,dec,sel,anch,regs,_⟩ :=
    waitArgument.holds_regs_src waitArgument_closed (by simp [waitArgument]) rfl (by simp [waitArgument])
      inv src ctx here pos
  rw [regs .rdi (by decide), regs .r13 (by decide)]
  obtain ⟨_,p,mem,lo,hi,_⟩ | ⟨p,mem,_⟩ := anch
  · have one : p = Span.at 0x403892 := by simpa [waitArgument] using mem
    subst p
    have ip : e.before.RIP = 0x403892 := pc_of_at rfl rfl lo hi
    have run := anchor_step inv cut dec
    have wr : e.after.regValue .rdi = e.before.regValue .r13 :=
      (F4011a0P10.row403892.step inv0.endpoint.refined.machine sel ip run).1.writes
    have keep := regSpec_of_regsAt (pc := 0x403892) (assigned := [.rdi]) (by decide +kernel)
      inv0 sel (congrArg BitVec.toNat ip) run .r13 (by decide)
    exact wr.trans keep.symm
  · cases mem

end ProvableZdr.Gate.Proof.QuietRest.WaitAfter

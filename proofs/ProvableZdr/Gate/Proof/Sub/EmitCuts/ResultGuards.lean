import ProvableZdr.Gate.Proof.Sub.EmitCuts.LoopBranches
import ProvableZdr.Gate.Proof.Sub.EmitCuts.LoopRows

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt Kept Census

theorem span_mem {h ctx pc lo hi chain} (atPc : ctx.RIP.toNat = pc)
    (bounds : lo ≤ pc ∧ pc ≤ hi) (stack : chain <+: callSites h) : onSpan h ctx ⟨lo,hi,chain⟩ :=
  ⟨atPc ▸ bounds.1,atPc ▸ bounds.2,stack⟩

/-- A branch destination outside its kept row cannot appear even for one selected step. -/
theorem off_after {L : List Span} {u : KernelState} (on : Control.selected u)
    (range : Control.selected u → ReleasePC.reached u.RIP.toNat = true →
      ∃ g, ∃ p ∈ L, onSpan g (ThreadContext.capture u) p)
    {pc : BitVec 64} (reached : ReleasePC.reached pc.toNat = true)
    (off : L.all (fun p => !(decide (p.lo ≤ pc.toNat) && decide (pc.toNat ≤ p.hi))) = true) :
    u.RIP ≠ pc := by
  intro atPc
  obtain ⟨_,atU⟩ := range on (by rw [atPc]; exact reached)
  exact not_on_of_all off (congrArg BitVec.toNat atPc) atU

/-- The errno comparison can only be reached on the negative side of either
open-result sign branch. From there to the errno jump RAX is kept. -/
theorem negative_at_errno {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40090e) : (s.regValue .rax).toInt < 0 := by
  have here := here_capture sel
  have inside : ∃ p ∈ afterSign.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x40090a,0x40090e,[]⟩,by decide,span_mem pc (by decide) List.nil_prefix⟩
  obtain ⟨g,a,_,i,_,_,prior,facts,active,⟨p,mem,hp⟩,step,regs,_,range⟩ :=
    region_before inv src here inside afterSign_closed (by decide +kernel)
  have same : s.regValue .rax = a.after.regValue .rax := regs _ List.mem_cons_self
  have off := fun (on : Control.selected a.after) => off_after (pc := 0x4008d3) on range
    (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · obtain ⟨on,keep,landed⟩ := ResultTest.branch .firstSign prior facts active (rip_of_on hp).1 step
    rw [same,keep]
    apply BitVec.toInt_neg_of_msb_true
    cases value : (a.before.regValue .rax).msb with
    | true => rfl
    | false => exact (off on (by simpa [ResultTest.take,ResultTest.target,ResultTest.fall,value] using landed)).elim
  · obtain ⟨on,keep,landed⟩ := ResultTest.branch .laterSign prior facts active (rip_of_on hp).1 step
    rw [same,keep]
    apply BitVec.toInt_neg_of_msb_true
    cases value : (a.before.regValue .rax).msb with
    | true => rfl
    | false => exact (off on (by simpa [ResultTest.take,ResultTest.target,ResultTest.fall,value] using landed)).elim

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop

import ProvableZdr.Gate.Proof.Sub.EmitCuts.PhaseWindow
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Kept Census Census.Prov CallSetup

/-- A region after an ordinary anchor with no completed PID-1 call. -/
def region (anchors live : List Span) (regs : List X86.Syntax.Reg := []) : Row where
  anchors := anchors
  live := live
  regs := regs

def timerSetup := region [.at 0x40090e,.at 0x400923,.at 0x400970]
  [⟨0x400925,0x400951,[]⟩,⟨0x400330,0x400349,[0x400951]⟩]
def reopenSetup := region [.at 0x400923] [.at 0x400900,⟨0x4003d0,0x4003e6,[0x400900]⟩]
def fromOpen := region [.at 0x4003e8 [0x4008c9],.at 0x4003e8 [0x400900]]
  [⟨0x4008ce,0x4008d1,[]⟩,⟨0x4008e6,0x4008f0,[]⟩,⟨0x400905,0x40090e,[]⟩] [.rax]
def fromSleep := region [.at 0x40034b [0x400951]]
  [⟨0x400956,0x40095a,[]⟩,⟨0x400920,0x400923,[]⟩] [.rax]
def afterSign := region [.at 0x4008d1,.at 0x400908]
  [⟨0x4008e6,0x4008f0,[]⟩,⟨0x40090a,0x40090e,[]⟩] [.rax]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem timerSetup_closed : timerSetup.closed = true := by decide +kernel
theorem reopenSetup_closed : reopenSetup.closed = true := by decide +kernel
theorem fromOpen_closed : fromOpen.closed = true := by decide +kernel
theorem fromSleep_closed : fromSleep.closed = true := by decide +kernel
theorem afterSign_closed : afterSign.closed = true := by decide +kernel

theorem timerSetup_quiet : quietRange timerSetup = true := by decide +kernel
theorem reopenSetup_quiet : quietRange reopenSetup = true := by decide +kernel
theorem fromOpen_quiet : quietRange fromOpen = true := by decide +kernel
theorem fromSleep_quiet : quietRange fromSleep = true := by decide +kernel

section
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt

/-- The source facts at the anchor, the kept registers, phase transport to the
endpoint, and the range of the first jump after the anchor. -/
theorem region_before {anchors live regs} {h s w ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (here : Here s ctx) (inside : ∃ p ∈ live, onSpan h ctx p)
    (closed : (region anchors live regs).closed = true) (quiet : quietRange (region anchors live regs) = true) :
    ∃ g a v i rest, h = g ++ a :: rest ∧ Invariant installed g a.before v ∧ SourceFacts g a.before ∧
      Control.selected a.before ∧ (∃ p ∈ anchors, onSpan g (ThreadContext.capture a.before) p) ∧
      Engine.step P a.before (.run i) = .next a.after a.events ∧
      (∀ r ∈ regs, ctx.get r = a.after.regValue r) ∧
      (∀ q, TermKeep.Term q → (monAt installed g).session.phase = q → (monAt installed h).session.phase = q) ∧
      (Control.selected a.after → ReleasePC.reached a.after.RIP.toNat = true →
        ∃ g', ∃ p ∈ live ++ anchors, onSpan g' (ThreadContext.capture a.after) p) := by
  let r := region anchors live regs
  obtain ⟨g,a,v,rest,i,cut,prior,dec,sel,anch,keep,_,stay,_⟩ :=
    Row.holds_regs_src r closed (by simp [r,region]) rfl (by simp [r,region]) inv src _ here inside
  rcases anch with ⟨_,position⟩ | ⟨p,pm,_⟩
  · refine ⟨g,a,v,i,rest,cut,prior,src_prefix src cut,sel,position,PhaseSrc.anchor_step inv cut dec,
      keep,?_,after_anchor_on (r := r) inv here inside cut stay⟩
    intro q term initial
    rw [cut]
    apply keep_phase initial term
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · intro c obs who
      rcases call_cases obs with ⟨_,kind,_⟩ | ⟨_,kind⟩ <;> rw [dec] at kind <;> cases kind
    · exact window_quiet (r := r) quiet inv src here inside cut stay _ later
  · simp [r,region] at pm

end
end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop

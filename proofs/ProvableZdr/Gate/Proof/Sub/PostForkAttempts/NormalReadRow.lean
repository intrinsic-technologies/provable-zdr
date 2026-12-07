import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitRegion

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Sub.Kept

/-- All ordinary drains pass through the instruction that loads the fork syscall number. The cleanup arm has
its own wait and closes, and has no path back into these reads. -/
def normalReadRow : Row where
  anchors := [Span.at 0x40020f [0x4037a5]]
  live := [⟨0x400214,0x400216,[0x4037a5]⟩,⟨0x4037aa,0x40398b,[]⟩,
    ⟨0x400220,0x400234,[0x4037d9]⟩,⟨0x400220,0x400234,[0x4037fd]⟩,
    ⟨0x400220,0x400234,[0x403821]⟩,⟨0x400330,0x40034b,[0x403849]⟩,
    ⟨0x400280,0x400297,[0x403860]⟩,⟨0x400260,0x400272,[0x403895]⟩,
    ⟨0x4000c0,0x4000d0,[0x4038d7]⟩,⟨0x4066d0,0x406714,[0x40390a]⟩,
    ⟨0x4000c0,0x4000d0,[0x403954]⟩,⟨0x405734,0x4057ce,[]⟩,
    ⟨0x4000c0,0x4000d0,[0x405781]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalReadRow_closed : normalReadRow.closed = true := by kept_closed normalReadRow

theorem normalReadSince {h s w ctx caller} (inv : Invariant installed h s w) (here : Here s ctx)
    (ip : ctx.RIP.toNat = 0x4000ce) (normal : caller ∈ [0x4038d7,0x403954,0x405781])
    (chain : [caller] <+: callSites h) : normalReadRow.Since h s ctx.get := by
  apply normalReadRow.holds_regs_src normalReadRow_closed (by simp [normalReadRow]) rfl
    (by simp [normalReadRow]) inv inv.sourceFacts _ here
  obtain ⟨p,mem,lo,hi,on⟩ := covers_sound (by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at normal
    rcases normal with rfl | rfl | rfl <;> decide +kernel :
    covers normalReadRow.live 0x4000ce [caller] = true) chain
  exact ⟨p,mem,ip ▸ lo,ip ▸ hi,on⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts

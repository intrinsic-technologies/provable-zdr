import ProvableZdr.Gate.Proof.Sub.SealSite.SiteRows

/-! # The site rows are closed: one `decide +kernel` per live span -/

namespace ProvableZdr.Gate.Proof
namespace Sub.SealSite
open Sub.Kept

theorem siteL_l0 : liveOK siteLaunchRow ⟨0x400ebc, 0x400eca, []⟩ = true := by decide +kernel
theorem siteL_l1 : liveOK siteLaunchRow ⟨0x400014, 0x400020, [0x400eca]⟩ = true := by decide +kernel
theorem siteL_l2 : liveOK siteLaunchRow ⟨0x4011a0, 0x4011ba, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l3 : liveOK siteLaunchRow ⟨0x4012ad, 0x4012b3, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l4 : liveOK siteLaunchRow ⟨0x402bdf, 0x402d1b, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l5 : liveOK siteLaunchRow ⟨0x4032c7, 0x403415, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l6 : liveOK siteLaunchRow ⟨0x4036a8, 0x4036d3, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l7 : liveOK siteLaunchRow ⟨0x4037aa, 0x40398b, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l8 : liveOK siteLaunchRow ⟨0x403a64, 0x403aec, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l9 : liveOK siteLaunchRow ⟨0x405734, 0x4057ce, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l10 : liveOK siteLaunchRow ⟨0x405cea, 0x405d3c, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l11 : liveOK siteLaunchRow ⟨0x405d48, 0x405d86, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l12 : liveOK siteLaunchRow ⟨0x4066d0, 0x406714, [0x402bfc, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l13 : liveOK siteLaunchRow ⟨0x400100, 0x400117, [0x402c16, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l14 : liveOK siteLaunchRow ⟨0x400100, 0x400117, [0x402c2e, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l15 : liveOK siteLaunchRow ⟨0x400100, 0x400117, [0x402c3f, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l16 : liveOK siteLaunchRow ⟨0x4066d0, 0x406714, [0x402c62, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l17 : liveOK siteLaunchRow ⟨0x400160, 0x400170, [0x403379, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l18 : liveOK siteLaunchRow ⟨0x400220, 0x400234, [0x403409, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l19 : liveOK siteLaunchRow ⟨0x400200, 0x400216, [0x4037a5, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l20 : liveOK siteLaunchRow ⟨0x400220, 0x400234, [0x4037d9, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l21 : liveOK siteLaunchRow ⟨0x400220, 0x400234, [0x4037fd, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l22 : liveOK siteLaunchRow ⟨0x400220, 0x400234, [0x403821, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l23 : liveOK siteLaunchRow ⟨0x400330, 0x40034b, [0x403849, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l24 : liveOK siteLaunchRow ⟨0x400280, 0x400297, [0x403860, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l25 : liveOK siteLaunchRow ⟨0x400260, 0x400272, [0x403895, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l26 : liveOK siteLaunchRow ⟨0x4000c0, 0x4000d0, [0x4038d7, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l27 : liveOK siteLaunchRow ⟨0x4066d0, 0x406714, [0x40390a, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l28 : liveOK siteLaunchRow ⟨0x4000c0, 0x4000d0, [0x403954, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l29 : liveOK siteLaunchRow ⟨0x400400, 0x400509, [0x403a64, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l30 : liveOK siteLaunchRow ⟨0x4000c0, 0x4000d0, [0x405781, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l31 : liveOK siteLaunchRow ⟨0x400400, 0x400509, [0x405d69, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l32 : liveOK siteLaunchRow ⟨0x400280, 0x400297, [0x40041a, 0x403a64, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l33 : liveOK siteLaunchRow ⟨0x400280, 0x400297, [0x40041a, 0x405d69, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l34 : liveOK siteLaunchRow ⟨0x400260, 0x400272, [0x400446, 0x403a64, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l35 : liveOK siteLaunchRow ⟨0x400260, 0x400272, [0x400446, 0x405d69, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l36 : liveOK siteLaunchRow ⟨0x400220, 0x400234, [0x4004c7, 0x403a64, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_l37 : liveOK siteLaunchRow ⟨0x400220, 0x400234, [0x4004c7, 0x405d69, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem siteL_anchors : siteLaunchRow.anchors.all anchorOK = true := by decide +kernel
theorem siteC_closed : siteClockRow.closed = true := by decide +kernel

theorem siteL_closed : siteLaunchRow.closed = true := by
  simp only [Row.closed, Bool.and_eq_true]
  refine ⟨⟨by simp [siteLaunchRow], List.all_eq_true.mpr fun p mem => ?_⟩, siteL_anchors⟩
  simp only [siteLaunchRow, siteLaunchLive, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact siteL_l0
  · exact siteL_l1
  · exact siteL_l2
  · exact siteL_l3
  · exact siteL_l4
  · exact siteL_l5
  · exact siteL_l6
  · exact siteL_l7
  · exact siteL_l8
  · exact siteL_l9
  · exact siteL_l10
  · exact siteL_l11
  · exact siteL_l12
  · exact siteL_l13
  · exact siteL_l14
  · exact siteL_l15
  · exact siteL_l16
  · exact siteL_l17
  · exact siteL_l18
  · exact siteL_l19
  · exact siteL_l20
  · exact siteL_l21
  · exact siteL_l22
  · exact siteL_l23
  · exact siteL_l24
  · exact siteL_l25
  · exact siteL_l26
  · exact siteL_l27
  · exact siteL_l28
  · exact siteL_l29
  · exact siteL_l30
  · exact siteL_l31
  · exact siteL_l32
  · exact siteL_l33
  · exact siteL_l34
  · exact siteL_l35
  · exact siteL_l36
  · exact siteL_l37

end Sub.SealSite
end ProvableZdr.Gate.Proof

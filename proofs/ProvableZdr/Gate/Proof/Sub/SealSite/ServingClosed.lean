import ProvableZdr.Gate.Proof.Sub.SealSite.ServingRow

/-! # `servRow` is closed: one `decide +kernel` per live span -/

namespace ProvableZdr.Gate.Proof
namespace Sub.SealSite
open Sub.Kept

theorem serv_l0 : liveOK servRow ⟨0x400014, 0x400020, [0x400eca]⟩ = true := by decide +kernel
theorem serv_l1 : liveOK servRow ⟨0x4011a0, 0x4011ba, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l2 : liveOK servRow ⟨0x4012ad, 0x4012b3, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l3 : liveOK servRow ⟨0x402bdf, 0x402d1b, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l4 : liveOK servRow ⟨0x4032c7, 0x403415, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l5 : liveOK servRow ⟨0x4036a8, 0x40398b, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l6 : liveOK servRow ⟨0x403a61, 0x403aec, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l7 : liveOK servRow ⟨0x405734, 0x4057ce, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l8 : liveOK servRow ⟨0x405cea, 0x405d3c, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l9 : liveOK servRow ⟨0x405d48, 0x405d86, [0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l10 : liveOK servRow ⟨0x4066d0, 0x406714, [0x402bfc, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l11 : liveOK servRow ⟨0x400100, 0x400117, [0x402c16, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l12 : liveOK servRow ⟨0x400100, 0x400117, [0x402c2e, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l13 : liveOK servRow ⟨0x400100, 0x400117, [0x402c3f, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l14 : liveOK servRow ⟨0x4066d0, 0x406714, [0x402c62, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l15 : liveOK servRow ⟨0x400160, 0x400170, [0x403379, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l16 : liveOK servRow ⟨0x400220, 0x400234, [0x403409, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l17 : liveOK servRow ⟨0x400310, 0x40032a, [0x4036db, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l18 : liveOK servRow ⟨0x400200, 0x400216, [0x4037a5, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l19 : liveOK servRow ⟨0x400220, 0x400234, [0x4037d9, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l20 : liveOK servRow ⟨0x400220, 0x400234, [0x4037fd, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l21 : liveOK servRow ⟨0x400220, 0x400234, [0x403821, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l22 : liveOK servRow ⟨0x400330, 0x40034b, [0x403849, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l23 : liveOK servRow ⟨0x400280, 0x400297, [0x403860, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l24 : liveOK servRow ⟨0x400260, 0x400272, [0x403895, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l25 : liveOK servRow ⟨0x4000c0, 0x4000d0, [0x4038d7, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l26 : liveOK servRow ⟨0x4066d0, 0x406714, [0x40390a, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l27 : liveOK servRow ⟨0x4000c0, 0x4000d0, [0x403954, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l28 : liveOK servRow ⟨0x400400, 0x400509, [0x403a64, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l29 : liveOK servRow ⟨0x4000c0, 0x4000d0, [0x405781, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l30 : liveOK servRow ⟨0x400400, 0x400509, [0x405d69, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l31 : liveOK servRow ⟨0x400280, 0x400297, [0x40041a, 0x403a64, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l32 : liveOK servRow ⟨0x400280, 0x400297, [0x40041a, 0x405d69, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l33 : liveOK servRow ⟨0x400260, 0x400272, [0x400446, 0x403a64, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l34 : liveOK servRow ⟨0x400260, 0x400272, [0x400446, 0x405d69, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l35 : liveOK servRow ⟨0x400220, 0x400234, [0x4004c7, 0x403a64, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_l36 : liveOK servRow ⟨0x400220, 0x400234, [0x4004c7, 0x405d69, 0x400020, 0x400eca]⟩ = true := by decide +kernel
theorem serv_a0 : anchorOK (Span.at 0x400eca) = true := by decide +kernel

theorem serv_closed : servRow.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => ?_, fun p mem => ?_⟩, fun p mem => ?_⟩
  · simp only [servRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl <;> decide
  · simp only [servRow, servLive, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact serv_l0
    · exact serv_l1
    · exact serv_l2
    · exact serv_l3
    · exact serv_l4
    · exact serv_l5
    · exact serv_l6
    · exact serv_l7
    · exact serv_l8
    · exact serv_l9
    · exact serv_l10
    · exact serv_l11
    · exact serv_l12
    · exact serv_l13
    · exact serv_l14
    · exact serv_l15
    · exact serv_l16
    · exact serv_l17
    · exact serv_l18
    · exact serv_l19
    · exact serv_l20
    · exact serv_l21
    · exact serv_l22
    · exact serv_l23
    · exact serv_l24
    · exact serv_l25
    · exact serv_l26
    · exact serv_l27
    · exact serv_l28
    · exact serv_l29
    · exact serv_l30
    · exact serv_l31
    · exact serv_l32
    · exact serv_l33
    · exact serv_l34
    · exact serv_l35
    · exact serv_l36
  · simp only [servRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    exact serv_a0

end Sub.SealSite
end ProvableZdr.Gate.Proof

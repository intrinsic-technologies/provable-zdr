import ProvableZdr.Gate.Proof.Sub.Kept.Engine

/-! # The exit wipe's saved registers across the AES-GCM call -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Phase
open Sub.Kept

/-- `r14` and `r15` across the AES-GCM open call of the exit arm (`0x401398`), from the
`mov %r9,%r15` before it to the continuation `0x40139d`. -/
def rowT : Row where
  anchors := [Span.at 0x401395]
  live := [⟨0x401398, 0x40139d, []⟩]
  regs := [.r14, .r15]

set_option maxRecDepth 65536

theorem t_l0 : liveOK rowT ⟨0x401398, 0x40139d, []⟩ = true := by decide +kernel
theorem t_a0 : anchorOK (Span.at 0x401395) = true := by decide +kernel

theorem t_closed : rowT.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => by simp [rowT] at mem, fun p mem => ?_⟩, fun p mem => ?_⟩
  · simp only [rowT, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    exact t_l0
  · simp only [rowT, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    exact t_a0

end ProvableZdr.Gate.Proof.Pid1Entries.Phase

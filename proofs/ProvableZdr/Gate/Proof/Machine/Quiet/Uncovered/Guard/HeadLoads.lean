import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.HeadFrames

/-! # The loads of `Dec::head`

`Dec::head` (`0x405e70`) reads the decoder `{ptr, len, pos, strict}` at `rsi = 0x447a50`
(`decRsi`).
* `headR14`: the three `mov %rsi,%r14` before `head`'s CALLs of `Dec::take` (`0x405f32`,
  `0x405f6c`, `0x405fa5`) keep `r14 = 0x447a50` through `take` to `test %cl,0x18(%r14)`
  (`0x405fd3`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Sub.Kept

/-! ## `r14` across `Dec::take` -/

def headR14 : Row where
  anchors := [Span.at 0x405f32 [], Span.at 0x405f6c [], Span.at 0x405fa5 []]
  live := [⟨0x405f35, 0x405f35, []⟩, ⟨0x405f6f, 0x405f6f, []⟩, ⟨0x405fa8, 0x405fa8, []⟩,
    ⟨0x406010, 0x40604a, [0x405f35]⟩, ⟨0x406010, 0x40604a, [0x405f6f]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8]⟩,
    ⟨0x405f3a, 0x405f5f, []⟩, ⟨0x405f74, 0x405f98, []⟩, ⟨0x405fad, 0x405fd3, []⟩]
  regs := [.r14]

set_option maxRecDepth 65536 in
theorem headR14_closed : headR14.closed = true := by kept_closed headR14

/-- `r14 = 0x447a50` on `headR14`. -/
theorem r14_head_at {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ headR14.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .r14 = 0x447a50 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel headR14 headR14_closed rfl rfl rfl rfl pmem on
  rw [regs .r14 (by simp [headR14])]
  simp only [headR14, List.mem_cons, List.mem_nil_iff, or_false] at amem
  rcases amem with rfl | rfl | rfl
  · have pc0 : e0.before.RIP.toNat = 0x405f32 := anchor_pc rfl aon
    have mv : e0.after.regValue .r14 = e0.before.regValue .rsi :=
      (PhaseSrc.effectAt F405e70.row405f32 inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact rsi_dec_at inv0 src0 sel0 (p := ⟨0x405e70, 0x405ffd, []⟩) (by simp [decRsi])
      (onSpan_of (by omega) (by omega))
  · have pc0 : e0.before.RIP.toNat = 0x405f6c := anchor_pc rfl aon
    have mv : e0.after.regValue .r14 = e0.before.regValue .rsi :=
      (PhaseSrc.effectAt F405e70.row405f6c inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact rsi_dec_at inv0 src0 sel0 (p := ⟨0x405e70, 0x405ffd, []⟩) (by simp [decRsi])
      (onSpan_of (by omega) (by omega))
  · have pc0 : e0.before.RIP.toNat = 0x405fa5 := anchor_pc rfl aon
    have mv : e0.after.regValue .r14 = e0.before.regValue .rsi :=
      (PhaseSrc.effectAt F405e70.row405fa5 inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact rsi_dec_at inv0 src0 sel0 (p := ⟨0x405e70, 0x405ffd, []⟩) (by simp [decRsi])
      (onSpan_of (by omega) (by omega))

set_option maxRecDepth 65536 in
private theorem rows_fd3 : All.allEntries.all (notInto [0x405fd0, 0x405f98] [0x405fd3]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_fd3 : All.allEntries.all (contNotInto [0x405fd3]) = true := by
  decide +kernel

/-- `r14 = 0x447a50` at `test %cl,0x18(%r14)`. -/
theorem RunAfter.r14_fd3 {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x405fd3) :
    u.regValue .r14 = 0x447a50 := by
  have m := r.prev_of_into rows_fd3 conts_fd3 (by rw [at_]; exact List.mem_singleton_self _)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
  rcases m with pc | pc
  · rw [keeps_step r.inv r.on r.step (by rw [pc]; decide +kernel)]
    exact r14_head_at r.inv r.src r.on (p := ⟨0x405fad, 0x405fd3, []⟩) (by simp [headR14])
      (onSpan_of (by omega) (by omega))
  · rw [keeps_step r.inv r.on r.step (by rw [pc]; decide +kernel)]
    exact r14_head_at r.inv r.src r.on (p := ⟨0x405f74, 0x405f98, []⟩) (by simp [headR14])
      (onSpan_of (by omega) (by omega))

theorem RunAfter.fd3Bound {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x405fd3) :
    0x447a50 ≤ (u.regValue .r14).toNat ∧ (u.regValue .r14).toNat ≤ 0x447a50 := by
  rw [r.r14_fd3 at_]; decide

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

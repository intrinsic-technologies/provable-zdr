import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.ScanFacts
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalkCore
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4063b0
import ProvableZdr.Gate.Census.Rows.F406520

/-! # The CBOR encoder's state pointer

`gate_phase` builds its reply with a `FixedBuf` encoder on its own frame, at `rsp + 0x80`, and
passes it as `rdi` to `Encoder::tstr` (`0x4063b0`, three CALLs) and `Encoder::bstr` (`0x406520`,
two CALLs), which keep it in `rbx` and pass it on to `Encoder::head` (`0x406410`). `gate_phase`'s
`rsp` is `Control.phaseSP = 0x4479d0` (`Sub.Pid1Stack.rspIn`), so the pointer is `0x447a50`:
* `encRdi`: `rdi` from the five `lea 0x80(%rsp),%rdi` to the CALLs, through the prologues of
  `tstr`/`bstr` and all of `head` (none of them assigns `rdi`);
* `encRbx`: `rbx` from `mov %rdi,%rbx` in `tstr`/`bstr` across the CALL of `head` (which keeps
  `rbx`) to the loads.
Each load reads a word of `[0x447a50, 0x447a68)`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Sub.Kept

/-- `rdi` from the five `lea 0x80(%rsp),%rdi` into `tstr`, `bstr` and `head`. -/
def encRdi : Row where
  anchors := [Span.at 0x402de5 [], Span.at 0x402e33 [], Span.at 0x402e5b [], Span.at 0x402e75 [],
    Span.at 0x402e96 []]
  live := [⟨0x402ded, 0x402df9, []⟩, ⟨0x402e3b, 0x402e47, []⟩, ⟨0x402e63, 0x402e68, []⟩,
    ⟨0x402e7d, 0x402e89, []⟩, ⟨0x402e9e, 0x402eab, []⟩, ⟨0x4063b0, 0x4063c6, []⟩,
    ⟨0x406520, 0x406536, []⟩, ⟨0x406410, 0x406516, []⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
theorem encRdi_closed : encRdi.closed = true := by kept_closed encRdi

/-- `rbx` from `mov %rdi,%rbx` in `tstr` and `bstr` across `head`. -/
def encRbx : Row where
  anchors := [Span.at 0x4063be [], Span.at 0x40652e []]
  live := [⟨0x4063c1, 0x4063e7, []⟩, ⟨0x406531, 0x406557, []⟩, ⟨0x406410, 0x406516, []⟩]
  regs := [.rbx]

set_option maxRecDepth 65536 in
theorem encRbx_closed : encRbx.closed = true := by kept_closed encRbx

/-- `lea 0x80(%rsp),%rdi` at a PC where `gate_phase`'s `rsp` is `0x4479d0`. -/
theorem enc_lea {h0 : List Edge} {st st' : KernelState} (src0 : SourceFacts h0 st) (sel0 : Control.selected st)
    (e : Sub.Pid1Stack.rspIn st.RIP.toNat = (0x4479d0, 0x4479d0))
    (w : st'.regValue .rdi = st.regValue .rsp + 0x80) : st'.regValue .rdi = 0x447a50 := by
  have b := Sub.Pid1Stack.rsp_in_of_selected src0.extra.pid1Frames.2.1 sel0
  rw [e] at b
  have sp : st.regValue .rsp = 0x4479d0 := BitVec.eq_of_toNat_eq (by
    show (st.regValue .rsp).toNat = 0x4479d0
    simp only at b
    omega)
  rw [w, sp]
  rfl

/-- `rdi = 0x447a50` on `encRdi`. -/
theorem rdi_enc {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ encRdi.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .rdi = 0x447a50 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel encRdi encRdi_closed rfl rfl rfl rfl pmem on
  rw [regs .rdi (by simp [encRdi])]
  simp only [encRdi, List.mem_cons, List.mem_nil_iff, or_false] at amem
  have m := inv0.endpoint.refined.machine
  rcases amem with rfl | rfl | rfl | rfl | rfl
  · have pc0 := anchor_pc rfl aon
    exact enc_lea src0 sel0 (by rw [pc0]; decide)
      (Census.F4011a0P06.row402de5.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes
  · have pc0 := anchor_pc rfl aon
    exact enc_lea src0 sel0 (by rw [pc0]; decide)
      (Census.F4011a0P07.row402e33.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes
  · have pc0 := anchor_pc rfl aon
    exact enc_lea src0 sel0 (by rw [pc0]; decide)
      (Census.F4011a0P07.row402e5b.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes
  · have pc0 := anchor_pc rfl aon
    exact enc_lea src0 sel0 (by rw [pc0]; decide)
      (Census.F4011a0P07.row402e75.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes
  · have pc0 := anchor_pc rfl aon
    exact enc_lea src0 sel0 (by rw [pc0]; decide)
      (Census.F4011a0P07.row402e96.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes

/-- `rbx = 0x447a50` on `encRbx`. -/
theorem rbx_enc {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ encRbx.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .rbx = 0x447a50 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel encRbx encRbx_closed rfl rfl rfl rfl pmem on
  rw [regs .rbx (by simp [encRbx])]
  simp only [encRbx, List.mem_cons, List.mem_nil_iff, or_false] at amem
  rcases amem with rfl | rfl
  · have pc0 := anchor_pc rfl aon
    have mv : (ThreadContext.capture e0.after).get .rbx = (ThreadContext.capture e0.before).get .rdi :=
      (PhaseLoops.gEff Census.F4063b0.row4063be inv0 sel0 step0 pc0).writes
    rw [capture_get, capture_get] at mv
    rw [mv]
    exact rdi_enc inv0 src0 sel0 (p := ⟨0x4063b0, 0x4063c6, []⟩) (by decide)
      (onSpan_of (by rw [pc0]; decide) (by rw [pc0]; decide))
  · have pc0 := anchor_pc rfl aon
    have mv : (ThreadContext.capture e0.after).get .rbx = (ThreadContext.capture e0.before).get .rdi :=
      (PhaseLoops.gEff Census.F406520.row40652e inv0 sel0 step0 pc0).writes
    rw [capture_get, capture_get] at mv
    rw [mv]
    exact rdi_enc inv0 src0 sel0 (p := ⟨0x406520, 0x406536, []⟩) (by decide)
      (onSpan_of (by rw [pc0]; decide) (by rw [pc0]; decide))

/-! ## At the loads -/

def headLoads : List Nat := [0x40641a, 0x40641e, 0x406430, 0x406440, 0x40644a, 0x406461, 0x406471,
  0x40647f, 0x406491, 0x4064ab, 0x4064bb, 0x4064c7, 0x4064d5, 0x4064d9, 0x4064ed]

def headSrcs : List Nat := [0x406410, 0x406414, 0x406418, 0x40641a, 0x40641e, 0x406422, 0x406424,
  0x406426, 0x406427, 0x40642e, 0x406430, 0x406434, 0x406436, 0x40643a, 0x40643c, 0x406440,
  0x406444, 0x406446, 0x40644a, 0x40644d, 0x406451, 0x406456, 0x406458, 0x40645f, 0x406461,
  0x406465, 0x406467, 0x40646b, 0x40646d, 0x406471, 0x406475, 0x406477, 0x40647b, 0x40647f,
  0x406482, 0x406486, 0x40648c, 0x40648e, 0x406491, 0x406494, 0x406498, 0x40649b, 0x40649f,
  0x4064a1, 0x4064a2, 0x4064a5, 0x4064a9, 0x4064ab, 0x4064af, 0x4064b1, 0x4064b5, 0x4064b7,
  0x4064bb, 0x4064bf, 0x4064c1, 0x4064c5, 0x4064c7, 0x4064ca, 0x4064ce, 0x4064d3, 0x4064d5,
  0x4064d9, 0x4064dd, 0x4064e0, 0x4064e2, 0x4064e4, 0x4064e5, 0x4064e9, 0x4064ed, 0x4064f0,
  0x4064f4, 0x4064f8, 0x4064fc, 0x406500, 0x406503, 0x406507, 0x40650a, 0x40650c, 0x40650e,
  0x40650f, 0x406512, 0x406516]

set_option maxRecDepth 65536 in
private theorem rows_head : All.allEntries.all (notInto headSrcs headLoads) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_head : All.allEntries.all (contNotInto headLoads) = true := by
  decide +kernel

private theorem headSrcs_ok : ∀ pc ∈ headSrcs,
    0x406410 ≤ pc ∧ pc ≤ 0x406516 ∧ keepsAt .rdi pc = true := by
  decide +kernel

/-- `rdi = 0x447a50` at the loads of `Encoder::head`. -/
theorem RunAfter.rdi_head {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ headLoads) :
    u.regValue .rdi = 0x447a50 := by
  have m := r.prev_of_into rows_head conts_head at_
  obtain ⟨lo, hi, keeps⟩ := headSrcs_ok _ m
  rw [keeps_step r.inv r.on r.step keeps]
  exact rdi_enc r.inv r.src r.on (p := ⟨0x406410, 0x406516, []⟩) (by decide) (onSpan_of lo hi)

def strLoads : List Nat := [0x4063d3, 0x4063e1, 0x4063e7, 0x406543, 0x406551, 0x406557]

def strSrcs : List Nat := [0x4063cd, 0x4063df, 0x4063e5, 0x40653d, 0x40654f, 0x406555]

set_option maxRecDepth 65536 in
private theorem rows_str : All.allEntries.all (notInto strSrcs strLoads) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_str : All.allEntries.all (contNotInto strLoads) = true := by
  decide +kernel

private theorem strSrcs_ok : ∀ pc ∈ strSrcs,
    ((0x4063c1 ≤ pc ∧ pc ≤ 0x4063e7) ∨ (0x406531 ≤ pc ∧ pc ≤ 0x406557)) ∧
      keepsAt .rbx pc = true := by
  decide +kernel

/-- `rbx = 0x447a50` at the loads of `Encoder::tstr` and `Encoder::bstr`. -/
theorem RunAfter.rbx_str {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ strLoads) :
    u.regValue .rbx = 0x447a50 := by
  have m := r.prev_of_into rows_str conts_str at_
  obtain ⟨span, keeps⟩ := strSrcs_ok _ m
  rw [keeps_step r.inv r.on r.step keeps]
  rcases span with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact rbx_enc r.inv r.src r.on (p := ⟨0x4063c1, 0x4063e7, []⟩) (by decide) (onSpan_of lo hi)
  · exact rbx_enc r.inv r.src r.on (p := ⟨0x406531, 0x406557, []⟩) (by decide) (onSpan_of lo hi)

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

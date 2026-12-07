import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.EncoderRows
import ProvableZdr.Gate.Census.Rows.F4011a0P15

/-! # Argument pointers on `gate_phase`'s frame

`gate_phase`'s `rsp` is `Control.phaseSP = 0x4479d0`, so `lea d(%rsp),%reg` there leaves
`0x4479d0 + d` (`phase_lea`):
* `dropRdi`: `rdi = 0x447ac8` from `lea 0xf8(%rsp),%rdi` at `0x404c61` to the CALL of the drop
  glue `0x4065d0`;
* `decRsi`: the CBOR decoder `{ptr, len, pos, strict}` at `0x447a50`, passed as `rsi` by the five
  `lea 0x80(%rsp),%rsi` to `Dec::map_max`, `Dec::tstr` and `Dec::bstr_max`, which pass it on to
  `Dec::head` (`0x405e70`), which passes it on to `Dec::take` (`0x406010`). None of them assigns
  `rsi` before its last use. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Sub.Kept

/-- `lea d(%rsp),%reg` at a PC where `gate_phase`'s `rsp` is `0x4479d0`. -/
theorem phase_lea {h0 : List Edge} {st st' : KernelState} (src0 : SourceFacts h0 st)
    (sel0 : Control.selected st)
    (e : Sub.Pid1Stack.rspIn st.RIP.toNat = (0x4479d0, 0x4479d0)) {reg : X86.Syntax.Reg}
    {d : BitVec 64} (w : st'.regValue reg = st.regValue .rsp + d) :
    st'.regValue reg = 0x4479d0 + d := by
  have b := Sub.Pid1Stack.rsp_in_of_selected src0.extra.pid1Frames.2.1 sel0
  rw [e] at b
  have sp : st.regValue .rsp = 0x4479d0 := BitVec.eq_of_toNat_eq (by
    show (st.regValue .rsp).toNat = 0x4479d0
    simp only at b
    omega)
  rw [w, sp]

/-! ## The drop glue's argument -/

def dropRdi : Row where
  anchors := [Span.at 0x404c61 []]
  live := [⟨0x404c69, 0x404c69, []⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
theorem dropRdi_closed : dropRdi.closed = true := by kept_closed dropRdi

set_option maxRecDepth 65536 in
private theorem rows_drop : All.allEntries.all (notInto [0x404c69] [0x4065d0]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_drop : All.allEntries.all (contNotInto [0x4065d0]) = true := by
  decide +kernel

/-- `rdi = 0x447ac8` at the drop glue's entry. -/
theorem RunAfter.rdi_drop {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x4065d0) :
    u.regValue .rdi = 0x447ac8 := by
  have m := r.prev_of_into rows_drop conts_drop (by rw [at_]; exact List.mem_singleton_self _)
  have pc : s.RIP.toNat = 0x404c69 := List.mem_singleton.mp m
  rw [keeps_step r.inv r.on r.step (by rw [pc]; decide +kernel)]
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    r.rowAt dropRdi dropRdi_closed rfl rfl rfl rfl (p := ⟨0x404c69, 0x404c69, []⟩) (by decide)
      (onSpan_of (by omega) (by omega))
  simp only [dropRdi, List.mem_singleton] at amem
  subst amem
  have pc0 := anchor_pc rfl aon
  rw [regs .rdi (by simp [dropRdi]),
    phase_lea src0 sel0 (by rw [pc0]; decide) (reg := .rdi) (d := 0xf8)
      (Census.F4011a0P15.row404c61.step inv0.endpoint.refined.machine sel0
        (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
  rfl

/-! ## The decoder -/

def decRsi : Row where
  anchors := [Span.at 0x402f4a [], Span.at 0x402f7c [], Span.at 0x402fcb [], Span.at 0x402ffd [],
    Span.at 0x403045 []]
  live := [⟨0x402f52, 0x402f52, []⟩, ⟨0x402f84, 0x402f84, []⟩, ⟨0x402fd3, 0x402fd3, []⟩,
    ⟨0x403005, 0x403005, []⟩, ⟨0x40304d, 0x40304d, []⟩, ⟨0x406060, 0x406073, []⟩,
    ⟨0x4062b0, 0x4062bd, []⟩, ⟨0x406310, 0x406320, []⟩, ⟨0x405e70, 0x405ffd, []⟩,
    ⟨0x406010, 0x40604b, []⟩]
  regs := [.rsi]

set_option maxRecDepth 65536 in
theorem decRsi_closed : decRsi.closed = true := by kept_closed decRsi

/-- `rsi = 0x447a50` on `decRsi`. -/
theorem rsi_dec_at {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ decRsi.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .rsi = 0x447a50 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel decRsi decRsi_closed rfl rfl rfl rfl pmem on
  rw [regs .rsi (by simp [decRsi])]
  simp only [decRsi, List.mem_cons, List.mem_nil_iff, or_false] at amem
  have m := inv0.endpoint.refined.machine
  rcases amem with rfl | rfl | rfl | rfl | rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_lea src0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row402f4a.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_lea src0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row402f7c.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_lea src0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row402fcb.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_lea src0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row402ffd.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_lea src0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row403045.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl

/-- The decoder-field loads through `rsi`: `Dec::take`'s three, and four of `Dec::head`. -/
def decLoads : List Nat := [0x406010, 0x406014, 0x40603c, 0x405e79, 0x405e7d, 0x405e8a, 0x405f12]

def decSrcs : List Nat := [0x405f35, 0x405f6f, 0x405fa8, 0x406010, 0x40603a, 0x405e75, 0x405e79,
  0x405e84, 0x405f10]

set_option maxRecDepth 65536 in
private theorem rows_dec : All.allEntries.all (notInto decSrcs decLoads) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_dec : All.allEntries.all (contNotInto decLoads) = true := by
  decide +kernel

private theorem decSrcs_ok : ∀ pc ∈ decSrcs,
    ((0x405e70 ≤ pc ∧ pc ≤ 0x405ffd) ∨ (0x406010 ≤ pc ∧ pc ≤ 0x40604b)) ∧
      keepsAt .rsi pc = true := by
  decide +kernel

/-- `rsi = 0x447a50` at the decoder-field loads. -/
theorem RunAfter.rsi_dec {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ decLoads) :
    u.regValue .rsi = 0x447a50 := by
  have m := r.prev_of_into rows_dec conts_dec at_
  obtain ⟨span, keeps⟩ := decSrcs_ok _ m
  rw [keeps_step r.inv r.on r.step keeps]
  rcases span with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact rsi_dec_at r.inv r.src r.on (p := ⟨0x405e70, 0x405ffd, []⟩) (by decide) (onSpan_of lo hi)
  · exact rsi_dec_at r.inv r.src r.on (p := ⟨0x406010, 0x40604b, []⟩) (by decide) (onSpan_of lo hi)

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

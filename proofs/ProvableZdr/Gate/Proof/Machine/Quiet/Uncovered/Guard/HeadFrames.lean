import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecoderRows
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W405e70
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W406010
import ProvableZdr.Gate.Census.Rows.F405e70
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Census.Rows.F4062b0
import ProvableZdr.Gate.Census.Rows.F406310

/-! # `rbx` and `r14` across `Dec::head`

`gate_phase` calls `Dec::map_max` (`0x4062b0`, twice), `Dec::tstr` (`0x406060`, twice) and
`Dec::bstr_max` (`0x406310`) with `rdi = 0x447b10` (`lea 0x140(%rsp),%rdi`, `decRdi`) and
`rsi = 0x447a50` (`decRsi`). Each callee copies `rdi` to `rbx` (and `tstr`, `bstr_max` copy
`rsi` to `r14`), then calls `Dec::head` (`0x405e70`), which saves `r15`, `r14`, `rbx` on the
stack and restores them. This file carries `rbx = 0x447b10` and `r14 = 0x447a50` from the
callers' copies to their code after `head` returns:
* `rsp_under`: `rsp` at a PC whose top-slot spec is `.offs [d]` under a CALL with a fixed `rsp`
  (from `Parts`, so it serves by-hand stores).
* `rowAtP`: `rowAtSt` from `Parts`.
* The rows `rbxIn` / `r14In` (the register to `head`'s push), `rbxSlotT`, `rbxSlotMB`,
  `r14SlotT`, `r14SlotB` (the saved word, one row per stack address: `tstr`'s chain
  `0x406073`, and the chains `0x4062bd`, `0x406320` of `map_max`, `bstr_max`), and `rbxOut` /
  `r14Out` (from `head`'s pop to the caller's code).
* Under `tstr`, `Dec::take`'s four stores through `rdi = 0x447960` (`takeRdiT`) fall below the
  saved words; they are the by-hand stores of the `tstr` slot rows, as is `head`'s
  `push %rbx` (`0x405e74`) for the `r14` word.

Exported: `rdi_dec_at`, `rbx_in_at`, `r14_in_at`, `rbx_out_at`, `r14_out_at`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Sub.Kept

/-! ## Stack pointers and rows from `Parts` -/

/-- `rsp` at a PC whose top-slot spec is `.offs [d]`, when the innermost CALL is at `c` with the
fixed `rsp = v`. -/
theorem rsp_under {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {c : Nat} {rest : List Nat} {v d : Nat}
    (chain : (c :: rest) <+: callSites h) (rc : Sub.Pid1Stack.rspIn c = (v, v)) (big : 8 ≤ v)
    (top : Sub.Pid1Stack.topSpec st.RIP.toNat = .offs [d]) :
    (st.regValue .rsp).toNat + d + 8 = v := by
  have vis := parts.frames.2.2.1.visible _ (Control.activeContext sel.1 sel.2)
  unfold Sub.Pid1Stack.TopOk at vis
  rw [capture_get] at vis
  change Sub.Pid1Stack.TopAt (Sub.Pid1Stack.topSpec st.RIP.toNat) _ _ at vis
  rw [top] at vis
  obtain ⟨f, tail, cs, d', dm, slot⟩ := vis
  rw [List.mem_singleton] at dm
  subst dm
  obtain ⟨t, ht⟩ := chain
  have hc : f.edge.before.RIP.toNat = c := by
    unfold callSites at ht
    rw [cs, List.map_cons, List.cons_append] at ht
    exact (List.cons.inj ht).1.symm
  have fs := Sub.Pid1Stack.frame_source inv (fun split => (past split).frames.2.1)
    (f := f) (by rw [cs]; exact List.mem_cons_self ..)
  rw [hc, rc] at fs
  obtain ⟨_, lo, hi⟩ := fs
  simp only at lo hi
  have s8 : f.slot.toNat = (stackPtr f.edge.before).toNat - 8 :=
    Sub.Pid1Stack.sub8_toNat (by omega)
  omega

/-- A row at a live position, from `Parts`: its last anchor step, with `Parts` there, and the
registers and bytes since. -/
theorem sinceP {h st w} (inv : Invariant installed h st w)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {R : Row} (holds : R.Holds h st) (rets : R.returns = [])
    {p : Span} (pmem : p ∈ R.live) (on : onSpan h (ThreadContext.capture st) p) :
    ∃ h0 e0 rest i0 w0, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      Parts h0 e0.before ∧ (∀ {pre x tail}, h0 = pre ++ x :: tail → Parts pre x.before) ∧
      Control.selected e0.before ∧
      Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧
      (∃ a ∈ R.anchors, onSpan h0 (ThreadContext.capture e0.before) a) ∧
      (∀ reg ∈ R.regs, st.regValue reg = e0.after.regValue reg) ∧
      ∀ a, R.Q a → Control.gateByte st a = Control.gateByte e0.after a := by
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anch, regs, bytes, _, _⟩ :=
    holds _ (here_capture sel) ⟨p, pmem, on⟩
  refine ⟨h0, e0, rest, i0, w0, eq, inv0, past eq,
    fun {pre x tail} split => past (pre := pre) (x := x) (tail := tail ++ e0 :: rest)
      (by rw [eq, split]; simp), sel0, PhaseSrc.anchor_step inv eq dec, ?_, ?_, bytes⟩
  · rcases anch with ⟨_, a⟩ | ⟨q, qm, _⟩
    · exact a
    · rw [rets] at qm; cases qm
  · intro reg m
    rw [← capture_get]
    exact regs reg m

/-- `rowAtSt` from `Parts`. -/
theorem rowAtP {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) (R : Row) (closed : R.closed = true)
    (hand : R.byHand = []) (noBytes : R.bytes = []) (dead : R.dead = []) (rets : R.returns = [])
    {p : Span} (pmem : p ∈ R.live) (on : onSpan h (ThreadContext.capture st) p) :
    ∃ h0 e0 rest i0 w0, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      Parts h0 e0.before ∧ (∀ {pre x tail}, h0 = pre ++ x :: tail → Parts pre x.before) ∧
      Control.selected e0.before ∧
      Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧
      (∃ a ∈ R.anchors, onSpan h0 (ThreadContext.capture e0.before) a) ∧
      ∀ reg ∈ R.regs, st.regValue reg = e0.after.regValue reg := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, anch, regs, _⟩ :=
    sinceP inv past sel
      (Row.holds_of_regs R closed (by simp [hand]) noBytes (by simp [dead]) inv parts past)
      rets pmem on
  exact ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, anch, regs⟩

/-- The word at `a`, kept by a byte row from its anchor step `e0` (PID 1 selected after it). -/
theorem word_since {h st w} (inv : Invariant installed h st w) (sel : Control.selected st)
    {h0 e0 rest} (eq : h = h0 ++ e0 :: rest) (sel' : Control.selected e0.after) {R : Row} {a : Nat}
    (mem : (a, a + 8) ∈ R.bytes) (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728)
    (bytes : ∀ b, R.Q b → Control.gateByte st b = Control.gateByte e0.after b) :
    memLoad st.external (BitVec.ofNat 64 a) 64 =
      memLoad e0.after.external (BitVec.ofNat 64 a) 64 := by
  obtain ⟨w', inv'⟩ := PhaseSrc.after_inv inv eq
  have aN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  exact Receive.memLoad_of_gateByte_eq inv'.endpoint.refined.machine sel'
    inv.endpoint.refined.machine sel (by omega) (by omega) (by decide)
    (fun j lt => bytes _ ⟨(a, a + 8), mem, by rw [aN]; omega, by rw [aN]; simp at lt; omega⟩)

/-- A saved-word row: at a live position the word at `a` is the value its anchor pushed. -/
theorem slot_val {R : Row} {a : Nat} {v : BitVec 64}
    (holdsR : ∀ {h s w}, Invariant installed h s w → Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → R.Holds h s)
    (rets : R.returns = []) (mem : (a, a + 8) ∈ R.bytes) (lo : 0x408000 ≤ a)
    (hi : a + 8 ≤ 0x554728)
    (push : ∀ {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i0 : StepInputs}, Invariant installed h0 e0.before w0 → Parts h0 e0.before →
      (∀ {pre x tail}, h0 = pre ++ x :: tail → Parts pre x.before) → Control.selected e0.before →
      Engine.step P e0.before (.run i0) = .next e0.after e0.events →
      (∃ q ∈ R.anchors, onSpan h0 (ThreadContext.capture e0.before) q) →
      memLoad e0.after.external (BitVec.ofNat 64 a) 64 = v ∧ Control.selected e0.after)
    {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ R.live)
    (on : onSpan h (ThreadContext.capture st) p) :
    memLoad st.external (BitVec.ofNat 64 a) 64 = v := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, anch, _, bytes⟩ :=
    sinceP inv past sel (holdsR inv parts past) rets pmem on
  obtain ⟨val, sel'⟩ := push inv0 parts0 past0 sel0 step0 anch
  rw [word_since inv sel eq sel' mem lo hi bytes, val]

theorem toNat_eq_of {x : BitVec 64} {n : Nat} (e : x.toNat = n) (small : n < 2 ^ 64 := by decide) :
    x = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat]; omega)

theorem sub8_eq {x : BitVec 64} {n : Nat} (e : x.toNat = n + 8) (small : n + 8 < 2 ^ 64 := by decide) :
    x - 8 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [Sub.Pid1Stack.sub8_toNat (by omega), e, BitVec.toNat_ofNat]
  omega

/-- `phase_lea` from `Parts`. -/
theorem phase_leaP {h0 : List Edge} {st st' : KernelState} (parts0 : Parts h0 st)
    (sel0 : Control.selected st)
    (e : Sub.Pid1Stack.rspIn st.RIP.toNat = (0x4479d0, 0x4479d0)) {reg : X86.Syntax.Reg}
    {d : BitVec 64} (w : st'.regValue reg = st.regValue .rsp + d) :
    st'.regValue reg = 0x4479d0 + d := by
  have b := Sub.Pid1Stack.rsp_in_of_selected parts0.frames.2.1 sel0
  rw [e] at b
  have sp : st.regValue .rsp = 0x4479d0 := BitVec.eq_of_toNat_eq (by
    show (st.regValue .rsp).toNat = 0x4479d0
    simp only at b
    omega)
  rw [w, sp]

/-- `rsi_dec_at` from `Parts`. -/
theorem rsi_dec_atP {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ decRsi.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .rsi = 0x447a50 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtP inv parts past sel decRsi decRsi_closed rfl rfl rfl rfl pmem on
  rw [regs .rsi (by simp [decRsi])]
  simp only [decRsi, List.mem_cons, List.mem_nil_iff, or_false] at amem
  have m := inv0.endpoint.refined.machine
  rcases amem with rfl | rfl | rfl | rfl | rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row402f4a.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row402f7c.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row402fcb.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row402ffd.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rsi) (d := 0x80)
      (Census.F4011a0P07.row403045.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl

/-! ## `rdi` into the decoder calls -/

def decRdi : Row where
  anchors := [Span.at 0x402f42 [], Span.at 0x402f74 [], Span.at 0x402fc3 [], Span.at 0x402ff5 [],
    Span.at 0x40303d []]
  live := [⟨0x402f4a, 0x402f52, []⟩, ⟨0x402f7c, 0x402f84, []⟩, ⟨0x402fcb, 0x402fd3, []⟩,
    ⟨0x402ffd, 0x403005, []⟩, ⟨0x403045, 0x40304d, []⟩, ⟨0x406060, 0x40606b, []⟩,
    ⟨0x4062b0, 0x4062b5, []⟩, ⟨0x406310, 0x40631a, []⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
theorem decRdi_closed : decRdi.closed = true := by kept_closed decRdi

/-- `rdi = 0x447b10` on `decRdi`. -/
theorem rdi_dec_at {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ decRdi.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .rdi = 0x447b10 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtP inv parts past sel decRdi decRdi_closed rfl rfl rfl rfl pmem on
  rw [regs .rdi (by simp [decRdi])]
  simp only [decRdi, List.mem_cons, List.mem_nil_iff, or_false] at amem
  have m := inv0.endpoint.refined.machine
  rcases amem with rfl | rfl | rfl | rfl | rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rdi) (d := 0x140)
      (Census.F4011a0P07.row402f42.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rdi) (d := 0x140)
      (Census.F4011a0P07.row402f74.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rdi) (d := 0x140)
      (Census.F4011a0P07.row402fc3.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rdi) (d := 0x140)
      (Census.F4011a0P07.row402ff5.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl
  · have pc0 := anchor_pc rfl aon
    rw [phase_leaP parts0 sel0 (by rw [pc0]; decide) (reg := .rdi) (d := 0x140)
      (Census.F4011a0P07.row40303d.step m sel0 (BitVec.eq_of_toNat_eq pc0) step0).1.writes]
    rfl

/-! ## Into `head` -/

def rbxIn : Row where
  anchors := [Span.at 0x40606b [], Span.at 0x4062b5 [], Span.at 0x40631a []]
  live := [⟨0x40606e, 0x406073, []⟩, ⟨0x4062b8, 0x4062bd, []⟩, ⟨0x40631d, 0x406320, []⟩,
    ⟨0x405e70, 0x405e74, [0x406073]⟩, ⟨0x405e70, 0x405e74, [0x4062bd]⟩,
    ⟨0x405e70, 0x405e74, [0x406320]⟩]
  regs := [.rbx]

def r14In : Row where
  anchors := [Span.at 0x406068 [], Span.at 0x406317 []]
  live := [⟨0x40606b, 0x406073, []⟩, ⟨0x40631a, 0x406320, []⟩,
    ⟨0x405e70, 0x405e72, [0x406073]⟩, ⟨0x405e70, 0x405e72, [0x406320]⟩]
  regs := [.r14]

set_option maxRecDepth 65536 in
theorem rbxIn_closed : rbxIn.closed = true := by kept_closed rbxIn

set_option maxRecDepth 65536 in
theorem r14In_closed : r14In.closed = true := by kept_closed r14In

/-- `rbx = 0x447b10` on `rbxIn`. -/
theorem rbx_in_at {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ rbxIn.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .rbx = 0x447b10 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtP inv parts past sel rbxIn rbxIn_closed rfl rfl rfl rfl pmem on
  rw [regs .rbx (by simp [rbxIn])]
  simp only [rbxIn, List.mem_cons, List.mem_nil_iff, or_false] at amem
  rcases amem with rfl | rfl | rfl
  · have pc0 : e0.before.RIP.toNat = 0x40606b := anchor_pc rfl aon
    have mv : e0.after.regValue .rbx = e0.before.regValue .rdi :=
      (PhaseSrc.effectAt F406060.row40606b inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact rdi_dec_at inv0 parts0 past0 sel0 (p := ⟨0x406060, 0x40606b, []⟩) (by simp [decRdi])
      (onSpan_of (by omega) (by omega))
  · have pc0 : e0.before.RIP.toNat = 0x4062b5 := anchor_pc rfl aon
    have mv : e0.after.regValue .rbx = e0.before.regValue .rdi :=
      (PhaseSrc.effectAt F4062b0.row4062b5 inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact rdi_dec_at inv0 parts0 past0 sel0 (p := ⟨0x4062b0, 0x4062b5, []⟩) (by simp [decRdi])
      (onSpan_of (by omega) (by omega))
  · have pc0 : e0.before.RIP.toNat = 0x40631a := anchor_pc rfl aon
    have mv : e0.after.regValue .rbx = e0.before.regValue .rdi :=
      (PhaseSrc.effectAt F406310.row40631a inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact rdi_dec_at inv0 parts0 past0 sel0 (p := ⟨0x406310, 0x40631a, []⟩) (by simp [decRdi])
      (onSpan_of (by omega) (by omega))

/-- `r14 = 0x447a50` on `r14In`. -/
theorem r14_in_at {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ r14In.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .r14 = 0x447a50 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtP inv parts past sel r14In r14In_closed rfl rfl rfl rfl pmem on
  rw [regs .r14 (by simp [r14In])]
  simp only [r14In, List.mem_cons, List.mem_nil_iff, or_false] at amem
  rcases amem with rfl | rfl
  · have pc0 : e0.before.RIP.toNat = 0x406068 := anchor_pc rfl aon
    have mv : e0.after.regValue .r14 = e0.before.regValue .rsi :=
      (PhaseSrc.effectAt F406060.row406068 inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact rsi_dec_atP inv0 parts0 past0 sel0 (p := ⟨0x406060, 0x406073, []⟩) (by simp [decRsi])
      (onSpan_of (by omega) (by omega))
  · have pc0 : e0.before.RIP.toNat = 0x406317 := anchor_pc rfl aon
    have mv : e0.after.regValue .r14 = e0.before.regValue .rsi :=
      (PhaseSrc.effectAt F406310.row406317 inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact rsi_dec_atP inv0 parts0 past0 sel0 (p := ⟨0x406310, 0x406320, []⟩) (by simp [decRsi])
      (onSpan_of (by omega) (by omega))

/-! ## `Dec::take`'s output pointer under `tstr` -/

def takeRdiT : Row where
  anchors := [Span.at 0x405f2a [0x406073], Span.at 0x405f64 [0x406073],
    Span.at 0x405f9d [0x406073]]
  live := [⟨0x405f2d, 0x405f35, [0x406073]⟩, ⟨0x405f67, 0x405f6f, [0x406073]⟩,
    ⟨0x405fa0, 0x405fa8, [0x406073]⟩, ⟨0x406010, 0x40604a, [0x405f35, 0x406073]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x406073]⟩, ⟨0x406010, 0x40604a, [0x405fa8, 0x406073]⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
theorem takeRdiT_closed : takeRdiT.closed = true := by kept_closed takeRdiT

/-- `head`'s `rsp` under `tstr`: `0x447960` in its body. -/
theorem head_rsp_t {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) (chain : [0x406073] <+: callSites h)
    (top : Sub.Pid1Stack.topSpec st.RIP.toNat = .offs [40]) :
    st.regValue .rsp = 0x447960 := by
  have r := rsp_under inv parts past sel (c := 0x406073) (rest := []) (v := 0x447990) (d := 40)
    chain (by decide) (by decide) top
  exact BitVec.eq_of_toNat_eq (by show (st.regValue .rsp).toNat = 0x447960; omega)

/-- `rdi = 0x447960` on `takeRdiT`: `mov %rsp,%rdi` in `head` under `tstr`. -/
theorem take_rdi {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ takeRdiT.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .rdi = 0x447960 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtP inv parts past sel takeRdiT takeRdiT_closed rfl rfl rfl rfl pmem on
  rw [regs .rdi (by simp [takeRdiT])]
  simp only [takeRdiT, List.mem_cons, List.mem_nil_iff, or_false] at amem
  rcases amem with rfl | rfl | rfl
  · have pc0 : e0.before.RIP.toNat = 0x405f2a := anchor_pc rfl aon
    have mv : e0.after.regValue .rdi = e0.before.regValue .rsp :=
      (PhaseSrc.effectAt F405e70.row405f2a inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact head_rsp_t inv0 parts0 past0 sel0 aon.2.2 (by rw [pc0]; decide)
  · have pc0 : e0.before.RIP.toNat = 0x405f64 := anchor_pc rfl aon
    have mv : e0.after.regValue .rdi = e0.before.regValue .rsp :=
      (PhaseSrc.effectAt F405e70.row405f64 inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact head_rsp_t inv0 parts0 past0 sel0 aon.2.2 (by rw [pc0]; decide)
  · have pc0 : e0.before.RIP.toNat = 0x405f9d := anchor_pc rfl aon
    have mv : e0.after.regValue .rdi = e0.before.regValue .rsp :=
      (PhaseSrc.effectAt F405e70.row405f9d inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
    rw [mv]
    exact head_rsp_t inv0 parts0 past0 sel0 aon.2.2 (by rw [pc0]; decide)

/-- A store of `Dec::take` through `rdi` under `tstr` keeps the bytes from `0x447970` up. -/
theorem take_keeps {r : Row} {pc : BitVec 64} {disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp 7 disp wd)) (fit : disp.toNat + wd ≤ 16)
    (above : ∀ a, r.Q a → 0x447970 ≤ a)
    (spans : ∀ p ∈ r.live, p.lo ≤ pc.toNat → pc.toNat ≤ p.hi → p ∈ takeRdiT.live) :
    OwnStepKeeps r pc.toNat := by
  intro h s w i u es inv parts past sel at_ live step a q
  obtain ⟨p, pmem, on⟩ := live
  have l : p.lo ≤ s.RIP.toNat := on.1
  have hh : s.RIP.toNat ≤ p.hi := on.2.1
  rw [at_] at l hh
  have rdi := take_rdi inv parts past sel (spans p pmem l hh) on
  refine (spec inv sel (BitVec.eq_of_toNat_eq at_) step).1 a ?_
  rintro ⟨j, jl, ha⟩
  have ab := above a q
  have eq : (WriteCensus.gpr64 s 7 + disp + BitVec.ofNat 64 j).toNat = 0x447960 + disp.toNat + j := by
    change (s.regValue .rdi + disp + BitVec.ofNat 64 j).toNat = _
    rw [rdi, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := j) (by omega)]
    have e1 : (0x447960 : BitVec 64).toNat = 0x447960 := rfl
    rw [e1, Nat.mod_eq_of_lt (a := 0x447960 + disp.toNat) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-! ## The saved words -/

def rbxSlotT : Row where
  anchors := [Span.at 0x405e74 [0x406073]]
  live := [⟨0x405e75, 0x405fe9, [0x406073]⟩, ⟨0x405fef, 0x405ffb, [0x406073]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406073]⟩, ⟨0x406010, 0x40604a, [0x405f6f, 0x406073]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406073]⟩]
  bytes := [(0x447970, 0x447978)]
  byHand := [0x406023, 0x406027, 0x406043, 0x406046]

def r14SlotT : Row where
  anchors := [Span.at 0x405e72 [0x406073]]
  live := [⟨0x405e74, 0x405fea, [0x406073]⟩, ⟨0x405fef, 0x405ffb, [0x406073]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406073]⟩, ⟨0x406010, 0x40604a, [0x405f6f, 0x406073]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406073]⟩]
  bytes := [(0x447978, 0x447980)]
  byHand := [0x405e74, 0x406023, 0x406027, 0x406043, 0x406046]

def rbxSlotMB : Row where
  anchors := [Span.at 0x405e74 [0x4062bd], Span.at 0x405e74 [0x406320]]
  live := [⟨0x405e75, 0x405fe9, [0x4062bd]⟩, ⟨0x405fef, 0x405ffb, [0x4062bd]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd]⟩, ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd]⟩,
    ⟨0x405e75, 0x405fe9, [0x406320]⟩, ⟨0x405fef, 0x405ffb, [0x406320]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406320]⟩, ⟨0x406010, 0x40604a, [0x405f6f, 0x406320]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406320]⟩]
  bytes := [(0x447980, 0x447988)]

def r14SlotB : Row where
  anchors := [Span.at 0x405e72 [0x406320]]
  live := [⟨0x405e74, 0x405fea, [0x406320]⟩, ⟨0x405fef, 0x405ffb, [0x406320]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406320]⟩, ⟨0x406010, 0x40604a, [0x405f6f, 0x406320]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406320]⟩]
  bytes := [(0x447988, 0x447990)]

set_option maxRecDepth 65536 in
theorem rbxSlotT_closed : rbxSlotT.closed = true := by kept_closed rbxSlotT

set_option maxRecDepth 65536 in
theorem r14SlotT_closed : r14SlotT.closed = true := by kept_closed r14SlotT

set_option maxRecDepth 65536 in
theorem rbxSlotMB_closed : rbxSlotMB.closed = true := by kept_closed rbxSlotMB

set_option maxRecDepth 65536 in
theorem r14SlotB_closed : r14SlotB.closed = true := by kept_closed r14SlotB

/-- A row whose spans hold no syscall row and no crypto call. -/
theorem quiet {r : Row} (ok : r.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true) :
    ∀ p ∈ r.live, CallMisses r p := by
  intro p mem
  have q := List.all_eq_true.mp ok p mem
  rw [Bool.and_eq_true] at q
  exact PhaseSrc.calls_quiet q.1 q.2

set_option maxRecDepth 65536 in
private theorem rbxSlotT_spans {pc : Nat} (lo : 0x406010 ≤ pc) (hi : pc ≤ 0x40604a) :
    ∀ p ∈ rbxSlotT.live, p.lo ≤ pc → pc ≤ p.hi → p ∈ takeRdiT.live := by
  intro p mem l h
  simp only [rbxSlotT, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · simp only at l h; omega
  · simp only at l h; omega
  all_goals simp [takeRdiT]

set_option maxRecDepth 65536 in
private theorem r14SlotT_spans {pc : Nat} (lo : 0x406010 ≤ pc) (hi : pc ≤ 0x40604a) :
    ∀ p ∈ r14SlotT.live, p.lo ≤ pc → pc ≤ p.hi → p ∈ takeRdiT.live := by
  intro p mem l h
  simp only [r14SlotT, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · simp only at l h; omega
  · simp only at l h; omega
  all_goals simp [takeRdiT]

private theorem rbxSlotT_above : ∀ a, rbxSlotT.Q a → 0x447970 ≤ a := by
  rintro a ⟨b, bm, bl, _⟩
  simp only [rbxSlotT, List.mem_singleton] at bm
  subst bm
  exact bl

private theorem r14SlotT_above : ∀ a, r14SlotT.Q a → 0x447970 ≤ a := by
  rintro a ⟨b, bm, bl, _⟩
  simp only [r14SlotT, List.mem_singleton] at bm
  subst bm
  simp only at bl
  omega

theorem rbxSlotT_hand : ∀ pc ∈ rbxSlotT.byHand, OwnStepKeeps rbxSlotT pc := by
  intro pc mem
  simp only [rbxSlotT, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact take_keeps WriteCensus.W406010.write406023 (by decide) rbxSlotT_above
      (rbxSlotT_spans (by decide) (by decide))
  · exact take_keeps WriteCensus.W406010.write406027 (by decide) rbxSlotT_above
      (rbxSlotT_spans (by decide) (by decide))
  · exact take_keeps WriteCensus.W406010.write406043 (by decide) rbxSlotT_above
      (rbxSlotT_spans (by decide) (by decide))
  · exact take_keeps WriteCensus.W406010.write406046 (by decide) rbxSlotT_above
      (rbxSlotT_spans (by decide) (by decide))

/-- `head`'s `push %rbx` under `tstr` writes `0x447970 .. 0x447977`, below the `r14` word. -/
theorem r14SlotT_push : OwnStepKeeps r14SlotT 0x405e74 := by
  intro h s w i u es inv parts past sel at_ live step a q
  obtain ⟨p, pmem, on⟩ := live
  have l : p.lo ≤ s.RIP.toNat := on.1
  have hh : s.RIP.toNat ≤ p.hi := on.2.1
  rw [at_] at l hh
  have chain : [0x406073] <+: callSites h := by
    simp only [r14SlotT, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    rcases pmem with rfl | rfl | rfl | rfl | rfl
    · exact on.2.2
    all_goals (simp only at l hh; omega)
  have r := rsp_under inv parts past sel (c := 0x406073) (rest := []) (v := 0x447990) (d := 16)
    chain (by decide) (by decide) (by rw [at_]; decide)
  refine (WriteCensus.W405e70.write405e74 inv sel (BitVec.eq_of_toNat_eq at_) step).1 a ?_
  rintro ⟨j, jl, ha⟩
  obtain ⟨b, bm, bl, _⟩ := q
  simp only [r14SlotT, List.mem_singleton] at bm
  subst bm
  have eq : (pushAddr s + BitVec.ofNat 64 j).toNat = (s.regValue .rsp).toNat - 8 + j := by
    change (s.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega)]
    have k8 : (8 : BitVec 64).toNat = 8 := rfl
    try rw [k8]
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem r14SlotT_hand : ∀ pc ∈ r14SlotT.byHand, OwnStepKeeps r14SlotT pc := by
  intro pc mem
  simp only [r14SlotT, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact r14SlotT_push
  · exact take_keeps WriteCensus.W406010.write406023 (by decide) r14SlotT_above
      (r14SlotT_spans (by decide) (by decide))
  · exact take_keeps WriteCensus.W406010.write406027 (by decide) r14SlotT_above
      (r14SlotT_spans (by decide) (by decide))
  · exact take_keeps WriteCensus.W406010.write406043 (by decide) r14SlotT_above
      (r14SlotT_spans (by decide) (by decide))
  · exact take_keeps WriteCensus.W406010.write406046 (by decide) r14SlotT_above
      (r14SlotT_spans (by decide) (by decide))

set_option maxRecDepth 65536 in
theorem rbxSlotT_holds {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) :
    rbxSlotT.Holds h s :=
  Row.holds_of_parts rbxSlotT rbxSlotT_closed rbxSlotT_hand (quiet (by decide +kernel))
    (fun _ m => by simp [rbxSlotT] at m) inv parts past

set_option maxRecDepth 65536 in
theorem r14SlotT_holds {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) :
    r14SlotT.Holds h s :=
  Row.holds_of_parts r14SlotT r14SlotT_closed r14SlotT_hand (quiet (by decide +kernel))
    (fun _ m => by simp [r14SlotT] at m) inv parts past

set_option maxRecDepth 65536 in
theorem rbxSlotMB_holds {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) :
    rbxSlotMB.Holds h s :=
  Row.holds_of_parts rbxSlotMB rbxSlotMB_closed (fun _ m => by simp [rbxSlotMB] at m)
    (quiet (by decide +kernel)) (fun _ m => by simp [rbxSlotMB] at m) inv parts past

set_option maxRecDepth 65536 in
theorem r14SlotB_holds {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) :
    r14SlotB.Holds h s :=
  Row.holds_of_parts r14SlotB r14SlotB_closed (fun _ m => by simp [r14SlotB] at m)
    (quiet (by decide +kernel)) (fun _ m => by simp [r14SlotB] at m) inv parts past


/-! ## The words `head` pushed -/

/-- `head`'s push of `rbx` (`0x405e74`) under the CALL at `c` with `rsp = a + 0x20`. -/
theorem push_rbx {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i0 : StepInputs} (inv0 : Invariant installed h0 e0.before w0)
    (parts0 : Parts h0 e0.before)
    (past0 : ∀ {pre x tail}, h0 = pre ++ x :: tail → Parts pre x.before)
    (sel0 : Control.selected e0.before)
    (step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events)
    {c a : Nat} (rc : Sub.Pid1Stack.rspIn c = (a + 0x20, a + 0x20)) (small : a + 0x20 < 2 ^ 64)
    (inb : ⟨0x405e70, 0x405e74, [c]⟩ ∈ rbxIn.live)
    (on : onSpan h0 (ThreadContext.capture e0.before) (Span.at 0x405e74 [c])) :
    memLoad e0.after.external (BitVec.ofNat 64 a) 64 = 0x447b10 ∧ Control.selected e0.after := by
  have pc0 : e0.before.RIP.toNat = 0x405e74 := anchor_pc rfl on
  have at0 : e0.before.RIP = 0x405e74 := BitVec.eq_of_toNat_eq pc0
  have r := rsp_under inv0 parts0 past0 sel0 (c := c) (rest := []) (v := a + 0x20) (d := 16)
    on.2.2 rc (by omega) (by rw [pc0]; decide)
  have wr : memLoad e0.after.external (e0.before.regValue .rsp - 8) 64 =
      e0.before.regValue .rbx :=
    (PhaseSrc.effectAt F405e70.row405e74 inv0 sel0 step0 at0).writes.2
  rw [sub8_eq (n := a) (by omega) (by omega)] at wr
  refine ⟨?_, PhaseSrc.selected_after F405e70.row405e74 inv0 sel0 step0 at0⟩
  rw [wr]
  exact rbx_in_at inv0 parts0 past0 sel0 inb
    ⟨by show 0x405e70 ≤ e0.before.RIP.toNat; omega,
      by show e0.before.RIP.toNat ≤ 0x405e74; omega, on.2.2⟩

/-- `head`'s push of `r14` (`0x405e72`) under the CALL at `c` with `rsp = a + 0x18`. -/
theorem push_r14 {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i0 : StepInputs} (inv0 : Invariant installed h0 e0.before w0)
    (parts0 : Parts h0 e0.before)
    (past0 : ∀ {pre x tail}, h0 = pre ++ x :: tail → Parts pre x.before)
    (sel0 : Control.selected e0.before)
    (step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events)
    {c a : Nat} (rc : Sub.Pid1Stack.rspIn c = (a + 0x18, a + 0x18)) (small : a + 0x18 < 2 ^ 64)
    (inb : ⟨0x405e70, 0x405e72, [c]⟩ ∈ r14In.live)
    (on : onSpan h0 (ThreadContext.capture e0.before) (Span.at 0x405e72 [c])) :
    memLoad e0.after.external (BitVec.ofNat 64 a) 64 = 0x447a50 ∧ Control.selected e0.after := by
  have pc0 : e0.before.RIP.toNat = 0x405e72 := anchor_pc rfl on
  have at0 : e0.before.RIP = 0x405e72 := BitVec.eq_of_toNat_eq pc0
  have r := rsp_under inv0 parts0 past0 sel0 (c := c) (rest := []) (v := a + 0x18) (d := 8)
    on.2.2 rc (by omega) (by rw [pc0]; decide)
  have wr : memLoad e0.after.external (e0.before.regValue .rsp - 8) 64 =
      e0.before.regValue .r14 :=
    (PhaseSrc.effectAt F405e70.row405e72 inv0 sel0 step0 at0).writes.2
  rw [sub8_eq (n := a) (by omega) (by omega)] at wr
  refine ⟨?_, PhaseSrc.selected_after F405e70.row405e72 inv0 sel0 step0 at0⟩
  rw [wr]
  exact r14_in_at inv0 parts0 past0 sel0 inb
    ⟨by show 0x405e70 ≤ e0.before.RIP.toNat; omega,
      by show e0.before.RIP.toNat ≤ 0x405e72; omega, on.2.2⟩

/-- `tstr`'s `rbx`, saved at `0x447970`. -/
theorem rbx_slot_t {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ rbxSlotT.live)
    (on : onSpan h (ThreadContext.capture st) p) :
    memLoad st.external (BitVec.ofNat 64 0x447970) 64 = 0x447b10 :=
  slot_val (R := rbxSlotT) rbxSlotT_holds rfl (by simp [rbxSlotT]) (by decide) (by decide)
    (fun inv0 parts0 past0 sel0 step0 anch => by
      obtain ⟨q, qm, qon⟩ := anch
      simp only [rbxSlotT, List.mem_singleton] at qm
      subst qm
      exact push_rbx inv0 parts0 past0 sel0 step0 (c := 0x406073) (by decide) (by decide)
        (by simp [rbxIn]) qon)
    inv parts past sel pmem on

/-- `map_max`'s and `bstr_max`'s `rbx`, saved at `0x447980`. -/
theorem rbx_slot_mb {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ rbxSlotMB.live)
    (on : onSpan h (ThreadContext.capture st) p) :
    memLoad st.external (BitVec.ofNat 64 0x447980) 64 = 0x447b10 :=
  slot_val (R := rbxSlotMB) rbxSlotMB_holds rfl (by simp [rbxSlotMB]) (by decide) (by decide)
    (fun inv0 parts0 past0 sel0 step0 anch => by
      obtain ⟨q, qm, qon⟩ := anch
      simp only [rbxSlotMB, List.mem_cons, List.mem_nil_iff, or_false] at qm
      rcases qm with rfl | rfl
      · exact push_rbx inv0 parts0 past0 sel0 step0 (c := 0x4062bd) (by decide) (by decide)
          (by simp [rbxIn]) qon
      · exact push_rbx inv0 parts0 past0 sel0 step0 (c := 0x406320) (by decide) (by decide)
          (by simp [rbxIn]) qon)
    inv parts past sel pmem on

/-- `tstr`'s `r14`, saved at `0x447978`. -/
theorem r14_slot_t {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ r14SlotT.live)
    (on : onSpan h (ThreadContext.capture st) p) :
    memLoad st.external (BitVec.ofNat 64 0x447978) 64 = 0x447a50 :=
  slot_val (R := r14SlotT) r14SlotT_holds rfl (by simp [r14SlotT]) (by decide) (by decide)
    (fun inv0 parts0 past0 sel0 step0 anch => by
      obtain ⟨q, qm, qon⟩ := anch
      simp only [r14SlotT, List.mem_singleton] at qm
      subst qm
      exact push_r14 inv0 parts0 past0 sel0 step0 (c := 0x406073) (by decide) (by decide)
        (by simp [r14In]) qon)
    inv parts past sel pmem on

/-- `bstr_max`'s `r14`, saved at `0x447988`. -/
theorem r14_slot_b {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ r14SlotB.live)
    (on : onSpan h (ThreadContext.capture st) p) :
    memLoad st.external (BitVec.ofNat 64 0x447988) 64 = 0x447a50 :=
  slot_val (R := r14SlotB) r14SlotB_holds rfl (by simp [r14SlotB]) (by decide) (by decide)
    (fun inv0 parts0 past0 sel0 step0 anch => by
      obtain ⟨q, qm, qon⟩ := anch
      simp only [r14SlotB, List.mem_singleton] at qm
      subst qm
      exact push_r14 inv0 parts0 past0 sel0 step0 (c := 0x406320) (by decide) (by decide)
        (by simp [r14In]) qon)
    inv parts past sel pmem on

/-! ## Out of `head` -/

def rbxOut : Row where
  anchors := [Span.at 0x405fe9 [0x406073], Span.at 0x405fe9 [0x4062bd], Span.at 0x405fe9 [0x406320]]
  live := [⟨0x405fea, 0x405fee, [0x406073]⟩, ⟨0x405fea, 0x405fee, [0x4062bd]⟩,
    ⟨0x405fea, 0x405fee, [0x406320]⟩, ⟨0x406078, 0x4060b8, []⟩, ⟨0x4060be, 0x40629e, []⟩,
    ⟨0x4062c2, 0x4062f4, []⟩, ⟨0x4062f7, 0x406302, []⟩, ⟨0x406325, 0x40635b, []⟩,
    ⟨0x406360, 0x406397, []⟩]
  regs := [.rbx]

def r14Out : Row where
  anchors := [Span.at 0x405fea [0x406073], Span.at 0x405fea [0x406320]]
  live := [⟨0x405fec, 0x405fee, [0x406073]⟩, ⟨0x405fec, 0x405fee, [0x406320]⟩,
    ⟨0x406078, 0x4060b9, []⟩, ⟨0x4060be, 0x40629e, []⟩, ⟨0x406325, 0x40635c, []⟩,
    ⟨0x406360, 0x406398, []⟩]
  regs := [.r14]

set_option maxRecDepth 65536 in
theorem rbxOut_closed : rbxOut.closed = true := by kept_closed rbxOut

set_option maxRecDepth 65536 in
theorem r14Out_closed : r14Out.closed = true := by kept_closed r14Out

/-- `rbx = 0x447b10` on `rbxOut`: `head`'s `pop %rbx` (`0x405fe9`) reads the saved word. -/
theorem rbx_out_at {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ rbxOut.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .rbx = 0x447b10 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtP inv parts past sel rbxOut rbxOut_closed rfl rfl rfl rfl pmem on
  rw [regs .rbx (by simp [rbxOut])]
  have pop : e0.before.RIP = 0x405fe9 →
      e0.after.regValue .rbx = memLoad e0.before.external (e0.before.regValue .rsp) 64 :=
    fun at0 => (PhaseSrc.effectAt F405e70.row405fe9 inv0 sel0 step0 at0).writes.1
  simp only [rbxOut, List.mem_cons, List.mem_nil_iff, or_false] at amem
  rcases amem with rfl | rfl | rfl
  · have pc0 : e0.before.RIP.toNat = 0x405fe9 := anchor_pc rfl aon
    have r := rsp_under inv0 parts0 past0 sel0 (c := 0x406073) (rest := []) (v := 0x447990)
      (d := 24) aon.2.2 (by decide) (by decide) (by rw [pc0]; decide)
    have rs : e0.before.regValue .rsp = BitVec.ofNat 64 0x447970 := toNat_eq_of (by omega)
    rw [pop (BitVec.eq_of_toNat_eq pc0), rs]
    exact rbx_slot_t inv0 parts0 past0 sel0 (p := ⟨0x405e75, 0x405fe9, [0x406073]⟩)
      (by simp [rbxSlotT])
      ⟨by show 0x405e75 ≤ e0.before.RIP.toNat; omega,
        by show e0.before.RIP.toNat ≤ 0x405fe9; omega, aon.2.2⟩
  · have pc0 : e0.before.RIP.toNat = 0x405fe9 := anchor_pc rfl aon
    have r := rsp_under inv0 parts0 past0 sel0 (c := 0x4062bd) (rest := []) (v := 0x4479a0)
      (d := 24) aon.2.2 (by decide) (by decide) (by rw [pc0]; decide)
    have rs : e0.before.regValue .rsp = BitVec.ofNat 64 0x447980 := toNat_eq_of (by omega)
    rw [pop (BitVec.eq_of_toNat_eq pc0), rs]
    exact rbx_slot_mb inv0 parts0 past0 sel0 (p := ⟨0x405e75, 0x405fe9, [0x4062bd]⟩)
      (by simp [rbxSlotMB])
      ⟨by show 0x405e75 ≤ e0.before.RIP.toNat; omega,
        by show e0.before.RIP.toNat ≤ 0x405fe9; omega, aon.2.2⟩
  · have pc0 : e0.before.RIP.toNat = 0x405fe9 := anchor_pc rfl aon
    have r := rsp_under inv0 parts0 past0 sel0 (c := 0x406320) (rest := []) (v := 0x4479a0)
      (d := 24) aon.2.2 (by decide) (by decide) (by rw [pc0]; decide)
    have rs : e0.before.regValue .rsp = BitVec.ofNat 64 0x447980 := toNat_eq_of (by omega)
    rw [pop (BitVec.eq_of_toNat_eq pc0), rs]
    exact rbx_slot_mb inv0 parts0 past0 sel0 (p := ⟨0x405e75, 0x405fe9, [0x406320]⟩)
      (by simp [rbxSlotMB])
      ⟨by show 0x405e75 ≤ e0.before.RIP.toNat; omega,
        by show e0.before.RIP.toNat ≤ 0x405fe9; omega, aon.2.2⟩

/-- `r14 = 0x447a50` on `r14Out`: `head`'s `pop %r14` (`0x405fea`) reads the saved word. -/
theorem r14_out_at {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ r14Out.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .r14 = 0x447a50 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtP inv parts past sel r14Out r14Out_closed rfl rfl rfl rfl pmem on
  rw [regs .r14 (by simp [r14Out])]
  have pop : e0.before.RIP = 0x405fea →
      e0.after.regValue .r14 = memLoad e0.before.external (e0.before.regValue .rsp) 64 :=
    fun at0 => (PhaseSrc.effectAt F405e70.row405fea inv0 sel0 step0 at0).writes.1
  simp only [r14Out, List.mem_cons, List.mem_nil_iff, or_false] at amem
  rcases amem with rfl | rfl
  · have pc0 : e0.before.RIP.toNat = 0x405fea := anchor_pc rfl aon
    have r := rsp_under inv0 parts0 past0 sel0 (c := 0x406073) (rest := []) (v := 0x447990)
      (d := 16) aon.2.2 (by decide) (by decide) (by rw [pc0]; decide)
    have rs : e0.before.regValue .rsp = BitVec.ofNat 64 0x447978 := toNat_eq_of (by omega)
    rw [pop (BitVec.eq_of_toNat_eq pc0), rs]
    exact r14_slot_t inv0 parts0 past0 sel0 (p := ⟨0x405e74, 0x405fea, [0x406073]⟩)
      (by simp [r14SlotT])
      ⟨by show 0x405e74 ≤ e0.before.RIP.toNat; omega,
        by show e0.before.RIP.toNat ≤ 0x405fea; omega, aon.2.2⟩
  · have pc0 : e0.before.RIP.toNat = 0x405fea := anchor_pc rfl aon
    have r := rsp_under inv0 parts0 past0 sel0 (c := 0x406320) (rest := []) (v := 0x4479a0)
      (d := 16) aon.2.2 (by decide) (by decide) (by rw [pc0]; decide)
    have rs : e0.before.regValue .rsp = BitVec.ofNat 64 0x447988 := toNat_eq_of (by omega)
    rw [pop (BitVec.eq_of_toNat_eq pc0), rs]
    exact r14_slot_b inv0 parts0 past0 sel0 (p := ⟨0x405e74, 0x405fea, [0x406320]⟩)
      (by simp [r14SlotB])
      ⟨by show 0x405e74 ≤ e0.before.RIP.toNat; omega,
        by show e0.before.RIP.toNat ≤ 0x405fea; omega, aon.2.2⟩

/-! ## At the callers' PCs -/

/-- The `rbx` stores and loads of `tstr`, `map_max` and `bstr_max` after `head`. -/
def rbxOutPCs : List Nat :=
  [0x4060a7, 0x4060ad, 0x4060b2, 0x40628c, 0x406295,
    0x4062e4, 0x4062ea, 0x4062ef, 0x4062f7, 0x4062fd,
    0x406348, 0x40634e, 0x406351, 0x406373, 0x40638d, 0x406390]

/-- The `r14` loads and stores of `tstr` and `bstr_max` after `head`. -/
def r14OutPCs : List Nat :=
  [0x406094, 0x406098, 0x4060d3, 0x4060da, 0x406360, 0x406364, 0x406386, 0x406389]

private theorem rbxOut_cover : ∀ pc ∈ rbxOutPCs,
    ∃ p ∈ rbxOut.live, p.chain = [] ∧ p.lo ≤ pc ∧ pc ≤ p.hi := by
  decide +kernel

private theorem r14Out_cover : ∀ pc ∈ r14OutPCs,
    ∃ p ∈ r14Out.live, p.chain = [] ∧ p.lo ≤ pc ∧ pc ≤ p.hi := by
  decide +kernel

/-- `rbx = 0x447b10` at the PCs of `rbxOutPCs`. -/
theorem rbx_out_pc {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) (at_ : st.RIP.toNat ∈ rbxOutPCs) :
    st.regValue .rbx = 0x447b10 := by
  obtain ⟨p, pmem, ch, l, hh⟩ := rbxOut_cover _ at_
  exact rbx_out_at inv parts past sel pmem ⟨l, hh, by rw [ch]; exact List.nil_prefix⟩

/-- `r14 = 0x447a50` at the PCs of `r14OutPCs`. -/
theorem r14_out_pc {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) (at_ : st.RIP.toNat ∈ r14OutPCs) :
    st.regValue .r14 = 0x447a50 := by
  obtain ⟨p, pmem, ch, l, hh⟩ := r14Out_cover _ at_
  exact r14_out_at inv parts past sel pmem ⟨l, hh, by rw [ch]; exact List.nil_prefix⟩

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Src.Arms
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MemcpyDocStep
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MemcpyStatement
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.MemcpyLeg
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsZeroSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateSince
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.StateStepSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4011a0P18

/-! # The document exit back to the memcpy CALL, with the state byte

`docExitByte_src`: at `gate_main`'s `0x400d4d` with a non-negative `rax`, at a state with source
facts, there is an earlier edge `e1` of the history at the document memcpy's CALL `0x40309a`
(PID 1 selected, a run step, the invariant and source facts at its source), and the state byte
`0x5510e0` is the same at the current state and at the CALL.

The walk is `Doc/Exit.lean`'s (`docExitAt`), backwards along the same rows: `retRow` (anchor
`0x400043`), `r11Row` (anchor `0x40002a`), `exitRow` (anchor `0x4030d8`, or `0x4057dd` with
`rax = -1`, excluded by the sign), `docRow` (anchor memcpy's RET `0x40681e`), then the memcpy back
to its CALL. Each row holds at a state with source facts through `WeightsSrc.holds_srcS`, with
`exitRow`'s dead spans from `Src.armExitsNeverS` (`Doc/Src/Arms.lean`) and `docRow`'s zero-loop
stores from `PhaseLoops.Zero.zero_withinS`. The memcpy leg here is the shape of
`Doc/MemcpyDoc.lean`'s `memcpyDocLeg` (the CALL edge, and every body edge at a memcpy
instruction) with `Pid1RetAlignedOwn` and `Pid1LiveFramesOwn` read from the source facts at the
RET; the copy relation and `DocCall` are not needed.

The byte: no live span of the four rows holds a writer PC (`State.WritersOff`), so along each row
`State.byte_suffix_revS` keeps it from the anchor step's end; the anchor PCs, the CALL and the
memcpy instructions are not writers either, so `State.StateStepS`
(`State.stateStepS_of_spill Pid1Prov.outputSpill`) keeps it across those edges.

The rows, `anchored_at`, `doc_call` and the `Pid1Entries.Phase` helpers `ctxOf`, `here_of` and
`pc_of_at` are copies (their modules reach the history induction). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Pid1Entries.WeightsSrc

/-! ## Copies -/

abbrev ctxOf (s : KernelState) : ThreadContext := ThreadContext.capture s

theorem here_of {s : KernelState} (sel : Control.selected s) : Here s (ctxOf s) :=
  Or.inl (Control.activeContext sel.1 sel.2)

theorem pc_of_at {s : KernelState} {p : Span} {a : Nat} (l : p.lo = a) (r : p.hi = a)
    (lo : p.lo ≤ (ctxOf s).RIP.toNat) (hi : (ctxOf s).RIP.toNat ≤ p.hi)
    (small : a < 2 ^ 64 := by decide) : s.RIP = BitVec.ofNat 64 a := by
  have e : s.RIP.toNat = a := by
    have : (ctxOf s).RIP.toNat = a := by omega
    exact this
  apply BitVec.eq_of_toNat_eq
  rw [e]
  exact (Nat.mod_eq_of_lt small).symm

theorem anchored_at {r : Row} (ret : r.returns = []) {h0 : List Edge} {e0 : Edge}
    (anch : r.Anchored h0 e0) : ∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture e0.before) p := by
  rcases anch with ⟨_, p, mem, on⟩ | ⟨p, mem, _⟩
  · exact ⟨p, mem, on⟩
  · rw [ret] at mem
    cases mem

/-! ### The rows (`Doc/ExitRows.lean`) -/

section ExitRowsCopy

def docRow : Row where
  anchors := [Span.at 0x40681e (0x40309a :: ch)]
  live := [⟨0x4030a0, 0x4030d8, ch⟩]
  regs := [.r14]
  bytes := [(0x5510e9, 0x554723)]
  byHand := [0x4030a5, 0x4030aa, 0x4030af, 0x4030b4, 0x4030b9, 0x4030be, 0x4030c3, 0x4030c8]

def exitRow : Row where
  anchors := [Span.at 0x4030d8 ch, Span.at 0x4057dd ch]
  live := [⟨0x4030db, 0x4030db, ch⟩, ⟨0x4057e4, 0x4057f5, ch⟩, ⟨0x400025, 0x40002a, [0x400d48]⟩]
  dead := [⟨0x402bd8, 0x402bda, ch⟩, ⟨0x4030e0, 0x40310c, ch⟩]
  regs := [.rax]
  bytes := [(0x5510e9, 0x554723)]

def r11Row : Row where
  anchors := [Span.at 0x40002a [0x400d48]]
  live := [⟨0x40002d, 0x400043, [0x400d48]⟩, ⟨0x400047, 0x400082, [0x40003e, 0x400d48]⟩]
  regs := [.r11]
  bytes := [(0x5510e9, 0x554723)]

def retRow : Row where
  anchors := [Span.at 0x400043 [0x400d48]]
  live := [⟨0x400046, 0x400046, [0x400d48]⟩, ⟨0x400d4d, 0x400d4d, []⟩]
  regs := [.rax]
  bytes := [(0x5510e9, 0x554723)]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem doc_closed : docRow.closed = true := by kept_closed docRow
theorem exit_closed : exitRow.closed = true := by kept_closed exitRow
theorem r11_closed : r11Row.closed = true := by kept_closed r11Row
theorem ret_closed : retRow.closed = true := by kept_closed retRow

end ExitRowsCopy

/-! ### The rows hold at a state with source facts -/

theorem doc_handS : ∀ pc ∈ docRow.byHand, OwnStepKeepsS docRow pc := by
  intro pc mem h s w i u es inv src sel at_ _ step a q
  have keep := PhaseLoops.Zero.zero_withinS pc mem inv src sel at_ step a
  obtain ⟨p, pm, l, r⟩ := q
  simp only [docRow, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have l' : 0x5510e9 ≤ a := l
  exact keep (Or.inr (by omega))

/-- A span with no syscall row and no crypto call misses every call's buffer. -/
theorem quietS {r : Row} {p : Span} (sys : Pid1Entries.Phase.noSys p = true)
    (crypto : Pid1Entries.Phase.noCrypto p = true) : CallMissesS r p :=
  CallMissesP.toS (CallMisses.toP (Pid1Entries.Phase.calls_quiet sys crypto))

theorem doc_callsS : ∀ p ∈ docRow.live, CallMissesS docRow p := by
  intro p mem
  simp only [docRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  subst mem
  exact quietS (by decide +kernel) (by decide +kernel)

theorem exit_callsS : ∀ p ∈ exitRow.live, CallMissesS exitRow p := by
  intro p mem
  simp only [exitRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact quietS (by decide +kernel) (by decide +kernel)

theorem r11_callsS : ∀ p ∈ r11Row.live, CallMissesS r11Row p := by
  intro p mem
  simp only [r11Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl <;> exact quietS (by decide +kernel) (by decide +kernel)

theorem ret_callsS : ∀ p ∈ retRow.live, CallMissesS retRow p := by
  intro p mem
  simp only [retRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl <;> exact quietS (by decide +kernel) (by decide +kernel)

theorem doc_holdsS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    docRow.Holds h s :=
  holds_srcS docRow doc_closed doc_handS doc_callsS (fun _ mem => by simp [docRow] at mem) inv src

theorem exit_holdsS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    exitRow.Holds h s :=
  holds_srcS exitRow exit_closed (fun _ mem => by simp [exitRow] at mem) exit_callsS
    (fun p mem => by
      simp only [exitRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with rfl | rfl
      · exact armExitsNeverS.1
      · exact armExitsNeverS.2) inv src

theorem r11_holdsS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    r11Row.Holds h s :=
  holds_srcS r11Row r11_closed (fun _ mem => by simp [r11Row] at mem) r11_callsS
    (fun _ mem => by simp [r11Row] at mem) inv src

theorem ret_holdsS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    retRow.Holds h s :=
  holds_srcS retRow ret_closed (fun _ mem => by simp [retRow] at mem) ret_callsS
    (fun _ mem => by simp [retRow] at mem) inv src

/-! ## The state byte along the walk -/

open Pid1Entries.State in
/-- Along a row's edges after its anchor step (`Row.Since`'s stay and last-anchor clauses), the
state byte is the one at the anchor step's end (`since_byteS` without the existential). -/
theorem byte_since {r : Row} (off : WritersOff r = true) (step : StateStepS)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s w}
    (inv : Invariant installed (h0 ++ e0 :: rest) s w) (src : SourceFacts (h0 ++ e0 :: rest) s)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    (noAnch : ∀ pre x post j, rest = pre ++ x :: post → x.decision = .run j →
      Control.selected x.before → ¬ r.Anchored (h0 ++ e0 :: pre) x) :
    Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  rw [← List.reverse_reverse rest] at inv src stay noAnch
  exact byte_suffix_revS r off step h0 e0 rest.reverse inv src stay noAnch

open Pid1Entries.State in
/-- Along edges whose PID-1 runs are not at a writer PC, the state byte is kept. -/
theorem byte_path (step : StateStepS) (h0 : List Edge) (e0 : Edge) :
    ∀ (l : List Edge) {s w}, Invariant installed (h0 ++ e0 :: l.reverse) s w →
      SourceFacts (h0 ++ e0 :: l.reverse) s →
      (∀ x ∈ l, ∀ j, x.decision = .run j → Control.selected x.before →
        x.before.RIP.toNat ∉ writerPCs) →
      Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  intro l
  induction l with
  | nil =>
    intro s w inv _ _
    rw [(Cut.reached_snoc (g := h0) (x := e0) inv.reached).2]
  | cons x l ih =>
    intro s w inv src off
    have split : h0 ++ e0 :: (x :: l).reverse = (h0 ++ e0 :: l.reverse) ++ [x] := by simp
    rw [split] at inv src
    obtain ⟨stepX, xs⟩ := Cut.reached_snoc inv.reached
    obtain ⟨c, invX⟩ := inv_cut inv (pre := h0 ++ e0 :: l.reverse) (x := x) (tail := []) rfl
    have srcX : SourceFacts (h0 ++ e0 :: l.reverse) x.before := src_prefix src (tail := []) rfl
    have old := ih invX srcX (fun y m => off y (List.mem_cons_of_mem _ m))
    rw [← xs, step invX srcX stepX (fun j dec sel => off x List.mem_cons_self j dec sel), old]

open Pid1Entries.State in
/-- A PID-1 run step at a PC that is not a writer keeps the state byte. -/
theorem anchor_byte (step : StateStepS) {h0 : List Edge} {e0 : Edge} {w0 i}
    (inv0 : Invariant installed h0 e0.before w0) (src0 : SourceFacts h0 e0.before)
    (st : Engine.step P e0.before (.run i) = .next e0.after e0.events)
    (off : e0.before.RIP.toNat ∉ writerPCs) :
    Control.gateByte e0.after stateAddr = Control.gateByte e0.before stateAddr :=
  step inv0 src0 st (fun _ _ _ => off)

/-- No memcpy instruction is a writer of the state byte. -/
theorem memcpy_not_writer (op : ProvableZdr.Gate.Contracts.Wire.Memcpy.Instruction) :
    op.pc.toNat ∉ Pid1Entries.State.writerPCs := by
  cases op with
  | plain o => cases o <;> decide
  | moves p => cases p <;> decide
  | ret => decide

/-! ## The memcpy, from its RET back to its CALL (`Doc/MemcpyDoc.lean`) -/

section MemcpyShape
open LinuxUserProofs X86 X86Proofs X86Proofs.Lift CryptoBridge CallSetup
open ProvableZdr.Gate.Contracts.Wire Memcpy

/-- The CALL `0x40309a` (through the GOT slot `0x4072e8`): it enters memcpy, keeps every GPR
but `rsp` and the kernel tables, and writes only its return slot. -/
theorem doc_call {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40309a) (step : Engine.step P s (.run i) = .next u es) :
    u.RIP = 0x4067f0 ∧ (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      stackPtr u = stackPtr s - 8 ∧ KernelTables s u ∧
      ∀ a, (∀ j < 8, (pushAddr s + BitVec.ofNat 64 j).toNat ≠ a) →
        Control.gateByte u a = Control.gateByte s a := by
  have m := inv.endpoint.refined.machine
  have spec := Census.F4011a0P07.step40309a inv sel pc step
  obtain ⟨row, _, rowPC, _⟩ := gateCallSite_of_length (pc := 0x40309a) (n := 6) (by decide +kernel)
  have ip : s.RIP = row.pc := pc.trans rowPC
  obtain ⟨_, stored⟩ := row.effect m sel ip step
  refine ⟨spec.2.2.1, fun r hr => row.register m sel ip step r hr, spec.2.1.1,
    (row.enter m sel ip step).2.2.2.1, ?_⟩
  intro a away
  apply gateByte_of_store_list m sel (stored.trans (applyWrites_byteStores ..))
  intro x mem
  simp only [callEffect, pushEffect, List.flatMap_cons, List.flatMap_nil, writeBytes,
    List.nil_append, List.append_nil] at mem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
  exact away j (List.mem_range.mp hj)

/-- Every edge of a memcpy body starts at a memcpy instruction, PID 1 alone (memcpy is a
leaf); `Doc/MemcpyDoc.lean`'s `memcpy_body_selected` before its last step. -/
theorem memcpy_body_at {pre body : List Edge} {start s w}
    (solo : Solo pid1 start) (entry : start.RIP = 0x4067f0)
    (interval : FrameInterval body []) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) :
    ∀ y ∈ body, Key.AtMemcpy y.before := by
  intro y mem
  obtain ⟨front, back, rfl⟩ := List.append_of_mem mem
  obtain ⟨a, pre'⟩ := Key.FrameInterval.prefix' interval (front := front ++ [y]) (back := back) (by simp)
  obtain ⟨m, p1, p2⟩ := Key.path_split' path
  obtain ⟨rfl, step, _⟩ := Key.path_head' p2
  obtain ⟨v, cut⟩ := inv.prefix (pre ++ front).length y (by simp)
  have atY : Invariant installed (pre ++ front) y.before v := by
    simpa only [← List.append_assoc, List.take_left] using cut
  have holds : ∀ {a'}, FrameInterval front a' → a' = [] ∧ Key.AtMemcpy y.before := fun iv =>
    field_in_leaf_frame Key.AtMemcpy (fun src old st => Key.atMemcpy_advance src old st)
      ⟨solo, .plain .save, entry⟩ iv p1 atY
  have atM : Key.AtMemcpy y.before := by
    rcases Key.FrameInterval.snoc_inv pre' with ⟨iv, _⟩ | ⟨_, _, _, iv, _⟩ | ⟨_, iv, _⟩
    · exact (holds iv).2
    · exact (holds iv).2
    · exact (holds iv).2
  exact atM

/-- The shape of `memcpyDocLeg` at a state with source facts: at memcpy's RET under the CALL
`0x40309a`, the history splits at the CALL edge, which is a selected run step from `0x40309a`
with its invariant, and every edge of the body starts at a memcpy instruction. -/
theorem memcpyDocShape_src {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i}
    (inv0 : Invariant installed h0 e0.before w0) (src0 : SourceFacts h0 e0.before)
    (sel0 : Control.selected e0.before) (pc0 : e0.before.RIP = 0x40681e)
    (step : Engine.step P e0.before (.run i) = .next e0.after e0.events)
    (chain : [0x40309a] <+: Sub.Kept.callSites h0) :
    ∃ pre call body c j, h0 = pre ++ call :: body ∧ Invariant installed pre call.before c ∧
      Control.selected call.before ∧ call.decision = .run j ∧ call.before.RIP.toNat = 0x40309a ∧
      ∀ y ∈ body, Key.AtMemcpy y.before := by
  have lo : 0x400000 ≤ e0.before.RIP.toNat := by rw [pc0]; decide
  have hi : e0.before.RIP.toNat < 0x407000 := by rw [pc0]; decide
  have op : Qemu.image.byte (0x23000 + (e0.before.RIP.toNat - 0x400000)) = 0xc3 := by
    rw [pc0]; decide +kernel
  obtain ⟨f, older, head, top⟩ := Pid1Entries.retAlignedAt_of_src src0 inv0 sel0 lo hi op
  have saved := src0.extra.liveFrames f (head ▸ List.mem_cons_self)
  obtain ⟨_, _, ext⟩ := gate_ret_step inv0.endpoint.refined.machine sel0 lo hi op step
  have selU : Control.selected e0.after := by simpa only [Control.selected, ext] using sel0
  have landed : parentAt e0.after e0.after.RIP := ⟨_, Control.activeContext selU.1 selU.2, rfl⟩
  obtain ⟨pre, body, c, j, split, olderEq, interval, arch, decision, selC, _, _, _, _, _, _⟩ :=
    ret_origin_of_slot inv0 sel0 lo hi op step landed head saved top
  have callNat : f.edge.before.RIP.toNat = 0x40309a := by
    have hd : (Sub.Kept.callSites h0).head? = some f.edge.before.RIP.toNat := by
      simp [Sub.Kept.callSites, head]
    obtain ⟨rest, eq⟩ := chain
    rw [← eq] at hd
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hd
    exact hd.symm
  have callPC : f.edge.before.RIP = 0x40309a := BitVec.eq_of_toNat_eq callNat
  have outside : ¬ ChildWindow f.edge.before.RIP.toNat := by rw [callNat]; decide
  have soloC := dispatcher_solo arch.endpoint selC outside
  obtain ⟨st, path⟩ := last_segment (e := f.edge) (split ▸ inv0.reached)
  rw [decision] at st
  obtain ⟨entry, _, _, tables, _⟩ := doc_call arch selC callPC st
  have soloE : Solo pid1 f.edge.after := soloC.of_tables tables
  have invB : Invariant installed ((pre ++ [f.edge]) ++ body) e0.before w0 := by
    simpa [split] using inv0
  exact ⟨pre, f.edge, body, c, j, split, arch, selC, decision, callNat,
    memcpy_body_at soloE entry interval path invB⟩

end MemcpyShape

/-! ## The walk -/

open Pid1Entries.State in
/-- **The document exit back to the memcpy CALL, with the state byte.** At `0x400d4d` with a
non-negative `rax`, at a state with source facts: the memcpy CALL edge `e1` at `0x40309a`, with
its invariant and source facts, and the state byte `0x5510e0` is the same as at its source. -/
theorem docExitByte_src : ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
    Control.selected s → s.RIP.toNat = 0x400d4d → (s.regValue .rax).msb = false →
    ∃ h1 e1 w1 rest i1, h = h1 ++ e1 :: rest ∧ Invariant installed h1 e1.before w1 ∧
      SourceFacts h1 e1.before ∧ Control.selected e1.before ∧ e1.decision = .run i1 ∧
      e1.before.RIP.toNat = 0x40309a ∧
      Control.gateByte s 0x5510e0 = Control.gateByte e1.before 0x5510e0 := by
  intro h s w inv src sel pc pos
  have step : StateStepS := stateStepS_of_spill Pid1Prov.outputSpill
  -- `retRow` at `0x400d4d`
  obtain ⟨h0, e0, w0, rest0, i0, eq0, inv0, dec0, sel0, anch0, regs0, _, stay0, noAnch0⟩ :=
    ret_holdsS inv src (ctxOf s) (here_of sel) ⟨⟨0x400d4d, 0x400d4d, []⟩, by simp [retRow],
      by show 0x400d4d ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x400d4d; omega,
      List.nil_prefix⟩
  have src0 : SourceFacts h0 e0.before := src_prefix src eq0
  have b0 := byte_since (r := retRow) (by decide) step (by rw [← eq0]; exact inv)
    (by rw [← eq0]; exact src) stay0 noAnch0
  obtain ⟨p0, pm0, on0⟩ := anchored_at rfl anch0
  simp only [retRow, List.mem_singleton] at pm0
  subst pm0
  have ip0 : e0.before.RIP = 0x400043 := pc_of_at rfl rfl on0.1 on0.2.1
  have st0 := Pid1Entries.Phase.anchor_step inv eq0 dec0
  have a0 := anchor_byte step inv0 src0 st0 (by rw [ip0]; decide)
  have w0' := (Census.F400014.row400043.step inv0.endpoint.refined.machine sel0 ip0 st0).1.writes
  change e0.after.regValue .rax = e0.before.regValue .r11 at w0'
  have rax0 : s.regValue .rax = e0.before.regValue .r11 := by
    have r := regs0 .rax (by simp [retRow])
    change s.regValue .rax = _ at r
    rw [r, w0']
  have on0' : ∃ p ∈ r11Row.live, onSpan h0 (ThreadContext.capture e0.before) p :=
    ⟨⟨0x40002d, 0x400043, [0x400d48]⟩, by simp [r11Row],
      by show 0x40002d ≤ e0.before.RIP.toNat; rw [ip0]; decide,
      by show e0.before.RIP.toNat ≤ 0x400043; rw [ip0]; decide, on0.2.2⟩
  -- `r11Row` at `0x400043`
  obtain ⟨h1, e1, w1, rest1, i1, eq1, inv1, dec1, sel1, anch1, regs1, _, stay1, noAnch1⟩ :=
    r11_holdsS inv0 src0 (ctxOf e0.before) (here_of sel0) on0'
  have src1 : SourceFacts h1 e1.before := src_prefix src0 eq1
  have b1 := byte_since (r := r11Row) (by decide) step (by rw [← eq1]; exact inv0)
    (by rw [← eq1]; exact src0) stay1 noAnch1
  obtain ⟨p1, pm1, on1⟩ := anchored_at rfl anch1
  simp only [r11Row, List.mem_singleton] at pm1
  subst pm1
  have ip1 : e1.before.RIP = 0x40002a := pc_of_at rfl rfl on1.1 on1.2.1
  have st1 := Pid1Entries.Phase.anchor_step inv0 eq1 dec1
  have a1 := anchor_byte step inv1 src1 st1 (by rw [ip1]; decide)
  have w1' := (Census.F400014.row40002a.step inv1.endpoint.refined.machine sel1 ip1 st1).1.writes
  change e1.after.regValue .r11 = e1.before.regValue .rax at w1'
  have r110 : e0.before.regValue .r11 = e1.before.regValue .rax := by
    have r := regs1 .r11 (by simp [r11Row])
    change e0.before.regValue .r11 = _ at r
    rw [r, w1']
  have on1' : ∃ p ∈ exitRow.live, onSpan h1 (ThreadContext.capture e1.before) p :=
    ⟨⟨0x400025, 0x40002a, [0x400d48]⟩, by simp [exitRow],
      by show 0x400025 ≤ e1.before.RIP.toNat; rw [ip1]; decide,
      by show e1.before.RIP.toNat ≤ 0x40002a; rw [ip1]; decide, on1.2.2⟩
  -- `exitRow` at `0x40002a`
  obtain ⟨h2, e2, w2, rest2, i2, eq2, inv2, dec2, sel2, anch2, regs2, _, stay2, noAnch2⟩ :=
    exit_holdsS inv1 src1 (ctxOf e1.before) (here_of sel1) on1'
  have src2 : SourceFacts h2 e2.before := src_prefix src1 eq2
  have b2 := byte_since (r := exitRow) (by decide) step (by rw [← eq2]; exact inv1)
    (by rw [← eq2]; exact src1) stay2 noAnch2
  obtain ⟨p2, pm2, on2⟩ := anchored_at rfl anch2
  have st2 := Pid1Entries.Phase.anchor_step inv1 eq2 dec2
  have rax1 : e1.before.regValue .rax = e2.after.regValue .rax := by
    have r := regs2 .rax (by simp [exitRow])
    exact r
  simp only [exitRow, List.mem_cons, List.mem_nil_iff, or_false] at pm2
  rcases pm2 with rfl | rfl
  case inr =>
    -- the failure exit: `rax = -1`
    have ip2 : e2.before.RIP = 0x4057dd := pc_of_at rfl rfl on2.1 on2.2.1
    have w2' := (Census.F4011a0P18.row4057dd.step inv2.endpoint.refined.machine sel2 ip2 st2).1.writes
    change e2.after.regValue .rax = _ at w2'
    have neg : s.regValue .rax = e2.after.regValue .rax := by rw [rax0, r110, rax1]
    rw [neg, w2'] at pos
    exact absurd pos (by decide)
  case inl =>
    have ip2 : e2.before.RIP = 0x4030d8 := pc_of_at rfl rfl on2.1 on2.2.1
    have a2 := anchor_byte step inv2 src2 st2 (by rw [ip2]; decide)
    have on2' : ∃ p ∈ docRow.live, onSpan h2 (ThreadContext.capture e2.before) p :=
      ⟨⟨0x4030a0, 0x4030d8, ch⟩, by simp [docRow],
        by show 0x4030a0 ≤ e2.before.RIP.toNat; rw [ip2]; decide,
        by show e2.before.RIP.toNat ≤ 0x4030d8; rw [ip2]; decide, on2.2.2⟩
    -- `docRow` at `0x4030d8`
    obtain ⟨h3, e3, w3, rest3, i3, eq3, inv3, dec3, sel3, anch3, _, _, stay3, noAnch3⟩ :=
      doc_holdsS inv2 src2 (ctxOf e2.before) (here_of sel2) on2'
    have src3 : SourceFacts h3 e3.before := src_prefix src2 eq3
    have b3 := byte_since (r := docRow) (by decide) step (by rw [← eq3]; exact inv2)
      (by rw [← eq3]; exact src2) stay3 noAnch3
    obtain ⟨p3, pm3, on3⟩ := anchored_at rfl anch3
    simp only [docRow, List.mem_singleton] at pm3
    subst pm3
    have ip3 : e3.before.RIP = 0x40681e := pc_of_at rfl rfl on3.1 on3.2.1
    have st3 := Pid1Entries.Phase.anchor_step inv2 eq3 dec3
    have a3 := anchor_byte step inv3 src3 st3 (by rw [ip3]; decide)
    -- memcpy, back to its CALL
    have chain3 : [0x40309a] <+: Sub.Kept.callSites h3 :=
      List.IsPrefix.trans ⟨ch, rfl⟩ on3.2.2
    obtain ⟨pre, cl, body, c, j, eqC, invC, selC, decC, pcC, bodyAt⟩ :=
      memcpyDocShape_src inv3 src3 sel3 ip3 st3 chain3
    have srcC : SourceFacts pre cl.before := src_prefix src3 eqC
    have bm := byte_path step pre cl body.reverse
      (by rw [List.reverse_reverse, ← eqC]; exact inv3)
      (by rw [List.reverse_reverse, ← eqC]; exact src3)
      (fun x mem _ _ _ => by
        obtain ⟨_, op, at_⟩ := bodyAt x (List.mem_reverse.mp mem)
        rw [at_]
        exact memcpy_not_writer op)
    have reachC : Reached installed (pre ++ cl :: body) e3.before := eqC ▸ inv3.reached
    have stC : Engine.step P cl.before cl.decision = .next cl.after cl.events :=
      (after_edge reachC).1
    have ac : Control.gateByte cl.after stateAddr = Control.gateByte cl.before stateAddr :=
      step invC srcC stC (fun _ _ _ => by rw [pcC]; decide)
    refine ⟨pre, cl, c, body ++ (e3 :: rest3 ++ (e2 :: rest2 ++ (e1 :: rest1 ++ e0 :: rest0))), j,
      ?_, invC, srcC, selC, decC, pcC, ?_⟩
    · rw [eq0, eq1, eq2, eq3, eqC]
      simp
    · show Control.gateByte s stateAddr = Control.gateByte cl.before stateAddr
      exact b0.trans (a0.trans (b1.trans (a1.trans (b2.trans (a2.trans (b3.trans (a3.trans
        (bm.trans ac))))))))

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Src

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Machine

/-- `Src.docExitByte_src` in `Doc`. -/
theorem docExitByte_src : ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
    Control.selected s → s.RIP.toNat = 0x400d4d → (s.regValue .rax).msb = false →
    ∃ h1 e1 w1 rest i1, h = h1 ++ e1 :: rest ∧ Invariant installed h1 e1.before w1 ∧
      SourceFacts h1 e1.before ∧ Control.selected e1.before ∧ e1.decision = .run i1 ∧
      e1.before.RIP.toNat = 0x40309a ∧
      Control.gateByte s 0x5510e0 = Control.gateByte e1.before 0x5510e0 :=
  Src.docExitByte_src

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc

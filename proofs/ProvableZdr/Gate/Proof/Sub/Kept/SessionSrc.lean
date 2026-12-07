import ProvableZdr.Gate.Proof.Sub.Kept.SessionRows
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSlots
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Census.Rows.F4062b0
import ProvableZdr.Gate.Census.Rows.F406310
import ProvableZdr.Gate.Census.Rows.F4063b0
import ProvableZdr.Gate.Census.Rows.F406520

/-! # `rbx = 0x44e040` across `gate_phase`, from the source facts

`Session.Src.rbx_at` is `Session.rbx_at` (`SessionRbx.lean`) with the rows held by
`Row.holds_src` / `Row.holds_regs_src` (`OfSrc.lean`) from the source facts, and with the source
facts of each earlier anchor state taken from the archive (`src_prefix`), not from
`Invariant.sourceFacts`. The `rdi` and `memcmp` rows come from `PhaseSrc.lean`. This file imports
neither `OfInv.lean` nor `Machine/Invariant.lean`, so `rbx_at` can feed facts the history
induction consumes (the NSM ioctl's `rbx`, `IoctlSrc.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.Session.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus
open PhaseSrc (ctxOf here_of effectAt anchor_step pc_of_at after_inv rsp_in
  selected_after calls_quiet noSys noCrypto rdi_at rdiRow)

/-! ### The rows hold -/

theorem rbx_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    rbxRow.Holds h s :=
  Row.holds_regs_src rbxRow rbx_closed (fun _ mem => by simp [rbxRow] at mem) rfl
    (fun _ mem => by simp [rbxRow] at mem) inv src

/-- A row whose spans hold no syscall row and no crypto call. -/
theorem quiet_calls {r : Row} {L : List Span} (eq : r.live = L)
    (quiet : L.all (fun p => noSys p && noCrypto p) = true) : ∀ p ∈ r.live, CallMisses r p := by
  intro p mem
  rw [eq] at mem
  have q := List.all_eq_true.mp quiet p mem
  rw [Bool.and_eq_true] at q
  exact calls_quiet q.1 q.2

/-- The by-hand stores of a row, by `chainTableOK`. -/
theorem hand_of {r : Row} (ok : r.byHand.all
    (fun pc => ReleasePC.reached pc && chainTableOK r pc) = true) :
    ∀ pc ∈ r.byHand, OwnStepKeeps r pc := by
  intro pc mem
  have k := List.all_eq_true.mp ok pc mem
  rw [Bool.and_eq_true] at k
  exact @ownStep_of_chainTable r pc k.1 k.2

theorem slot4479a8_quiet : slot4479a8Live.all (fun p => noSys p && noCrypto p) = true := by
  decide +kernel
theorem slot4479b0_quiet : slot4479b0Live.all (fun p => noSys p && noCrypto p) = true := by
  decide +kernel
theorem slot4479b8_quiet : slot4479b8Live.all (fun p => noSys p && noCrypto p) = true := by
  decide +kernel
theorem slot4479c0_quiet : slot4479c0Live.all (fun p => noSys p && noCrypto p) = true := by
  decide +kernel

/-! ### Push and pop sites -/

/-- A `push %rbx` whose `%rsp` is the fixed word `a + 8`. -/
structure PushSite (pp a : Nat) : Prop where
  rsp : Sub.Pid1Stack.rspIn pp = (a + 8, a + 8)
  push : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = pp →
    memLoad u.external (s.regValue .rsp - 8) 64 = s.regValue .rbx ∧ Control.selected u

/-- A `pop %rbx` whose `%rsp` is the fixed word `a`. -/
structure PopSite (q a : Nat) : Prop where
  rsp : Sub.Pid1Stack.rspIn q = (a, a)
  pop : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = q →
    u.regValue .rbx = memLoad s.external (s.regValue .rsp) 64

theorem push406063 : PushSite 0x406063 0x4479b0 where
  rsp := by decide +kernel
  push := by
    intro h s w i u es inv sel step pc
    have at_ : s.RIP = 0x406063 := BitVec.eq_of_toNat_eq pc
    exact ⟨(effectAt F406060.row406063 inv sel step at_).writes.2,
      selected_after F406060.row406063 inv sel step at_⟩

theorem push4062b0 : PushSite 0x4062b0 0x4479c0 where
  rsp := by decide +kernel
  push := by
    intro h s w i u es inv sel step pc
    have at_ : s.RIP = 0x4062b0 := BitVec.eq_of_toNat_eq pc
    exact ⟨(effectAt F4062b0.row4062b0 inv sel step at_).writes.2,
      selected_after F4062b0.row4062b0 inv sel step at_⟩

theorem push406312 : PushSite 0x406312 0x4479b8 where
  rsp := by decide +kernel
  push := by
    intro h s w i u es inv sel step pc
    have at_ : s.RIP = 0x406312 := BitVec.eq_of_toNat_eq pc
    exact ⟨(effectAt F406310.row406312 inv sel step at_).writes.2,
      selected_after F406310.row406312 inv sel step at_⟩

theorem push4063b6 : PushSite 0x4063b6 0x4479a8 where
  rsp := by decide +kernel
  push := by
    intro h s w i u es inv sel step pc
    have at_ : s.RIP = 0x4063b6 := BitVec.eq_of_toNat_eq pc
    exact ⟨(effectAt F4063b0.row4063b6 inv sel step at_).writes.2,
      selected_after F4063b0.row4063b6 inv sel step at_⟩

theorem push406526 : PushSite 0x406526 0x4479a8 where
  rsp := by decide +kernel
  push := by
    intro h s w i u es inv sel step pc
    have at_ : s.RIP = 0x406526 := BitVec.eq_of_toNat_eq pc
    exact ⟨(effectAt F406520.row406526 inv sel step at_).writes.2,
      selected_after F406520.row406526 inv sel step at_⟩

theorem push40672a : PushSite 0x40672a 0x4479a0 where
  rsp := by decide +kernel
  push := by
    intro h s w i u es inv sel step pc
    have at_ : s.RIP = 0x40672a := BitVec.eq_of_toNat_eq pc
    exact ⟨(effectAt F406720.row40672a inv sel step at_).writes.2,
      selected_after F406720.row40672a inv sel step at_⟩

theorem pop4060b9 : PopSite 0x4060b9 0x4479b0 where
  rsp := by decide +kernel
  pop := by
    intro h s w i u es inv sel step pc
    exact (effectAt F406060.row4060b9 inv sel step (BitVec.eq_of_toNat_eq pc)).writes.1

theorem pop4062f5 : PopSite 0x4062f5 0x4479c0 where
  rsp := by decide +kernel
  pop := by
    intro h s w i u es inv sel step pc
    exact (effectAt F4062b0.row4062f5 inv sel step (BitVec.eq_of_toNat_eq pc)).writes.1

theorem pop406303 : PopSite 0x406303 0x4479c0 where
  rsp := by decide +kernel
  pop := by
    intro h s w i u es inv sel step pc
    exact (effectAt F4062b0.row406303 inv sel step (BitVec.eq_of_toNat_eq pc)).writes.1

theorem pop40635c : PopSite 0x40635c 0x4479b8 where
  rsp := by decide +kernel
  pop := by
    intro h s w i u es inv sel step pc
    exact (effectAt F406310.row40635c inv sel step (BitVec.eq_of_toNat_eq pc)).writes.1

theorem pop406398 : PopSite 0x406398 0x4479b8 where
  rsp := by decide +kernel
  pop := by
    intro h s w i u es inv sel step pc
    exact (effectAt F406310.row406398 inv sel step (BitVec.eq_of_toNat_eq pc)).writes.1

theorem pop406400 : PopSite 0x406400 0x4479a8 where
  rsp := by decide +kernel
  pop := by
    intro h s w i u es inv sel step pc
    exact (effectAt F4063b0.row406400 inv sel step (BitVec.eq_of_toNat_eq pc)).writes.1

theorem pop406570 : PopSite 0x406570 0x4479a8 where
  rsp := by decide +kernel
  pop := by
    intro h s w i u es inv sel step pc
    exact (effectAt F406520.row406570 inv sel step (BitVec.eq_of_toNat_eq pc)).writes.1

theorem pop4067e7 : PopSite 0x4067e7 0x4479a0 where
  rsp := by decide +kernel
  pop := by
    intro h s w i u es inv sel step pc
    exact (effectAt F406720.row4067e7 inv sel step (BitVec.eq_of_toNat_eq pc)).writes.1

/-! ### Saved words -/

/-- A slot row of a saved `rbx` word `[a, a + 8)`: each anchor is a `push %rbx` at a live
position of `rbxRow`. -/
structure SlotWord (S : Row) (a : Nat) : Prop where
  bytes : S.bytes = [(a, a + 8)]
  returns : S.returns = []
  bss : 0x408000 ≤ a ∧ a + 8 ≤ 0x554728
  holds : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → S.Holds h s
  anchors : ∀ p ∈ S.anchors, ∃ pp, p.lo = pp ∧ p.hi = pp ∧ PushSite pp a ∧
    ∃ r ∈ rbxRow.live, r.lo ≤ pp ∧ pp ≤ r.hi ∧ r.chain = p.chain

theorem rip_of_at {s : KernelState} {q : Nat} {k : List Nat}
    (lo : (Span.at q k).lo ≤ (ctxOf s).RIP.toNat)
    (hi : (ctxOf s).RIP.toNat ≤ (Span.at q k).hi) :
    s.RIP.toNat = q := by
  have l : q ≤ s.RIP.toNat := lo
  have r : s.RIP.toNat ≤ q := hi
  omega

/-- At a live position of a slot row, the saved word is `rbx` at an earlier live position of
`rbxRow`. -/
theorem slot_word {S : Row} {a : Nat} (word : SlotWord S a) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (on : ∃ p ∈ S.live, onSpan h (ctxOf s) p) :
    ∃ (h1 : List Edge) (e1 : Edge) (w1 : Cursor), h1.length < h.length ∧
      Invariant installed h1 e1.before w1 ∧ SourceFacts h1 e1.before ∧
      Control.selected e1.before ∧ (∃ r ∈ rbxRow.live, onSpan h1 (ctxOf e1.before) r) ∧
      memLoad s.external (BitVec.ofNat 64 a) 64 = e1.before.regValue .rbx := by
  obtain ⟨h1, e1, w1, rest1, i1, eq1, inv1, dec1, sel1, anch1, _, bytes1, _⟩ :=
    word.holds inv src _ (here_of sel) on
  have src1 := src_prefix src eq1
  have step1 := anchor_step inv eq1 dec1
  rcases anch1 with ⟨_, p1, pmem1, lo1, hi1, chain1⟩ | ⟨p1, pmem1, _⟩
  · obtain ⟨pp, plo, phi, site, r, rmem, rlo, rhi, rch⟩ := word.anchors p1 pmem1
    have l1 : p1.lo ≤ e1.before.RIP.toNat := lo1
    have h1' : e1.before.RIP.toNat ≤ p1.hi := hi1
    have ripN : e1.before.RIP.toNat = pp := by omega
    have r1 := rsp_in (parts_of_src src1).frames.2.1 sel1
    rw [ripN, site.rsp] at r1
    have bss := word.bss
    have rsp1 : e1.before.regValue .rsp - 8 = BitVec.ofNat 64 a := by
      apply BitVec.eq_of_toNat_eq
      simp only at r1
      have e8 : (e1.before.regValue .rsp).toNat = a + 8 := by omega
      have k8 : (8 : BitVec 64).toNat = 8 := rfl
      rw [BitVec.toNat_sub_of_le
        (by show (8 : BitVec 64).toNat ≤ (e1.before.regValue .rsp).toNat; rw [k8, e8]; omega),
        e8, k8, BitVec.toNat_ofNat]
      omega
    obtain ⟨push, sel1'⟩ := site.push inv1 sel1 step1 ripN
    rw [rsp1] at push
    obtain ⟨w1', inv1'⟩ := after_inv inv eq1
    have aN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
    have keep : memLoad s.external (BitVec.ofNat 64 a) 64 =
        memLoad e1.after.external (BitVec.ofNat 64 a) 64 :=
      Receive.memLoad_of_gateByte_eq inv1'.endpoint.refined.machine sel1'
        inv.endpoint.refined.machine sel (by omega) (by omega) (by decide)
        (fun j lt => bytes1 _ ⟨(a, a + 8), by rw [word.bytes]; simp,
          by show a ≤ (BitVec.ofNat 64 a).toNat + j; omega,
          by show (BitVec.ofNat 64 a).toNat + j < a + 8; simp at lt; omega⟩)
    refine ⟨h1, e1, w1, ?_, inv1, src1, sel1, ⟨r, rmem, ?_, ?_, ?_⟩, by rw [keep, push]⟩
    · subst eq1
      simp
    · show r.lo ≤ e1.before.RIP.toNat
      omega
    · show e1.before.RIP.toNat ≤ r.hi
      omega
    · rw [rch]
      exact chain1
  · rw [word.returns] at pmem1
    simp at pmem1

/-- A pop anchor of `rbxRow`: `rbx` after the pop is the word the callee pushed. -/
theorem pop_case {S : Row} {a q : Nat} (pop : PopSite q a) (word : SlotWord S a)
    {h0 : List Edge} {e0 : Edge} {w0 i}
    (ihn : ∀ {h1 s1 w1}, h1.length < h0.length → Invariant installed h1 s1 w1 →
      SourceFacts h1 s1 → ∀ ctx,
      Here s1 ctx → (∃ p ∈ rbxRow.live, onSpan h1 ctx p) → ctx.get .rbx = 0x44e040)
    (inv0 : Invariant installed h0 e0.before w0) (src0 : SourceFacts h0 e0.before)
    (sel0 : Control.selected e0.before)
    (step : Engine.step P e0.before (.run i) = .next e0.after e0.events)
    (rip : e0.before.RIP.toNat = q) (onS : ∃ p ∈ S.live, onSpan h0 (ctxOf e0.before) p) :
    e0.after.regValue .rbx = 0x44e040 := by
  have r := rsp_in (parts_of_src src0).frames.2.1 sel0
  rw [rip, pop.rsp] at r
  have bss := word.bss
  have rsp : e0.before.regValue .rsp = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    simp only at r
    rw [BitVec.toNat_ofNat]
    omega
  rw [pop.pop inv0 sel0 step rip, rsp]
  obtain ⟨h1, e1, w1, lt, inv1, src1, sel1, on1, val⟩ := slot_word word inv0 src0 sel0 onS
  rw [val]
  exact ihn lt inv1 src1 (ctxOf e1.before) (here_of sel1) on1

theorem word4479a8 : SlotWord slot4479a8Row 0x4479a8 where
  bytes := rfl
  returns := rfl
  bss := by decide
  holds := fun inv src => Row.holds_src slot4479a8Row slot4479a8_closed
    (fun _ mem => by simp [slot4479a8Row] at mem)
    (quiet_calls rfl slot4479a8_quiet) (fun _ mem => by simp [slot4479a8Row] at mem) inv src
  anchors := by
    intro p mem
    simp only [slot4479a8Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, rfl, push4063b6, ⟨0x4063b0, 0x4063b6, [0x402df9]⟩, by decide +kernel,
        by decide, by decide, rfl⟩
    · exact ⟨_, rfl, rfl, push4063b6, ⟨0x4063b0, 0x4063b6, [0x402e47]⟩, by decide +kernel,
        by decide, by decide, rfl⟩
    · exact ⟨_, rfl, rfl, push4063b6, ⟨0x4063b0, 0x4063b6, [0x402e89]⟩, by decide +kernel,
        by decide, by decide, rfl⟩
    · exact ⟨_, rfl, rfl, push406526, ⟨0x406520, 0x406526, [0x402e68]⟩, by decide +kernel,
        by decide, by decide, rfl⟩
    · exact ⟨_, rfl, rfl, push406526, ⟨0x406520, 0x406526, [0x402eab]⟩, by decide +kernel,
        by decide, by decide, rfl⟩

theorem word4479b0 : SlotWord slot4479b0Row 0x4479b0 where
  bytes := rfl
  returns := rfl
  bss := by decide
  holds := fun inv src => Row.holds_src slot4479b0Row slot4479b0_closed (hand_of slot4479b0_hand)
    (quiet_calls rfl slot4479b0_quiet) (fun _ mem => by simp [slot4479b0Row] at mem) inv src
  anchors := by
    intro p mem
    simp only [slot4479b0Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, rfl, rfl, push406063, ⟨0x406060, 0x406063, [0x402f84]⟩, by decide +kernel,
        by decide, by decide, rfl⟩
    · exact ⟨_, rfl, rfl, push406063, ⟨0x406060, 0x406063, [0x403005]⟩, by decide +kernel,
        by decide, by decide, rfl⟩

theorem word4479b8 : SlotWord slot4479b8Row 0x4479b8 where
  bytes := rfl
  returns := rfl
  bss := by decide
  holds := fun inv src => Row.holds_src slot4479b8Row slot4479b8_closed (hand_of slot4479b8_hand)
    (quiet_calls rfl slot4479b8_quiet) (fun _ mem => by simp [slot4479b8Row] at mem) inv src
  anchors := by
    intro p mem
    simp only [slot4479b8Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    exact ⟨_, rfl, rfl, push406312, ⟨0x406310, 0x406312, [0x40304d]⟩, by decide +kernel,
      by decide,
      by decide, rfl⟩

theorem word4479c0 : SlotWord slot4479c0Row 0x4479c0 where
  bytes := rfl
  returns := rfl
  bss := by decide
  holds := fun inv src => Row.holds_src slot4479c0Row slot4479c0_closed
    (fun _ mem => by simp [slot4479c0Row] at mem)
    (quiet_calls rfl slot4479c0_quiet) (fun _ mem => by simp [slot4479c0Row] at mem) inv src
  anchors := by
    intro p mem
    simp only [slot4479c0Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, rfl, rfl, push4062b0, ⟨0x4062b0, 0x4062b0, [0x402f52]⟩, by decide +kernel,
        by decide, by decide, rfl⟩
    · exact ⟨_, rfl, rfl, push4062b0, ⟨0x4062b0, 0x4062b0, [0x402fd3]⟩, by decide +kernel,
        by decide, by decide, rfl⟩

/-- memcmp's word, `slotRow`. -/
theorem word4479a0 : SlotWord PhaseSrc.slotRow 0x4479a0 where
  bytes := rfl
  returns := rfl
  bss := by decide
  holds := PhaseSrc.slot_holds
  anchors := by
    intro p mem
    simp only [PhaseSrc.slotRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    exact ⟨_, rfl, rfl, push40672a, ⟨0x406720, 0x40672a, [0x4031bd]⟩, by decide +kernel,
      by decide,
      by decide, rfl⟩

/-! ### `rbx` at the live positions -/

theorem rbx_at : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    ∀ ctx, Here s ctx →
    (∃ p ∈ rbxRow.live, onSpan h ctx p) → ctx.get .rbx = 0x44e040 := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv src ctx here on
    obtain ⟨h0, e0, w0, rest, i, eq, _⟩ := rbx_holds inv src ctx here on
    subst eq
    simp at len
  | succ n ih =>
    intro h s w len inv src ctx here on
    obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := rbx_holds inv src ctx here on
    have src0 := src_prefix src eq
    rw [regs .rbx (by simp [rbxRow])]
    have step := anchor_step inv eq dec
    have len0 : h0.length ≤ n := by
      subst eq
      simp at len
      omega
    have ihn : ∀ {h1 s1 w1}, h1.length < h0.length → Invariant installed h1 s1 w1 →
        SourceFacts h1 s1 → ∀ ctx,
        Here s1 ctx → (∃ p ∈ rbxRow.live, onSpan h1 ctx p) → ctx.get .rbx = 0x44e040 :=
      fun lt inv1 src1 => ih (by omega) inv1 src1
    rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
    · simp only [rbxRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
      rcases pmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      · -- `mov %rdi,%rbx`
        have rip : e0.before.RIP = 0x4011b1 := pc_of_at rfl rfl lo hi
        have ripN : e0.before.RIP.toNat = 0x4011b1 := by rw [rip]; rfl
        rw [PhaseSrc.rbx_of_mov inv0 sel0 step rip]
        exact rdi_at inv0 src0 (here_of sel0) ⟨⟨0x4011a0, 0x4011b1, []⟩, by simp [rdiRow],
          by show 0x4011a0 ≤ e0.before.RIP.toNat; omega,
          by show e0.before.RIP.toNat ≤ 0x4011b1; omega, List.nil_prefix⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop4060b9 word4479b0 ihn inv0 src0 sel0 step rip ⟨⟨0x406064, 0x4060b9,
          [0x402f84]⟩, by decide +kernel,
          by show 0x406064 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x4060b9; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop4060b9 word4479b0 ihn inv0 src0 sel0 step rip ⟨⟨0x406064, 0x4060b9,
          [0x403005]⟩, by decide +kernel,
          by show 0x406064 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x4060b9; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop4062f5 word4479c0 ihn inv0 src0 sel0 step rip ⟨⟨0x4062b1, 0x4062f5,
          [0x402f52]⟩, by decide +kernel,
          by show 0x4062b1 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x4062f5; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop4062f5 word4479c0 ihn inv0 src0 sel0 step rip ⟨⟨0x4062b1, 0x4062f5,
          [0x402fd3]⟩, by decide +kernel,
          by show 0x4062b1 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x4062f5; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop406303 word4479c0 ihn inv0 src0 sel0 step rip ⟨⟨0x4062f7, 0x406303,
          [0x402f52]⟩, by decide +kernel,
          by show 0x4062f7 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x406303; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop406303 word4479c0 ihn inv0 src0 sel0 step rip ⟨⟨0x4062f7, 0x406303,
          [0x402fd3]⟩, by decide +kernel,
          by show 0x4062f7 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x406303; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop40635c word4479b8 ihn inv0 src0 sel0 step rip ⟨⟨0x406313, 0x40635c,
          [0x40304d]⟩, by decide +kernel,
          by show 0x406313 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x40635c; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop406398 word4479b8 ihn inv0 src0 sel0 step rip ⟨⟨0x406360, 0x406398,
          [0x40304d]⟩, by decide +kernel,
          by show 0x406360 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x406398; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop406400 word4479a8 ihn inv0 src0 sel0 step rip ⟨⟨0x4063b7, 0x406400,
          [0x402df9]⟩, by decide +kernel,
          by show 0x4063b7 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x406400; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop406400 word4479a8 ihn inv0 src0 sel0 step rip ⟨⟨0x4063b7, 0x406400,
          [0x402e47]⟩, by decide +kernel,
          by show 0x4063b7 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x406400; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop406400 word4479a8 ihn inv0 src0 sel0 step rip ⟨⟨0x4063b7, 0x406400,
          [0x402e89]⟩, by decide +kernel,
          by show 0x4063b7 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x406400; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop406570 word4479a8 ihn inv0 src0 sel0 step rip ⟨⟨0x406527, 0x406570,
          [0x402e68]⟩, by decide +kernel,
          by show 0x406527 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x406570; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop406570 word4479a8 ihn inv0 src0 sel0 step rip ⟨⟨0x406527, 0x406570,
          [0x402eab]⟩, by decide +kernel,
          by show 0x406527 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x406570; omega, chain⟩
      · have rip := rip_of_at lo hi
        exact pop_case pop4067e7 word4479a0 ihn inv0 src0 sel0 step rip ⟨⟨0x40672b, 0x4067e7,
          [0x4031bd]⟩, by decide +kernel,
          by show 0x40672b ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x4067e7; omega, chain⟩
    · simp [rbxRow] at pmem

/-- `rbx = 0x44e040` at three of `gate_phase`'s PCs on `rbxRow`'s spans at chain `[]`
(`0x40122f`, `0x4012e0`, `0x40136d`), from the source facts (`RbxAnchors`). -/
theorem rbxAnchors {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40122f ∨ s.RIP = 0x40136d ∨ s.RIP = 0x4012e0) :
    s.regValue .rbx = 0x44e040 := by
  have span : ∃ p ∈ rbxRow.live, onSpan h (ctxOf s) p := by
    rcases pc with pc | pc | pc
    · exact ⟨⟨0x4011b4, 0x40122f, []⟩, by decide, by show _ ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
    · exact ⟨⟨0x40133a, 0x4013a2, []⟩, by decide, by show _ ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
    · exact ⟨⟨0x4012ad, 0x4012e7, []⟩, by decide, by show _ ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  exact rbx_at _ (Nat.le_refl _) inv src (ctxOf s) (here_of sel) span

/-- `RbxAt` from the source facts: `rbx = 0x44e040` at the five `k(%rbx)` descriptor loads of
`gate_phase`'s pipe teardown (`0x403297`, `0x4033ef`, `0x4037c3`, `0x4037e7`, `0x40380b`), on
`rbxRow`'s spans of its own frame (the CloseArgs, inside the induction). -/
theorem rbxAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ [0x403297, 0x4033ef, 0x4037c3, 0x4037e7, 0x40380b]) :
    s.regValue .rbx = 0x44e040 := by
  have mk : ∀ lo hi, (⟨lo, hi, []⟩ : Span) ∈ rbxRow.live → lo ≤ s.RIP.toNat →
      s.RIP.toNat ≤ hi → ∃ p ∈ rbxRow.live, onSpan h (ctxOf s) p :=
    fun lo hi m l r => ⟨⟨lo, hi, []⟩, m, l, r, List.nil_prefix⟩
  have span : ∃ p ∈ rbxRow.live, onSpan h (ctxOf s) p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
    rcases pc with pc | pc | pc | pc | pc
    · exact mk 0x403111 0x4032bb (by decide) (by omega) (by omega)
    · exact mk 0x4032c7 0x4033f6 (by decide) (by omega) (by omega)
    all_goals exact mk 0x4036a8 0x40380b (by decide) (by omega) (by omega)
  exact rbx_at _ (Nat.le_refl _) inv src (ctxOf s) (here_of sel) span

end ProvableZdr.Gate.Proof.Sub.Kept.Session.Src

import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WipeCallRow
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Census.Rows.F406720
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2

/-! # `gate_phase`'s record pointer `rbx` (rows of the kept-since engine)

`gate_phase` keeps the record pointer `0x44e040` in `rbx` from `0x4011b1` (`mov %rdi,%rbx`), and
every `record_phase` call passes `rdi = 0x44e040`. Three rows of the engine
(`Sub.Kept.Row.holds`) carry it to the stores that use it:

* `rdiRow`: `rdi` from main's six `mov $0x44e040,%rdi` through `record_phase` to `0x4011b1`;
* `rbxRow`: `rbx` from `0x4011b1` along the exit arm (`0x40133a .. 0x4013a2`, across the AES-GCM
  open call) and the chunk-write arm (`0x403111 .. 0x403216`, across `memset`, `memcmp` and the
  `write` wrapper). `memcmp` saves `rbx` and overwrites it, so its `pop %rbx` (`0x4067e7`) is a
  second anchor;
* `slotRow`: the saved word `0x4479a0 .. 0x4479a7` from `memcmp`'s `push %rbx` (`0x40672a`) to
  its `pop`. `record_phase` runs `gate_phase` on the fixed stack `gate_top`, so the slot is a
  fixed address.

`rbx_at` follows by induction on the history length: at a `pop` anchor the saved word was pushed
at a strictly earlier live position of `rbxRow`. The chunk-index store `0x403216` then writes
`0x5510d8 .. 0x5510db` (`store403216`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Phase
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept

/-! ### The rows -/

def rbxRow : Row where
  anchors := [Span.at 0x4011b1, Span.at 0x4067e7 [0x4031bd]]
  live := [⟨0x4011b4, 0x4011c0, []⟩, ⟨0x40133a, 0x4013a2, []⟩, ⟨0x403111, 0x403216, []⟩,
    ⟨0x4066d0, 0x406714, [0x40313f]⟩, ⟨0x406720, 0x40672a, [0x4031bd]⟩,
    ⟨0x4067e8, 0x4067ef, [0x4031bd]⟩, ⟨0x400160, 0x400170, [0x4031e9]⟩]
  regs := [.rbx]

def slotRow : Row where
  anchors := [Span.at 0x40672a [0x4031bd]]
  live := [⟨0x40672b, 0x4067e7, [0x4031bd]⟩, ⟨0x406820, 0x40698e, [0x406789, 0x4031bd]⟩]
  bytes := [(0x4479a0, 0x4479a8)]

def rdiRow : Row where
  anchors := [Span.at 0x400d32, Span.at 0x400da8, Span.at 0x400e30, Span.at 0x400e89,
    Span.at 0x400eb5, Span.at 0x400fb8]
  live := [⟨0x400d39, 0x400d48, []⟩, ⟨0x400daf, 0x400dbe, []⟩, ⟨0x400e37, 0x400e45, []⟩,
    ⟨0x400e90, 0x400e9d, []⟩, ⟨0x400ebc, 0x400eca, []⟩, ⟨0x400fbf, 0x400fce, []⟩,
    ⟨0x400014, 0x400020, []⟩, ⟨0x4011a0, 0x4011b1, []⟩]
  regs := [.rdi]

/-! ### Closure, one kernel check per span -/

set_option maxRecDepth 65536

theorem rbx_l0 : liveOK rbxRow ⟨0x4011b4, 0x4011c0, []⟩ = true := by decide +kernel
theorem rbx_l1 : liveOK rbxRow ⟨0x40133a, 0x4013a2, []⟩ = true := by decide +kernel
theorem rbx_l2 : liveOK rbxRow ⟨0x403111, 0x403216, []⟩ = true := by decide +kernel
theorem rbx_l3 : liveOK rbxRow ⟨0x4066d0, 0x406714, [0x40313f]⟩ = true := by decide +kernel
theorem rbx_l4 : liveOK rbxRow ⟨0x406720, 0x40672a, [0x4031bd]⟩ = true := by decide +kernel
theorem rbx_l5 : liveOK rbxRow ⟨0x4067e8, 0x4067ef, [0x4031bd]⟩ = true := by decide +kernel
theorem rbx_l6 : liveOK rbxRow ⟨0x400160, 0x400170, [0x4031e9]⟩ = true := by decide +kernel
theorem rbx_a0 : anchorOK (Span.at 0x4011b1) = true := by decide +kernel
theorem rbx_a1 : anchorOK (Span.at 0x4067e7 [0x4031bd]) = true := by decide +kernel

theorem slot_l0 : liveOK slotRow ⟨0x40672b, 0x4067e7, [0x4031bd]⟩ = true := by decide +kernel
theorem slot_l1 : liveOK slotRow ⟨0x406820, 0x40698e, [0x406789, 0x4031bd]⟩ = true := by
  decide +kernel
theorem slot_a0 : anchorOK (Span.at 0x40672a [0x4031bd]) = true := by decide +kernel

theorem rdi_l0 : liveOK rdiRow ⟨0x400d39, 0x400d48, []⟩ = true := by decide +kernel
theorem rdi_l1 : liveOK rdiRow ⟨0x400daf, 0x400dbe, []⟩ = true := by decide +kernel
theorem rdi_l2 : liveOK rdiRow ⟨0x400e37, 0x400e45, []⟩ = true := by decide +kernel
theorem rdi_l3 : liveOK rdiRow ⟨0x400e90, 0x400e9d, []⟩ = true := by decide +kernel
theorem rdi_l4 : liveOK rdiRow ⟨0x400ebc, 0x400eca, []⟩ = true := by decide +kernel
theorem rdi_l5 : liveOK rdiRow ⟨0x400fbf, 0x400fce, []⟩ = true := by decide +kernel
theorem rdi_l6 : liveOK rdiRow ⟨0x400014, 0x400020, []⟩ = true := by decide +kernel
theorem rdi_l7 : liveOK rdiRow ⟨0x4011a0, 0x4011b1, []⟩ = true := by decide +kernel
theorem rdi_a : rdiRow.anchors.all anchorOK = true := by decide +kernel

theorem rbx_closed : rbxRow.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => by simp [rbxRow] at mem, fun p mem => ?_⟩, fun p mem => ?_⟩
  · simp only [rbxRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rbx_l0
    · exact rbx_l1
    · exact rbx_l2
    · exact rbx_l3
    · exact rbx_l4
    · exact rbx_l5
    · exact rbx_l6
  · simp only [rbxRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact rbx_a0
    · exact rbx_a1

theorem slot_closed : slotRow.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => ?_, fun p mem => ?_⟩, fun p mem => ?_⟩
  · simp only [slotRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    decide
  · simp only [slotRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact slot_l0
    · exact slot_l1
  · simp only [slotRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    exact slot_a0

theorem rdi_closed : rdiRow.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => by simp [rdiRow] at mem, fun p mem => ?_⟩,
    List.all_eq_true.mp rdi_a⟩
  simp only [rdiRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rdi_l0
  · exact rdi_l1
  · exact rdi_l2
  · exact rdi_l3
  · exact rdi_l4
  · exact rdi_l5
  · exact rdi_l6
  · exact rdi_l7

theorem slot_calls : ∀ p ∈ slotRow.live, CallMisses slotRow p := by
  intro p mem
  simp only [slotRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl
  all_goals exact calls_quiet (by decide +kernel) (by decide +kernel)

/-! ### The rows hold -/

theorem t_holds {h s w} (inv : Invariant installed h s w) : rowT.Holds h s :=
  Row.holds_regs rowT t_closed (fun _ mem => by simp [rowT] at mem) rfl
    (fun _ mem => by simp [rowT] at mem) inv

theorem rbx_holds {h s w} (inv : Invariant installed h s w) : rbxRow.Holds h s :=
  Row.holds_regs rbxRow rbx_closed (fun _ mem => by simp [rbxRow] at mem) rfl
    (fun _ mem => by simp [rbxRow] at mem) inv

theorem slot_holds {h s w} (inv : Invariant installed h s w) : slotRow.Holds h s :=
  Row.holds slotRow slot_closed (fun _ mem => by simp [slotRow] at mem) slot_calls
    (fun _ mem => by simp [slotRow] at mem) inv

theorem rdi_holds {h s w} (inv : Invariant installed h s w) : rdiRow.Holds h s :=
  Row.holds_regs rdiRow rdi_closed (fun _ mem => by simp [rdiRow] at mem) rfl
    (fun _ mem => by simp [rdiRow] at mem) inv

/-! ### Values at the anchors -/

abbrev ctxOf (s : KernelState) : ThreadContext := ThreadContext.capture s

theorem here_of {s : KernelState} (sel : Control.selected s) : Here s (ctxOf s) :=
  Or.inl (Control.activeContext sel.1 sel.2)

/-- A `mov $0x44e040,%rdi` row. -/
theorem rdi_of_mov (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc)
    (wr : ∀ st, (row.effect st).writes = [⟨(Operand.reg 7 : Operand 64), 0x44e040⟩] := by
      intro _; rfl) :
    u.regValue .rdi = 0x44e040 := by
  have w := (effectAt row inv active step pc).writes
  rw [wr] at w
  exact w

theorem pc_of_at {s : KernelState} {p : Span} {a : Nat} (l : p.lo = a) (r : p.hi = a)
    (lo : p.lo ≤ (ctxOf s).RIP.toNat) (hi : (ctxOf s).RIP.toNat ≤ p.hi)
    (small : a < 2 ^ 64 := by decide) : s.RIP = BitVec.ofNat 64 a := by
  have e : s.RIP.toNat = a := by
    have : (ctxOf s).RIP.toNat = a := by omega
    exact this
  apply BitVec.eq_of_toNat_eq
  rw [e]
  exact (Nat.mod_eq_of_lt small).symm

/-- `rdi = 0x44e040` at a live position of `rdiRow`. -/
theorem rdi_at {h s w} (inv : Invariant installed h s w) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ rdiRow.live, onSpan h ctx p) : ctx.get .rdi = 0x44e040 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := rdi_holds inv ctx here on
  rw [regs .rdi (by simp [rdiRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [rdiRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    rcases pmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rdi_of_mov F400980P1.row400d32 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400da8 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400e30 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400e89 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400eb5 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P2.row400fb8 inv0 sel0 step (pc_of_at rfl rfl lo hi)
  · simp [rdiRow] at pmem

/-! ### `rbx` at the live positions of `rbxRow` -/

/-- `mov %rdi,%rbx` at `0x4011b1`. -/
theorem rbx_of_mov {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x4011b1) :
    u.regValue .rbx = s.regValue .rdi := by
  have w := (effectAt F4011a0P00.row4011b1 inv active step pc).writes
  exact w

/-- `pop %rbx` at `0x4067e7`. -/
theorem rbx_of_pop {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x4067e7) :
    u.regValue .rbx = memLoad s.external (s.regValue .rsp) 64 := by
  have w := (effectAt F406720.row4067e7 inv active step pc).writes
  exact w.1

/-- `push %rbx` at `0x40672a`. -/
theorem slot_of_push {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x40672a) :
    memLoad u.external (s.regValue .rsp - 8) 64 = s.regValue .rbx := by
  have w := (effectAt F406720.row40672a inv active step pc).writes
  exact w.2

theorem rbx_at : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → ∀ ctx, Here s ctx →
    (∃ p ∈ rbxRow.live, onSpan h ctx p) → ctx.get .rbx = 0x44e040 := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv ctx here on
    obtain ⟨h0, e0, w0, rest, i, eq, _⟩ := rbx_holds inv ctx here on
    subst eq
    simp at len
  | succ n ih =>
    intro h s w len inv ctx here on
    obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := rbx_holds inv ctx here on
    rw [regs .rbx (by simp [rbxRow])]
    have step := anchor_step inv eq dec
    have len0 : h0.length ≤ n := by
      subst eq
      simp at len
      omega
    rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
    · simp only [rbxRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
      rcases pmem with rfl | rfl
      · -- `mov %rdi,%rbx`
        have rip : e0.before.RIP = 0x4011b1 := pc_of_at rfl rfl lo hi
        have ripN : (ctxOf e0.before).RIP.toNat = 0x4011b1 := by
          show e0.before.RIP.toNat = _
          rw [rip]
          rfl
        rw [rbx_of_mov inv0 sel0 step rip]
        exact rdi_at inv0 (here_of sel0) ⟨⟨0x4011a0, 0x4011b1, []⟩, by simp [rdiRow],
          by show 0x4011a0 ≤ _; omega, by show _ ≤ 0x4011b1; omega, List.nil_prefix⟩
      · -- `pop %rbx`
        have rip : e0.before.RIP = 0x4067e7 := pc_of_at rfl rfl lo hi
        have ripN : (ctxOf e0.before).RIP.toNat = 0x4067e7 := by
          show e0.before.RIP.toNat = _
          rw [rip]
          rfl
        have r := rsp_in (past_of_inv inv eq).frames.2.1 sel0
        rw [show e0.before.RIP.toNat = 0x4067e7 from ripN,
          show Sub.Pid1Stack.rspIn 0x4067e7 = (0x4479a0, 0x4479a0) from by decide +kernel] at r
        have rsp : e0.before.regValue .rsp = 0x4479a0 := by
          apply BitVec.eq_of_toNat_eq
          simp only at r
          show _ = 0x4479a0
          omega
        rw [rbx_of_pop inv0 sel0 step rip, rsp]
        have onS : ∃ p ∈ slotRow.live, onSpan h0 (ctxOf e0.before) p :=
          ⟨⟨0x40672b, 0x4067e7, [0x4031bd]⟩, by simp [slotRow],
            by show 0x40672b ≤ _; omega, by show _ ≤ 0x4067e7; omega, chain⟩
        obtain ⟨h1, e1, w1, rest1, i1, eq1, inv1, dec1, sel1, anch1, _, bytes1, _⟩ :=
          slot_holds inv0 _ (here_of sel0) onS
        have step1 := anchor_step inv0 eq1 dec1
        rcases anch1 with ⟨_, p1, pmem1, lo1, hi1, chain1⟩ | ⟨p1, pmem1, _⟩
        · simp only [slotRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem1
          subst pmem1
          have rip1 : e1.before.RIP = 0x40672a := pc_of_at rfl rfl lo1 hi1
          have ripN1 : (ctxOf e1.before).RIP.toNat = 0x40672a := by
            show e1.before.RIP.toNat = _
            rw [rip1]
            rfl
          have r1 := rsp_in (past_of_inv inv0 eq1).frames.2.1 sel1
          rw [show e1.before.RIP.toNat = 0x40672a from ripN1,
            show Sub.Pid1Stack.rspIn 0x40672a = (0x4479a8, 0x4479a8) from by decide +kernel] at r1
          have rsp1 : e1.before.regValue .rsp - 8 = 0x4479a0 := by
            have : e1.before.regValue .rsp = 0x4479a8 := by
              apply BitVec.eq_of_toNat_eq
              simp only at r1
              show _ = 0x4479a8
              omega
            rw [this]
            decide
          have push := slot_of_push inv1 sel1 step1 rip1
          rw [rsp1] at push
          obtain ⟨w1', inv1'⟩ := after_inv inv0 eq1
          have sel1' := selected_after F406720.row40672a inv1 sel1 step1 rip1
          have keep : memLoad e0.before.external 0x4479a0 64 =
              memLoad e1.after.external 0x4479a0 64 :=
            Receive.memLoad_of_gateByte_eq inv1'.endpoint.refined.machine sel1'
              inv0.endpoint.refined.machine sel0 (by decide) (by decide) (by decide)
              (fun j lt => bytes1 _ ⟨(0x4479a0, 0x4479a8), by simp [slotRow],
                by show 0x4479a0 ≤ (0x4479a0 : BitVec 64).toNat + j; simp,
                by show (0x4479a0 : BitVec 64).toNat + j < 0x4479a8; simp at lt ⊢; omega⟩)
          rw [keep, push]
          have len1 : h1.length ≤ n := by
            subst eq1
            simp at len0
            omega
          exact ih len1 inv1 (ctxOf e1.before) (here_of sel1)
            ⟨⟨0x406720, 0x40672a, [0x4031bd]⟩, by simp [rbxRow],
              by show 0x406720 ≤ _; omega, by show _ ≤ 0x40672a; omega, chain1⟩
        · simp [slotRow] at pmem1
    · simp [rbxRow] at pmem

/-! ### The chunk index store -/

/-- The chunk index store `0x403216` (`mov %eax,0x103098(%rbx)`) writes `0x5510d8 .. 0x5510db`,
below the model descriptor `0x5510dc .. 0x5510df` (`Tail.StoreOk 0x403216`). -/
theorem store403216 : ∀ {h s w i u es}, Invariant installed h s w →
    Control.selected s → s.RIP.toNat = 0x403216 → Engine.step P s (.run i) = .next u es →
    ∀ x, 0x5510dc ≤ x → x < 0x5510e0 → Control.gateByte u x = Control.gateByte s x := by
  intro h s w i u es inv active pc step x lo hi
  have at_ : s.RIP = 0x403216 := BitVec.eq_of_toNat_eq pc
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    rbx_at _ (Nat.le_refl _) inv (ctxOf s) (here_of active)
      ⟨⟨0x403111, 0x403216, []⟩, by simp [rbxRow], by show 0x403111 ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x403216; omega, List.nil_prefix⟩
  refine (W4011a0P08.write403216 inv active at_ step).1 x ?_
  rintro ⟨j, jlt, eq⟩
  have g : gpr64 s 3 = 0x44e040 := rb
  rw [g] at eq
  have addr : ((0x44e040 : BitVec 64) + 0x103098 + BitVec.ofNat 64 j).toNat = 0x5510d8 + j := by
    first
      | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (simp [BitVec.toNat_add]; omega)
  rw [addr] at eq
  omega

/-! ### Facts for the exit wipe (stated without the engine's types) -/

/-- On the exit arm `0x40133a .. 0x4013a2` the record pointer is in `rbx`. -/
theorem rbxExit : ∀ {h s w}, Invariant installed h s w → Control.selected s →
    0x40133a ≤ s.RIP.toNat → s.RIP.toNat ≤ 0x4013a2 → s.regValue .rbx = 0x44e040 := by
  intro h s w inv active lo hi
  exact rbx_at _ (Nat.le_refl _) inv (ctxOf s) (here_of active)
    ⟨⟨0x40133a, 0x4013a2, []⟩, by simp [rbxRow], lo, hi, List.nil_prefix⟩

/-- The registers the exit wipe reads at the continuation `0x40139d` of the AES-GCM open call are
those at the call `0x401398`. -/
theorem atCont_of
    (atCall : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401398 →
      s.regValue .r14 = 0x4510c0 ∧ 16 ≤ (s.regValue .r15).toNat ∧
        (s.regValue .r15).toNat ≤ 0x100010) :
    ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40139d →
      s.regValue .r14 = 0x4510c0 ∧ 16 ≤ (s.regValue .r15).toNat ∧
        (s.regValue .r15).toNat ≤ 0x100010 := by
  intro h s w inv active pc
  have ripN : (ctxOf s).RIP.toNat = 0x40139d := by
    show s.RIP.toNat = _
    rw [pc]
    rfl
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    t_holds inv (ctxOf s) (here_of active)
      ⟨⟨0x401398, 0x40139d, []⟩, by simp [rowT], by show 0x401398 ≤ _; omega,
        by show _ ≤ 0x40139d; omega, List.nil_prefix⟩
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [rowT, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have rip : e0.before.RIP = 0x401395 := pc_of_at rfl rfl lo hi
    have eff := effectAt F4011a0P00.row401395 inv0 sel0 step rip
    have urip : e0.after.RIP = 0x401398 := eff.rip
    obtain ⟨w', inv'⟩ := after_inv inv eq
    have sel' := selected_after F4011a0P00.row401395 inv0 sel0 step rip
    have r14 : s.regValue .r14 = e0.after.regValue .r14 := regs .r14 (by simp [rowT])
    have r15 : s.regValue .r15 = e0.after.regValue .r15 := regs .r15 (by simp [rowT])
    rw [r14, r15]
    exact atCall inv' sel' urip
  · simp [rowT] at pmem

end ProvableZdr.Gate.Proof.Pid1Entries.Phase

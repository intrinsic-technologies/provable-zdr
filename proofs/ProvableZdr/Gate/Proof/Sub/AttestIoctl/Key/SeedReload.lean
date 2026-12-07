import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedCopy
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P06

/-! # `PairFromReload`: key slot and seed at `0x402d7e` from one reload CALL

`key_from_reload` with the seed. One row, `tail2Row` (anchor: memcpy's RET into `0x402d3b`),
keeps both the key slot `[0x447ac8, 0x447b09)` and the record's seed `[0x447b30, 0x447b50)` from
that RET to `0x402d7e`, so `memcpy_leg_origin .reload` on its one anchor edge gives one reload
CALL for both: the key slot from `[0x447b50, 0x447b91)`, the seed from itself.

At `0x402d7e` the seed's 32 bytes are also at `rbx+0x3000 = 0x451040` (`seed_tail`): the tail
`0x402d3b .. 0x402d70` is four qword load/store pairs through `rbx = 0x44e040`
(`Session.rbx_session`), done as in `SeedCopy.lean`:

| qword | load | store |
|---|---|---|
| 0 | `0x402d3b` `rax ← [0x447b30]` | `0x402d4b` `[0x451040] ← rax` |
| 1 | `0x402d43` `rcx ← [0x447b38]` | `0x402d52` `[0x451048] ← rcx` |
| 2 | `0x402d59` `rax ← [0x447b40]` | `0x402d61` `[0x451050] ← rax` |
| 3 | `0x402d68` `rax ← [0x447b48]` | `0x402d70` `[0x451058] ← rax` | -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase WriteCensus
open ProvableZdr.Gate.Contracts.Wire

/-! ### `rbx` in the tail -/

theorem rbx_tail {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x402d3b ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x402d7e) : s.regValue .rbx = 0x44e040 :=
  Session.rbx_session inv sel (lo := 0x402bdf) (hi := 0x4030d6) (by decide +kernel) (by omega)
    (by omega)

/-! ### The steps -/

theorem ld402d3b : LoadStep 0x402d3b .rax 0x447b30 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P06.row402d3b.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : u.regValue .rax =
      memLoad s.external (s.regValue .rsp + (0x160 : BitVec 32).signExtend 64) 64 := eff.writes
  refine ⟨?_, fun b => (W4011a0P06.write402d3b inv sel ip st).1 b (fun x => x)⟩
  rw [val, sp]; rfl

theorem ld402d43 : LoadStep 0x402d43 .rcx 0x447b38 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P06.row402d43.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : u.regValue .rcx =
      memLoad s.external (s.regValue .rsp + (0x168 : BitVec 32).signExtend 64) 64 := eff.writes
  refine ⟨?_, fun b => (W4011a0P06.write402d43 inv sel ip st).1 b (fun x => x)⟩
  rw [val, sp]; rfl

theorem ld402d59 : LoadStep 0x402d59 .rax 0x447b40 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P06.row402d59.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : u.regValue .rax =
      memLoad s.external (s.regValue .rsp + (0x170 : BitVec 32).signExtend 64) 64 := eff.writes
  refine ⟨?_, fun b => (W4011a0P06.write402d59 inv sel ip st).1 b (fun x => x)⟩
  rw [val, sp]; rfl

theorem ld402d68 : LoadStep 0x402d68 .rax 0x447b48 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P06.row402d68.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : u.regValue .rax =
      memLoad s.external (s.regValue .rsp + (0x178 : BitVec 32).signExtend 64) 64 := eff.writes
  refine ⟨?_, fun b => (W4011a0P06.write402d68 inv sel ip st).1 b (fun x => x)⟩
  rw [val, sp]; rfl

/-- A `regDisp` store through `rbx = 0x44e040` at displacement `disp` misses `[a, a+8)` when that
interval is apart from `[0x44e040 + disp, +width)`. -/
theorem rbx_misses {s : KernelState} (rb : s.regValue .rbx = 0x44e040) {disp : BitVec 64}
    {width lo a : Nat} (place : ((0x44e040 : BitVec 64) + disp).toNat = lo)
    (fits : lo + width ≤ 2^64) (apart : a < lo ∨ lo + width ≤ a) :
    ¬ (WriteKind.regDisp 3 disp width).MayWrite s a := by
  change ¬ ∃ j < width, a = (s.regValue .rbx + disp + BitVec.ofNat 64 j).toNat
  rw [rb]
  exact misses' place fits apart

theorem st402d4b : StoreStep 0x402d4b .rax 0x451040 0x447b30 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P06.row402d4b.step inv.endpoint.refined.machine sel ip st
  have rb := rbx_tail inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : memLoad u.external (s.regValue .rbx + (0x3000 : BitVec 32).signExtend 64) 64 =
      s.regValue .rax := eff.writes
  have place : (0x44e040 : BitVec 64) + (0x3000 : BitVec 32).signExtend 64 = 0x451040 := by decide
  rw [rb, place] at val
  exact ⟨val, Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff),
    fun k hk => (W4011a0P06.write402d4b inv sel ip st).1 _
      (rbx_misses rb (lo := 0x451040) (by decide) (by decide) (by omega))⟩

theorem st402d52 : StoreStep 0x402d52 .rcx 0x451048 0x447b38 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P06.row402d52.step inv.endpoint.refined.machine sel ip st
  have rb := rbx_tail inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : memLoad u.external (s.regValue .rbx + (0x3008 : BitVec 32).signExtend 64) 64 =
      s.regValue .rcx := eff.writes
  have place : (0x44e040 : BitVec 64) + (0x3008 : BitVec 32).signExtend 64 = 0x451048 := by decide
  rw [rb, place] at val
  exact ⟨val, Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff),
    fun k hk => (W4011a0P06.write402d52 inv sel ip st).1 _
      (rbx_misses rb (lo := 0x451048) (by decide) (by decide) (by omega))⟩

theorem st402d61 : StoreStep 0x402d61 .rax 0x451050 0x447b40 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P06.row402d61.step inv.endpoint.refined.machine sel ip st
  have rb := rbx_tail inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : memLoad u.external (s.regValue .rbx + (0x3010 : BitVec 32).signExtend 64) 64 =
      s.regValue .rax := eff.writes
  have place : (0x44e040 : BitVec 64) + (0x3010 : BitVec 32).signExtend 64 = 0x451050 := by decide
  rw [rb, place] at val
  exact ⟨val, Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff),
    fun k hk => (W4011a0P06.write402d61 inv sel ip st).1 _
      (rbx_misses rb (lo := 0x451050) (by decide) (by decide) (by omega))⟩

theorem st402d70 : StoreStep 0x402d70 .rax 0x451058 0x447b48 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P06.row402d70.step inv.endpoint.refined.machine sel ip st
  have rb := rbx_tail inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : memLoad u.external (s.regValue .rbx + (0x3018 : BitVec 32).signExtend 64) 64 =
      s.regValue .rax := eff.writes
  have place : (0x44e040 : BitVec 64) + (0x3018 : BitVec 32).signExtend 64 = 0x451058 := by decide
  rw [rb, place] at val
  exact ⟨val, Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff),
    fun k hk => (W4011a0P06.write402d70 inv sel ip st).1 _
      (rbx_misses rb (lo := 0x451058) (by decide) (by decide) (by omega))⟩

/-! ### The tail's later `rbx` stores, by hand

The row check bounds a store through `rbx` by the whole session object, which holds the seed's
destination `0x451040`. These stores are bounded by hand: `rbx = 0x44e040` there. -/

theorem rbx_keeps {r : Row} {pc : Nat} {disp : BitVec 64} {width lo : Nat}
    (spec : WriteSpec (BitVec.ofNat 64 pc) (.regDisp 3 disp width))
    (l : 0x402d3b ≤ pc) (u : pc ≤ 0x402d7e)
    (place : ((0x44e040 : BitVec 64) + disp).toNat = lo) (fits : lo + width ≤ 2^64)
    (apart : ∀ a, r.Q a → a < lo ∨ lo + width ≤ a) : OwnStepKeeps r pc := by
  intro h s w i u' es inv _ _ sel pc' _ st a q
  have ip : s.RIP = BitVec.ofNat 64 pc :=
    BitVec.eq_of_toNat_eq (by rw [pc']; exact (Nat.mod_eq_of_lt (show pc < 2^64 by omega)).symm)
  have rb := rbx_tail inv sel (by omega) (by omega)
  exact (spec inv sel ip st).1 a (rbx_misses rb place fits (apart a q))

/-- The addresses of a row with two byte intervals. -/
theorem q_two {r : Row} {a1 b1 a2 b2 : Nat} (bytes : r.bytes = [(a1, b1), (a2, b2)]) {a : Nat}
    (q : r.Q a) : (a1 ≤ a ∧ a < b1) ∨ (a2 ≤ a ∧ a < b2) := by
  obtain ⟨p, mem, l, u⟩ := q
  rw [bytes] at mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl ⟨l, u⟩
  · exact .inr ⟨l, u⟩

/-! ### The rows -/

def tail2Row : Row where
  anchors := [Span.at 0x40681e [0x402d35]]
  live := [⟨0x402d3b, 0x402d7e, []⟩]
  bytes := [(0x447ac8, 0x447b09), (0x447b30, 0x447b50)]

def tl0Row : Row where
  anchors := [Span.at 0x402d3b]
  live := [⟨0x402d43, 0x402d4b, []⟩]
  regs := [.rax]
  bytes := [(0x447b30, 0x447b38)]

def tl1Row : Row where
  anchors := [Span.at 0x402d43]
  live := [⟨0x402d4b, 0x402d52, []⟩]
  regs := [.rcx]
  bytes := [(0x447b38, 0x447b40)]

def tl2Row : Row where
  anchors := [Span.at 0x402d59]
  live := [⟨0x402d61, 0x402d61, []⟩]
  regs := [.rax]
  bytes := [(0x447b40, 0x447b48)]

def tl3Row : Row where
  anchors := [Span.at 0x402d68]
  live := [⟨0x402d70, 0x402d70, []⟩]
  regs := [.rax]
  bytes := [(0x447b48, 0x447b50)]

def ts0Row : Row where
  anchors := [Span.at 0x402d4b]
  live := [⟨0x402d52, 0x402d7e, []⟩]
  bytes := [(0x451040, 0x451048), (0x447b30, 0x447b38)]
  byHand := [0x402d52, 0x402d61, 0x402d70, 0x402d77]

def ts1Row : Row where
  anchors := [Span.at 0x402d52]
  live := [⟨0x402d59, 0x402d7e, []⟩]
  bytes := [(0x451048, 0x451050), (0x447b38, 0x447b40)]
  byHand := [0x402d61, 0x402d70, 0x402d77]

def ts2Row : Row where
  anchors := [Span.at 0x402d61]
  live := [⟨0x402d68, 0x402d7e, []⟩]
  bytes := [(0x451050, 0x451058), (0x447b40, 0x447b48)]
  byHand := [0x402d70, 0x402d77]

def ts3Row : Row where
  anchors := [Span.at 0x402d70]
  live := [⟨0x402d77, 0x402d7e, []⟩]
  bytes := [(0x451058, 0x451060), (0x447b48, 0x447b50)]
  byHand := [0x402d77]

set_option maxRecDepth 65536

theorem tail2_l0 : liveOK tail2Row ⟨0x402d3b, 0x402d7e, []⟩ = true := by decide +kernel
theorem tail2_a0 : anchorOK (Span.at 0x40681e [0x402d35]) = true := by decide +kernel
theorem tl0_l0 : liveOK tl0Row ⟨0x402d43, 0x402d4b, []⟩ = true := by decide +kernel
theorem tl0_a0 : anchorOK (Span.at 0x402d3b) = true := by decide +kernel
theorem tl1_l0 : liveOK tl1Row ⟨0x402d4b, 0x402d52, []⟩ = true := by decide +kernel
theorem tl1_a0 : anchorOK (Span.at 0x402d43) = true := by decide +kernel
theorem tl2_l0 : liveOK tl2Row ⟨0x402d61, 0x402d61, []⟩ = true := by decide +kernel
theorem tl2_a0 : anchorOK (Span.at 0x402d59) = true := by decide +kernel
theorem tl3_l0 : liveOK tl3Row ⟨0x402d70, 0x402d70, []⟩ = true := by decide +kernel
theorem tl3_a0 : anchorOK (Span.at 0x402d68) = true := by decide +kernel
theorem ts0_l0 : liveOK ts0Row ⟨0x402d52, 0x402d7e, []⟩ = true := by decide +kernel
theorem ts0_a0 : anchorOK (Span.at 0x402d4b) = true := by decide +kernel
theorem ts1_l0 : liveOK ts1Row ⟨0x402d59, 0x402d7e, []⟩ = true := by decide +kernel
theorem ts1_a0 : anchorOK (Span.at 0x402d52) = true := by decide +kernel
theorem ts2_l0 : liveOK ts2Row ⟨0x402d68, 0x402d7e, []⟩ = true := by decide +kernel
theorem ts2_a0 : anchorOK (Span.at 0x402d61) = true := by decide +kernel
theorem ts3_l0 : liveOK ts3Row ⟨0x402d77, 0x402d7e, []⟩ = true := by decide +kernel
theorem ts3_a0 : anchorOK (Span.at 0x402d70) = true := by decide +kernel

theorem tail2_holds {h s w} (inv : Invariant installed h s w) : tail2Row.Holds h s :=
  quiet_holds rfl rfl (by decide) tail2_l0 tail2_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem tl0_holds {h s w} (inv : Invariant installed h s w) : tl0Row.Holds h s :=
  quiet_holds rfl rfl (by decide) tl0_l0 tl0_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem tl1_holds {h s w} (inv : Invariant installed h s w) : tl1Row.Holds h s :=
  quiet_holds rfl rfl (by decide) tl1_l0 tl1_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem tl2_holds {h s w} (inv : Invariant installed h s w) : tl2Row.Holds h s :=
  quiet_holds rfl rfl (by decide) tl2_l0 tl2_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem tl3_holds {h s w} (inv : Invariant installed h s w) : tl3Row.Holds h s :=
  quiet_holds rfl rfl (by decide) tl3_l0 tl3_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
/-- The four later `rbx` stores of the tail keep a row whose two intervals miss them. -/
theorem hand_store {r : Row} {a1 b1 a2 b2 pc : Nat} (bytes : r.bytes = [(a1, b1), (a2, b2)])
    (which : pc = 0x402d52 ∨ pc = 0x402d61 ∨ pc = 0x402d70 ∨ pc = 0x402d77)
    (apart : ∀ a, ((a1 ≤ a ∧ a < b1) ∨ (a2 ≤ a ∧ a < b2)) →
      (pc = 0x402d52 → a < 0x451048 ∨ 0x451050 ≤ a) ∧ (pc = 0x402d61 → a < 0x451050 ∨ 0x451058 ≤ a) ∧
      (pc = 0x402d70 → a < 0x451058 ∨ 0x451060 ≤ a) ∧ (pc = 0x402d77 → a < 0x5510e0 ∨ 0x5510e1 ≤ a)) :
    OwnStepKeeps r pc := by
  rcases which with rfl | rfl | rfl | rfl
  · exact rbx_keeps W4011a0P06.write402d52 (by decide) (by decide) (lo := 0x451048) (by decide)
      (by decide) (fun a q => (apart a (q_two bytes q)).1 rfl)
  · exact rbx_keeps W4011a0P06.write402d61 (by decide) (by decide) (lo := 0x451050) (by decide)
      (by decide) (fun a q => (apart a (q_two bytes q)).2.1 rfl)
  · exact rbx_keeps W4011a0P06.write402d70 (by decide) (by decide) (lo := 0x451058) (by decide)
      (by decide) (fun a q => (apart a (q_two bytes q)).2.2.1 rfl)
  · exact rbx_keeps W4011a0P06.write402d77 (by decide) (by decide) (lo := 0x5510e0) (by decide)
      (by decide) (fun a q => (apart a (q_two bytes q)).2.2.2 rfl)

/-- A one-span, one-anchor row with by-hand stores and quiet calls. -/
theorem hand_holds {r : Row} {p a : Span} (live : r.live = [p]) (anchors : r.anchors = [a])
    (inBss : r.bytes.all (fun b => decide (0x408000 ≤ b.1) && decide (b.2 ≤ 0x554728)) = true)
    (lp : liveOK r p = true) (la : anchorOK a = true) (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc)
    (dead : r.dead = []) (sys : noSys p = true) (crypto : noCrypto p = true)
    {h s w} (inv : Invariant installed h s w) : r.Holds h s :=
  Row.holds r (closed_one live anchors inBss lp la) hand
    (fun q mem => by
      rw [live, List.mem_singleton] at mem
      subst mem
      exact calls_quiet sys crypto)
    (fun _ mem => by rw [dead] at mem; cases mem) inv

theorem ts0_hand : ∀ pc ∈ ts0Row.byHand, OwnStepKeeps ts0Row pc := by
  intro pc mem
  simp only [ts0Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
  exact hand_store rfl (by omega) (fun a h => by omega)
theorem ts1_hand : ∀ pc ∈ ts1Row.byHand, OwnStepKeeps ts1Row pc := by
  intro pc mem
  simp only [ts1Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
  exact hand_store rfl (by omega) (fun a h => by omega)
theorem ts2_hand : ∀ pc ∈ ts2Row.byHand, OwnStepKeeps ts2Row pc := by
  intro pc mem
  simp only [ts2Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
  exact hand_store rfl (by omega) (fun a h => by omega)
theorem ts3_hand : ∀ pc ∈ ts3Row.byHand, OwnStepKeeps ts3Row pc := by
  intro pc mem
  simp only [ts3Row, List.mem_cons, List.mem_nil_iff, or_false] at mem
  exact hand_store rfl (by omega) (fun a h => by omega)

theorem ts0_holds {h s w} (inv : Invariant installed h s w) : ts0Row.Holds h s :=
  hand_holds rfl rfl (by decide) ts0_l0 ts0_a0 ts0_hand rfl (by decide +kernel) (by decide +kernel) inv
theorem ts1_holds {h s w} (inv : Invariant installed h s w) : ts1Row.Holds h s :=
  hand_holds rfl rfl (by decide) ts1_l0 ts1_a0 ts1_hand rfl (by decide +kernel) (by decide +kernel) inv
theorem ts2_holds {h s w} (inv : Invariant installed h s w) : ts2Row.Holds h s :=
  hand_holds rfl rfl (by decide) ts2_l0 ts2_a0 ts2_hand rfl (by decide +kernel) (by decide +kernel) inv
theorem ts3_holds {h s w} (inv : Invariant installed h s w) : ts3Row.Holds h s :=
  hand_holds rfl rfl (by decide) ts3_l0 ts3_a0 ts3_hand rfl (by decide +kernel) (by decide +kernel) inv

/-! ### The seed at `rbx+0x3000` -/

theorem t0 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402d7e) :
    ∀ k < 8, ∀ v, Control.gateByte s (0x447b30 + k) = some v →
      Control.gateByte s (0x451040 + k) = some v := by
  have n : s.RIP.toNat = 0x402d7e := by rw [pc]; rfl
  refine store_at (r := ts0Row) rfl rfl
    (fun k hk => ⟨(0x447b30, 0x447b38), by simp [ts0Row], by omega, by omega⟩)
    (fun k hk => ⟨(0x451040, 0x451048), by simp [ts0Row], by omega, by omega⟩) ts0_holds ?_ st402d4b
    (by decide) (by decide) (by decide) inv sel
    (on_one (lo := 0x402d52) (hi := 0x402d7e) (by simp [ts0Row]) (by omega) (by omega))
  intro h s w inv sel ip
  have n : s.RIP.toNat = 0x402d4b := by rw [ip]; rfl
  exact load_at (r := tl0Row) rfl rfl (by simp [tl0Row])
    (fun k hk => ⟨(0x447b30, 0x447b38), by simp [tl0Row], by omega, by omega⟩) tl0_holds ld402d3b
    (by decide) (by decide) (by decide) inv sel
    (on_one (lo := 0x402d43) (hi := 0x402d4b) (by simp [tl0Row]) (by omega) (by omega))

theorem t1 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402d7e) :
    ∀ k < 8, ∀ v, Control.gateByte s (0x447b38 + k) = some v →
      Control.gateByte s (0x451048 + k) = some v := by
  have n : s.RIP.toNat = 0x402d7e := by rw [pc]; rfl
  refine store_at (r := ts1Row) rfl rfl
    (fun k hk => ⟨(0x447b38, 0x447b40), by simp [ts1Row], by omega, by omega⟩)
    (fun k hk => ⟨(0x451048, 0x451050), by simp [ts1Row], by omega, by omega⟩) ts1_holds ?_ st402d52
    (by decide) (by decide) (by decide) inv sel
    (on_one (lo := 0x402d59) (hi := 0x402d7e) (by simp [ts1Row]) (by omega) (by omega))
  intro h s w inv sel ip
  have n : s.RIP.toNat = 0x402d52 := by rw [ip]; rfl
  exact load_at (r := tl1Row) rfl rfl (by simp [tl1Row])
    (fun k hk => ⟨(0x447b38, 0x447b40), by simp [tl1Row], by omega, by omega⟩) tl1_holds ld402d43
    (by decide) (by decide) (by decide) inv sel
    (on_one (lo := 0x402d4b) (hi := 0x402d52) (by simp [tl1Row]) (by omega) (by omega))

theorem t2 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402d7e) :
    ∀ k < 8, ∀ v, Control.gateByte s (0x447b40 + k) = some v →
      Control.gateByte s (0x451050 + k) = some v := by
  have n : s.RIP.toNat = 0x402d7e := by rw [pc]; rfl
  refine store_at (r := ts2Row) rfl rfl
    (fun k hk => ⟨(0x447b40, 0x447b48), by simp [ts2Row], by omega, by omega⟩)
    (fun k hk => ⟨(0x451050, 0x451058), by simp [ts2Row], by omega, by omega⟩) ts2_holds ?_ st402d61
    (by decide) (by decide) (by decide) inv sel
    (on_one (lo := 0x402d68) (hi := 0x402d7e) (by simp [ts2Row]) (by omega) (by omega))
  intro h s w inv sel ip
  have n : s.RIP.toNat = 0x402d61 := by rw [ip]; rfl
  exact load_at (r := tl2Row) rfl rfl (by simp [tl2Row])
    (fun k hk => ⟨(0x447b40, 0x447b48), by simp [tl2Row], by omega, by omega⟩) tl2_holds ld402d59
    (by decide) (by decide) (by decide) inv sel
    (on_one (lo := 0x402d61) (hi := 0x402d61) (by simp [tl2Row]) (by omega) (by omega))

theorem t3 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402d7e) :
    ∀ k < 8, ∀ v, Control.gateByte s (0x447b48 + k) = some v →
      Control.gateByte s (0x451058 + k) = some v := by
  have n : s.RIP.toNat = 0x402d7e := by rw [pc]; rfl
  refine store_at (r := ts3Row) rfl rfl
    (fun k hk => ⟨(0x447b48, 0x447b50), by simp [ts3Row], by omega, by omega⟩)
    (fun k hk => ⟨(0x451058, 0x451060), by simp [ts3Row], by omega, by omega⟩) ts3_holds ?_ st402d70
    (by decide) (by decide) (by decide) inv sel
    (on_one (lo := 0x402d77) (hi := 0x402d7e) (by simp [ts3Row]) (by omega) (by omega))
  intro h s w inv sel ip
  have n : s.RIP.toNat = 0x402d70 := by rw [ip]; rfl
  exact load_at (r := tl3Row) rfl rfl (by simp [tl3Row])
    (fun k hk => ⟨(0x447b48, 0x447b50), by simp [tl3Row], by omega, by omega⟩) tl3_holds ld402d68
    (by decide) (by decide) (by decide) inv sel
    (on_one (lo := 0x402d70) (hi := 0x402d70) (by simp [tl3Row]) (by omega) (by omega))

/-- At `0x402d7e` the 32 bytes at `0x451040` are those at `0x447b30`. -/
theorem seed_tail {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402d7e) :
    ∀ j : Fin 32, ∀ v, Control.gateByte s (0x447b30 + j.val) = some v →
      Control.gateByte s (0x451040 + j.val) = some v := by
  intro j v read
  have lt := j.isLt
  by_cases a : j.val < 8
  · exact t0 inv sel pc j.val a v read
  by_cases b : j.val < 16
  · have e1 : 0x447b30 + j.val = 0x447b38 + (j.val - 8) := by omega
    have e2 : 0x451040 + j.val = 0x451048 + (j.val - 8) := by omega
    rw [e1] at read; rw [e2]
    exact t1 inv sel pc _ (by omega) v read
  by_cases c : j.val < 24
  · have e1 : 0x447b30 + j.val = 0x447b40 + (j.val - 16) := by omega
    have e2 : 0x451040 + j.val = 0x451050 + (j.val - 16) := by omega
    rw [e1] at read; rw [e2]
    exact t2 inv sel pc _ (by omega) v read
  · have e1 : 0x447b30 + j.val = 0x447b48 + (j.val - 24) := by omega
    have e2 : 0x451040 + j.val = 0x451058 + (j.val - 24) := by omega
    rw [e1] at read; rw [e2]
    exact t3 inv sel pc _ (by omega) v read

/-! ### `PairFromReload` -/

/-- The reload copy moves the key slot from `[0x447b50, 0x447b91)`. -/
theorem reload_origin : ∀ j : Fin 65, moveOrigin .reload (0x447ac8+j.val) = 0x447b50+j.val := by
  decide +kernel

/-- **`PairFromReload`.** -/
theorem pairFromReload (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) : PairFromReload := by
  intro h x w inv sel pc
  have n : x.RIP.toNat = 0x402d7e := by rw [pc]; rfl
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, bytes, _⟩ :=
    tail2_holds inv (ctxOf x) (here_of sel) ⟨_, List.mem_singleton_self _,
      by show 0x402d3b ≤ x.RIP.toNat; omega, by show x.RIP.toNat ≤ 0x402d7e; omega, List.nil_prefix⟩
  rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
  · simp only [tail2Row, List.mem_singleton] at pmem
    subst pmem
    have ip : e0.before.RIP = 0x40681e := pc_of_at rfl rfl lo hi
    obtain ⟨pre, call, body, c, split, invC, selC, callPC, copy⟩ :=
      memcpy_leg_origin retAligned liveFrames .reload (.inr (.inr (.inr rfl))) inv0 sel0 ip dec
        (anchor_step inv eq dec) chain
    obtain ⟨si, di, dx⟩ := reload_args invC selC callPC
    have moved := copy si di dx
    obtain ⟨-, o2, -⟩ := seed_origins
    refine ⟨pre, call, body ++ e0 :: rest, c, by rw [eq, split]; simp, invC, selC, callPC, ?_, ?_⟩
    · intro j v read
      have kept := bytes (0x447ac8 + j.val) ⟨(0x447ac8, 0x447b09), by simp [tail2Row], by omega,
        by have := j.isLt; show 0x447ac8 + j.val < 0x447b09; omega⟩
      rw [kept]
      exact moved _ v (by rw [reload_origin j]; omega) (by rw [reload_origin j]; exact read)
    · intro j v read
      apply seed_tail inv sel pc j v
      have kept := bytes (0x447b30 + j.val) ⟨(0x447b30, 0x447b50), by simp [tail2Row], by omega,
        by have := j.isLt; show 0x447b30 + j.val < 0x447b50; omega⟩
      rw [kept]
      exact moved _ v (by rw [o2 j]; omega) (by rw [o2 j]; exact read)
  · simp [tail2Row] at pmem

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key

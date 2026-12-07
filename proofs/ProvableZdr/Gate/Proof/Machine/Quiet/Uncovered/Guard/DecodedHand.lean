import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecodedRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.HeadFrames

/-! # The decoder rows hold

The by-hand stores of `DecodedRows` go through `rbx = 0x447b10` (the result), `r14 = 0x447a50` or
`rsi = 0x447a50` (`Dec`). Those values come from `HeadFrames` (`rbx_out_pc`, `r14_out_pc`,
`rsi_dec_atP`, all from `Parts`), and each store's interval, by its census `WriteSpec`, misses the
row's bytes (`keeps_regDisp`, one kernel check per store). No row has a syscall or a crypto call
on its live spans (`Session.Src.quiet_calls`), and none has dead spans. So every row holds from
the source facts (`Row.holds_src`, no `Invariant.sourceFacts`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
namespace DecProv
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept WriteCensus

/-! ## By-hand stores -/

/-- A store `[reg + disp, reg + disp + wd)` whose base register holds `v` misses the row's
bytes. -/
theorem keeps_regDisp {r : Row} {pc : Nat} {reg : Fin 16} {disp : BitVec 64} {wd v : Nat}
    (spec : WriteSpec (BitVec.ofNat 64 pc) (.regDisp reg disp wd))
    (val : ∀ {h s w}, Invariant installed h s w → Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
      s.RIP.toNat = pc → gpr64 s reg = BitVec.ofNat 64 v)
    (pcSmall : pc < 2 ^ 64 := by decide) (small : v + disp.toNat + wd < 2 ^ 64 := by decide)
    (miss : r.bytes.all (fun p => decide (p.2 ≤ v + disp.toNat ∨ v + disp.toNat + wd ≤ p.1))
      = true := by decide) :
    OwnStepKeeps r pc := by
  intro h s w i u es inv parts past sel ip _ step a q
  have rip : s.RIP = BitVec.ofNat 64 pc := by
    apply BitVec.eq_of_toNat_eq
    rw [ip]
    simp [Nat.mod_eq_of_lt pcSmall]
  refine (spec inv sel rip step).1 a ?_
  rintro ⟨j, hj, eq⟩
  rw [val inv parts past sel ip] at eq
  have hv : v < 2 ^ 64 := by omega
  have hj' : j < 2 ^ 64 := by omega
  have addr : (BitVec.ofNat 64 v + disp + BitVec.ofNat 64 j).toNat = v + disp.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt (by omega : v + disp.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : v + disp.toNat + j < 2 ^ 64)]
  rw [addr] at eq
  obtain ⟨p, pm, lo, hi⟩ := q
  have m := List.all_eq_true.mp miss p pm
  simp only [decide_eq_true_eq] at m
  omega

/-- `rbx = 0x447b10` at a store of `rbxOutPCs`. -/
theorem rbx_val {pc : Nat} (mem : pc ∈ rbxOutPCs := by decide) :
    ∀ {h s w}, Invariant installed h s w → Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
      s.RIP.toNat = pc → gpr64 s 3 = BitVec.ofNat 64 0x447b10 :=
  fun inv parts past sel ip => rbx_out_pc inv parts past sel (ip ▸ mem)

/-- `r14 = 0x447a50` at a store of `r14OutPCs`. -/
theorem r14_val {pc : Nat} (mem : pc ∈ r14OutPCs := by decide) :
    ∀ {h s w}, Invariant installed h s w → Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
      s.RIP.toNat = pc → gpr64 s 14 = BitVec.ofNat 64 0x447a50 :=
  fun inv parts past sel ip => r14_out_pc inv parts past sel (ip ▸ mem)

/-- `rsi = 0x447a50` at a store on a span `[lo, hi]` of `decRsi`. -/
theorem rsi_val {pc : Nat} (lo hi : Nat) (span : (⟨lo, hi, []⟩ : Span) ∈ decRsi.live := by decide)
    (l : lo ≤ pc := by decide) (r : pc ≤ hi := by decide) :
    ∀ {h s w}, Invariant installed h s w → Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
      s.RIP.toNat = pc → gpr64 s 6 = BitVec.ofNat 64 0x447a50 :=
  fun {_ s _} inv parts past sel ip => rsi_dec_atP inv parts past sel span
    ⟨by show lo ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ hi; omega, List.nil_prefix⟩

/-- The by-hand stores of `bufRow` / `lenRow`: the `map_max`, `tstr` and `head`/`take` stores
through the result or `Dec.pos`. -/
theorem dec_hand {r : Row}
    (byHand : r.byHand = [0x4062e4, 0x4062ea, 0x4062ef, 0x4062f7, 0x4062fd, 0x4060a7, 0x4060ad,
      0x4060b2, 0x4060da, 0x40628c, 0x406295, 0x405e96, 0x405f08, 0x40603f])
    (miss : ∀ p ∈ r.bytes, 0x447a50 ≤ p.1 ∧ p.2 ≤ 0x447a60) :
    ∀ pc ∈ r.byHand, OwnStepKeeps r pc := by
  have all : ∀ k : Nat, 0x447a60 ≤ k →
      r.bytes.all (fun p => decide (p.2 ≤ k ∨ k + 1 ≤ p.1)) = true := by
    intro k hk
    apply List.all_eq_true.mpr
    intro p pm
    have := miss p pm
    simp only [decide_eq_true_eq]
    omega
  have all8 : ∀ k : Nat, 0x447a60 ≤ k →
      r.bytes.all (fun p => decide (p.2 ≤ k ∨ k + 8 ≤ p.1)) = true := by
    intro k hk
    apply List.all_eq_true.mpr
    intro p pm
    have := miss p pm
    simp only [decide_eq_true_eq]
    omega
  intro pc mem
  rw [byHand] at mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keeps_regDisp W4062b0.write4062e4 rbx_val (miss := all _ (by decide))
  · exact keeps_regDisp W4062b0.write4062ea rbx_val (miss := all _ (by decide))
  · exact keeps_regDisp W4062b0.write4062ef rbx_val (miss := all _ (by decide))
  · exact keeps_regDisp W4062b0.write4062f7 rbx_val (miss := all8 _ (by decide))
  · exact keeps_regDisp W4062b0.write4062fd rbx_val (miss := all _ (by decide))
  · exact keeps_regDisp W406060.write4060a7 rbx_val (miss := all _ (by decide))
  · exact keeps_regDisp W406060.write4060ad rbx_val (miss := all _ (by decide))
  · exact keeps_regDisp W406060.write4060b2 rbx_val (miss := all8 _ (by decide))
  · exact keeps_regDisp W406060.write4060da r14_val (miss := all8 _ (by decide))
  · exact keeps_regDisp W406060.write40628c rbx_val (miss := all8 _ (by decide))
  · exact keeps_regDisp W406060.write406295 rbx_val (miss := all _ (by decide))
  · exact keeps_regDisp W405e70.write405e96 (rsi_val 0x405e70 0x405ffd) (miss := all8 _ (by decide))
  · exact keeps_regDisp W405e70.write405f08 (rsi_val 0x405e70 0x405ffd) (miss := all8 _ (by decide))
  · exact keeps_regDisp W406010.write40603f (rsi_val 0x406010 0x40604b) (miss := all8 _ (by decide))

theorem buf_hand : ∀ pc ∈ bufRow.byHand, OwnStepKeeps bufRow pc :=
  dec_hand rfl (by intro p pm; simp only [bufRow, List.mem_singleton] at pm; subst pm; decide)

theorem len_hand : ∀ pc ∈ lenRow.byHand, OwnStepKeeps lenRow pc :=
  dec_hand rfl (by intro p pm; simp only [lenRow, List.mem_singleton] at pm; subst pm; decide)

theorem tstrLen_hand : ∀ pc ∈ tstrLen.byHand, OwnStepKeeps tstrLen pc := by
  intro pc mem
  simp only [tstrLen, List.mem_singleton] at mem
  subst mem
  exact keeps_regDisp W406060.write4060b2 rbx_val

theorem bstrPtr_hand : ∀ pc ∈ bstrPtr.byHand, OwnStepKeeps bstrPtr pc := by
  intro pc mem
  simp only [bstrPtr, List.mem_singleton] at mem
  subst mem
  exact keeps_regDisp W406310.write406390 rbx_val

/-! ## The rows hold -/

theorem buf_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    bufRow.Holds h s :=
  Row.holds_src bufRow bufRow_closed buf_hand
    (Session.Src.quiet_calls rfl (by decide +kernel)) (fun _ m => by simp [bufRow] at m) inv src

theorem len_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    lenRow.Holds h s :=
  Row.holds_src lenRow lenRow_closed len_hand
    (Session.Src.quiet_calls rfl (by decide +kernel)) (fun _ m => by simp [lenRow] at m) inv src

theorem tstrSlice_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    tstrSlice.Holds h s :=
  Row.holds_regs_src tstrSlice tstrSlice_closed (fun _ m => by simp [tstrSlice] at m) rfl
    (fun _ m => by simp [tstrSlice] at m) inv src

theorem tstrLen_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    tstrLen.Holds h s :=
  Row.holds_src tstrLen tstrLen_closed tstrLen_hand
    (Session.Src.quiet_calls rfl (by decide +kernel)) (fun _ m => by simp [tstrLen] at m) inv src

theorem bstrPtr_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    bstrPtr.Holds h s :=
  Row.holds_src bstrPtr bstrPtr_closed bstrPtr_hand
    (Session.Src.quiet_calls rfl (by decide +kernel)) (fun _ m => by simp [bstrPtr] at m) inv src

theorem out_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    outRow.Holds h s :=
  Row.holds_src outRow outRow_closed (fun _ m => by simp [outRow] at m)
    (Session.Src.quiet_calls rfl (by decide +kernel)) (fun _ m => by simp [outRow] at m) inv src

theorem key1_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    key1.Holds h s :=
  Row.holds_src key1 key1_closed (fun _ m => by simp [key1] at m)
    (Session.Src.quiet_calls rfl (by decide +kernel)) (fun _ m => by simp [key1] at m) inv src

theorem key2_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    key2.Holds h s :=
  Row.holds_src key2 key2_closed (fun _ m => by simp [key2] at m)
    (Session.Src.quiet_calls rfl (by decide +kernel)) (fun _ m => by simp [key2] at m) inv src

theorem doc_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    docRow.Holds h s :=
  Row.holds_src docRow docRow_closed (fun _ m => by simp [docRow] at m)
    (Session.Src.quiet_calls rfl (by decide +kernel)) (fun _ m => by simp [docRow] at m) inv src

end DecProv
end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

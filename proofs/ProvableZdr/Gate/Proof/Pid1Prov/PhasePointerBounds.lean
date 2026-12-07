import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransfer
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsDecryptSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsZeroSrc

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov Sub.Kept WriteCensus
open Sub.Kept.PhaseLoops

/-- Replay the checked loop-table step using only the source and its archive. -/
theorem loopClause_after {R : Type} {G : R → Vals → Prop}
    {tbl : PhaseLoops.Table R}
    (established : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Inv G tbl s)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (advance : StepOkS G tbl s.RIP.toNat) :
    Clause G tbl u.RIP.toNat (ThreadContext.capture u) := by
  apply advance inv src _ on step rfl (clause_at (established inv src) on)
  intro pre e tail split
  obtain ⟨v, archived⟩ := inv.prefix pre.length e (by simp [split])
  exact established (by simpa [split] using archived) (src_prefix src split)

private theorem decryptSh {pc} (store : pc ∈ Decrypt.storePCs) :
    Decrypt.postTable.lookup pc = some (.reg .tail) ∨
      Decrypt.postTable.lookup pc = some (.reg .word) :=
  (show ∀ p ∈ Decrypt.storePCs, Decrypt.postTable.lookup p = some (.reg .tail) ∨
    Decrypt.postTable.lookup p = some (.reg .word) from by decide +kernel) _ store

theorem decryptPointerRange {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (source : s.RIP.toNat ∈ Decrypt.postSrc) (target : u.RIP.toNat ∈ Decrypt.storePCs) :
    0x4510c8 ≤ (u.regValue .rax).toNat ∧ (u.regValue .rax).toNat ≤ 0x5510d1 := by
  have facts := loopClause_after Decrypt.postInvS inv src on step (Decrypt.postStepsS Decrypt.atContS _ source)
  rcases decryptSh target with tail | word
  · have g := sourceReg tail facts
    change Decrypt.DG .tail (vals (ThreadContext.capture u)) at g
    simp only [Decrypt.DG, vals] at g
    change 0x4510c8 ≤ Pid1Entries.Tail.rv (ThreadContext.capture u) .rax ∧
      Pid1Entries.Tail.rv (ThreadContext.capture u) .rax ≤ 0x5510d1
    omega
  · have g := sourceReg word facts
    simp only [Decrypt.DG, vals] at g
    change 0x4510c8 ≤ Pid1Entries.Tail.rv (ThreadContext.capture u) .rax ∧
      Pid1Entries.Tail.rv (ThreadContext.capture u) .rax ≤ 0x5510d1
    omega

private theorem zeroPointerRows : ∀ pc ∈ Zero.storePCs,
    Zero.zeroTable.lookup pc = some (.reg .z) ∧ fixedPointerOperand pc = true ∧
      (pointerStoreAt pc).any (fun site => match site.kind with
        | .regIdx b r scale d width => decide (b.val = 3 ∧ r.val = 0 ∧ scale = 0 ∧ width = 1 ∧
            (d.toNat = 0 ∨ 2^64 - 7 ≤ d.toNat)) &&
              site.alternatives.any (fun alt => alt.caller.isNone && alt.object == FixedObject.session.objectBound)
        | _ => false) = true := by decide +kernel

theorem zeroPointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (ord : s.RIP ∉ CallSetup.syscallPCs)
    (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true) (base : SessionRbxStep s)
    (source : s.RIP.toNat ∈ Zero.zeroSrc) (target : u.RIP.toNat ∈ Zero.storePCs) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨look, ordinary, store⟩ := zeroPointerRows _ target
  have body := loopClause_after Zero.zeroInvS inv src on step (StepOk.src (Zero.zeroSteps _ source))
  have idx := sourceReg look body
  change Zero.ZG .z (vals (ThreadContext.capture u)) at idx
  have index : (u.regValue .rax).toNat % 8 = 7 ∧ (u.regValue .rax).toNat ≤ 0x2fff := idx
  have inputs : ∀ p ∈ Zero.zeroSrc, sessionRbxSource p = true := by decide +kernel
  have rbx := base (inputs _ source) on ord step
  let ctx := ThreadContext.capture u
  cases siteEq : pointerStoreAt u.RIP.toNat with
  | none => simp [siteEq] at store
  | some site =>
    simp only [siteEq, Option.any_some] at store
    cases kind : site.kind <;>
      simp only [kind, Bool.and_eq_true, decide_eq_true_eq] at store <;> try contradiction
    case regIdx b r scale d width =>
      obtain ⟨⟨eb, er, rfl, rfl, disp⟩, alts⟩ := store
      obtain rfl : b = (3 : Fin 16) := Fin.ext eb
      obtain rfl : r = (0 : Fin 16) := Fin.ext er
      obtain ⟨alt, listed, ok⟩ := List.any_eq_true.mp alts
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨noCaller, fitObj⟩ := ok
      obtain ⟨caller, obj⟩ := alt
      change caller.isNone = true at noCaller
      obtain rfl := Option.isNone_iff_eq_none.mp noCaller
      obtain rfl : obj = FixedObject.session.objectBound := fitObj
      refine pointerLanding (ctx := ctx) siteEq listed (fixedPointerOperand_landing reached ordinary)
        (a := 0x44e040) (b := (0x44e040 : BitVec 64) + u.regValue .rax + d) (width := 1)
        ⟨_,rfl,rfl⟩ (by decide) ?_ ?_ (by simp)
      · rw [kind]
        change some (u.regValue .rbx + (u.regValue .rax <<< 0) + d, 1) = _
        rw [rbx, BitVec.shiftLeft_zero]
      · change 0x44e040 ≤ ((0x44e040 : BitVec 64) + u.regValue .rax + d).toNat ∧
          ((0x44e040 : BitVec 64) + u.regValue .rax + d).toNat + 1 ≤ 0x554728
        have indexLo : 7 ≤ (u.regValue .rax).toNat := by omega
        have inWidth := d.isLt
        rw [BitVec.toNat_add, BitVec.toNat_add]
        simp only [show (0x44e040 : BitVec 64).toNat = 0x44e040 from rfl]
        change 0x44e040 ≤ ((0x44e040 + (u.regValue .rax).toNat) % 2^64 + d.toNat) % 2^64 ∧ _
        rw [Nat.mod_eq_of_lt (by omega : 0x44e040 + (u.regValue .rax).toNat < 2^64)]
        rcases disp with zero | neg
        · rw [zero]
          simp only [Nat.add_zero]
          rw [Nat.mod_eq_of_lt (by omega : 0x44e040 + (u.regValue .rax).toNat < 2^64)]
          omega
        · have fits : 2^64 ≤ 0x44e040 + (u.regValue .rax).toNat + d.toNat := by omega
          rw [Nat.mod_eq_sub_mod fits, Nat.mod_eq_of_lt (by omega)]
          omega

private theorem decryptSources_checked : ∀ pc ∈ decryptPointerSources, pc ∈ Decrypt.postSrc := by
  decide +kernel

private theorem decryptTargets_checked : ∀ pc ∈ decryptPointerTargets, pc ∈ Decrypt.storePCs := by
  decide +kernel

private theorem zeroSources_checked : ∀ pc ∈ zeroPointerSources, pc ∈ Zero.zeroSrc := by
  decide +kernel

private theorem zeroTargets_checked : ∀ pc ∈ zeroPointerTargets, pc ∈ Zero.storePCs := by
  decide +kernel

theorem phaseLoopPointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (ord : s.RIP ∉ CallSetup.syscallPCs)
    (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true) (base : SessionRbxStep s)
    (pair : phaseLoopPointerPair s.RIP.toNat u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  simp only [phaseLoopPointerPair, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at pair
  rcases pair with ⟨pre, post⟩ | ⟨pre, post⟩
  · obtain ⟨_, size⟩ := List.mem_filter.mp post
    exact rangeDispLanding size reached
      (decryptPointerRange inv src on step (decryptSources_checked _ pre) (decryptTargets_checked _ post))
      ⟨_, rfl, rfl⟩ (by decide)
  · exact zeroPointerStep inv src on ord step reached base
      (zeroSources_checked _ pre) (zeroTargets_checked _ post)

end ProvableZdr.Gate.Proof.Pid1Prov

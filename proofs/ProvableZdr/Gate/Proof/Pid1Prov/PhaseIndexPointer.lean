import ProvableZdr.Gate.Proof.Pid1Prov.PhasePointerBounds
import ProvableZdr.Gate.Census.Rows.F4011a0P08
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubCore

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov Sub.Kept
open Sub.Kept.PhaseLoops
open Pid1Entries.Tail (ctxOf rv rv_keep sub_eq_zero_iff taken5)
open Sub.SealSite (kept_of_effect)

private def phaseBuffer : ObjectBound := ⟨⟨.phase, 0x1e0⟩, 0x400⟩

def phaseIndexPointer (pc : Nat) (index : X86.Syntax.Reg) (upper : Nat) : Bool :=
  fixedPointerOperand pc && (pointerStoreAt pc).any fun p => match p.kind with
    | .regIdx b i scale d width => decide (b.val = 4 ∧ i = index.fin ∧ scale = 0 ∧ 0 < width ∧
        0x1e0 ≤ d.toNat ∧ upper + d.toNat + width ≤ 0x5e0) &&
        p.alternatives.any (fun a => a.caller.isNone && a.object == phaseBuffer)
    | _ => false

open WriteCensus in
theorem phaseIndexLanding {h u index upper} (check : phaseIndexPointer u.RIP.toNat index upper = true)
    (reached : ReleasePC.reached u.RIP.toNat = true) (rsp : u.regValue .rsp = 0x4479d0)
    (bound : (u.regValue index).toNat ≤ upper) : HoldsAt gateTable h u (ThreadContext.capture u) := by
  simp only [phaseIndexPointer, Bool.and_eq_true] at check
  obtain ⟨fixed, ptr⟩ := check
  cases found : pointerStoreAt u.RIP.toNat with
  | none => simp [found] at ptr
  | some site =>
    simp only [found, Option.any_some] at ptr
    cases kind : site.kind <;> simp only [kind, Bool.and_eq_true, decide_eq_true_eq] at ptr <;> try contradiction
    case regIdx b i scale d width =>
      obtain ⟨⟨bEq, rfl, rfl, positive, lo, hi⟩, alts⟩ := ptr
      obtain rfl : b = (4 : Fin 16) := Fin.ext bEq
      obtain ⟨alt, member, check⟩ := List.any_eq_true.mp alts
      simp only [Bool.and_eq_true, beq_iff_eq] at check
      obtain ⟨noCaller, object⟩ := check
      have none : alt.caller = none := Option.isNone_iff_eq_none.mp noCaller
      let ctx := ThreadContext.capture u
      have start : alt.object.start.At h 0x447bb0 := by rw [object]; exact ⟨_, rfl, rfl⟩
      have room : 0x447bb0 + alt.object.capacity ≤ 2^64 := by rw [object]; decide
      refine pointerLanding (ctx := ctx) found member (fixedPointerOperand_landing reached fixed) start room
        (b := (0x4479d0 : BitVec 64) + u.regValue index + d) (width := width) ?_ ?_ (by simp [none])
      · rw [kind]
        change some (u.regValue .rsp + (u.regValue index <<< 0) + d, width) = _
        rw [rsp, BitVec.shiftLeft_zero]
      · rw [object]
        change 0x447bb0 ≤ ((0x4479d0 : BitVec 64) + u.regValue index + d).toNat ∧
          ((0x4479d0 : BitVec 64) + u.regValue index + d).toNat + width ≤ 0x447fb0
        have addr : ((0x4479d0 : BitVec 64) + u.regValue index + d).toNat =
            0x4479d0 + (u.regValue index).toNat + d.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_add]
          change ((0x4479d0 + (u.regValue index).toNat) % 2^64 + d.toNat) % 2^64 = _
          rw [Nat.mod_eq_of_lt (by omega : 0x4479d0 + (u.regValue index).toNat < 2^64),
            Nat.mod_eq_of_lt (by omega : 0x4479d0 + (u.regValue index).toNat + d.toNat < 2^64)]
        rw [addr]
        omega

theorem phaseRspStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (bounds : 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4)
    (keep : regsOK { anchors := [], live := [], regs := [.rsp] } s.RIP.toNat = true)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .rsp = 0x4479d0 := by
  exact (own_regs keep inv on rfl step .rsp (by simp)).trans
    (phaseRsp_eq inv.endpoint.refined.machine on rfl (.inl bounds))

private inductive PadShape where
  | store | added
  deriving DecidableEq

private def padG : PadShape → Vals → Prop
  | .store, v => v .rax % 7 = 0 ∧ v .rax ≤ 0x3f7
  | .added, v => v .rax % 7 = 0 ∧ v .rax ≤ 0x3fe

private def padTable : Table PadShape :=
  ((0x40339e :: padStores ++ [0x4033d8]).map fun pc => (pc, .reg .store)) ++
  [(0x4033dc, .reg .added), (0x4033e2, .jcc 5 (some .store) none)]

private theorem padStableStep {row} (member : row ∈ padStable) : StepOk padG padTable row.1 := by
  intro h s w i u es inv _ active step pc clause
  have all : ∀ row ∈ padStable,
    (BitVec.ofNat 64 row.1, .ord .keep (.fall (BitVec.ofNat 64 row.2))) ∈ All.allEntries ∧
    row.1 < 2^64 ∧ (BitVec.ofNat 64 row.2).toNat = row.2 ∧
    regsOK { anchors := [], live := [], regs := [.rax] } row.1 = true ∧
    padTable.lookup row.1 = some (.reg .store) ∧ padTable.lookup row.2 = some (.reg .store) := by decide +kernel
  obtain ⟨rowMem, small, toNat, regs, src, dst⟩ := all _ member
  have result := All.allEntries_spec _ rowMem inv active (SlotLoops.ripOf pc small) step
  have keep := own_regs regs inv active pc step .rax (by simp)
  apply land (.reg .store) result.2.2.1 (toNat.symm ▸ dst)
  have original := sourceReg src clause
  change (u.regValue .rax).toNat % 7 = 0 ∧ (u.regValue .rax).toNat ≤ 0x3f7
  rw [keep]
  exact original

private theorem padInit : StepOk padG padTable 0x40339c := by
  intro h s w i u es inv _ active step pc _
  have eff := fEff F4011a0P08.row40339c inv active step pc
  obtain ⟨x, result⟩ : ∃ x : BitVec 32, u.regValue .rax = (x ^^^ x).setWidth 64 := ⟨_, eff.writes⟩
  apply land (next := 0x40339e) (.reg .store) eff.rip (by decide)
  change (u.regValue .rax).toNat % 7 = 0 ∧ (u.regValue .rax).toNat ≤ 0x3f7
  rw [result, BitVec.xor_self]
  decide

private theorem padAdd : StepOk padG padTable 0x4033d8 := by
  intro h s w i u es inv _ active step pc clause
  have eff := fEff F4011a0P08.row4033d8 inv active step pc
  have reg : u.regValue .rax = s.regValue .rax + (0x7 : BitVec 8).signExtend 64 := eff.writes
  obtain ⟨mod, bound⟩ : (s.regValue .rax).toNat % 7 = 0 ∧ (s.regValue .rax).toNat ≤ 0x3f7 :=
    sourceReg (tbl := padTable) (sh := .store) (by decide) clause
  apply land (next := 0x4033dc) (.reg .added) eff.rip (by decide)
  change (u.regValue .rax).toNat % 7 = 0 ∧ (u.regValue .rax).toNat ≤ 0x3fe
  rw [reg, BitVec.toNat_add]
  change (((s.regValue .rax).toNat + 7) % 2^64) % 7 = 0 ∧
    ((s.regValue .rax).toNat + 7) % 2^64 ≤ 0x3fe
  rw [Nat.mod_eq_of_lt (by omega : (s.regValue .rax).toNat + 7 < 2^64)]
  omega

private theorem padCmp : StepOk padG padTable 0x4033dc := by
  intro h s w i u es inv _ active step pc clause
  have eff := fEff F4011a0P08.row4033dc inv active step pc
  have keep := own_regs (r := { anchors := [], live := [], regs := [.rax] })
    (by rw [pc]; decide +kernel) inv active rfl step .rax (by simp)
  obtain ⟨mod, bound⟩ : (s.regValue .rax).toNat % 7 = 0 ∧ (s.regValue .rax).toNat ≤ 0x3fe :=
    sourceReg (tbl := padTable) (sh := .added) (by decide) clause
  apply land (next := 0x4033e2) (.jcc 5 (some .store) none) eff.rip (by decide)
  refine ⟨fun taken => ?_, fun _ => trivial⟩
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (s.regValue .rax - (0x3fe : BitVec 32).signExtend 64 == 0) := eff.flags.2.2.2.1
  have notLast : (s.regValue .rax).toNat ≠ 0x3fe := by
    intro eq
    have ne : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp taken
    rw [zf, show s.regValue .rax = 0x3fe from BitVec.eq_of_toNat_eq eq] at ne
    exact Bool.noConfusion ne
  change (u.regValue .rax).toNat % 7 = 0 ∧ (u.regValue .rax).toNat ≤ 0x3f7
  rw [keep]
  omega

private theorem padSteps : ∀ p ∈ padSources, StepOk padG padTable p := by
  intro p mem
  simp only [padSources, List.cons_append, List.nil_append, List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rfl | rest
  · exact padInit
  · exact padAdd
  · exact padCmp
  · exact jccStep padTable (.jcc8 5 0xbc) 0x4033e2 5 (some .store) none
  · obtain ⟨row, member, rfl⟩ := List.mem_map.mp rest
    exact padStableStep member

set_option maxRecDepth 65536 in
private theorem padInv {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Inv padG padTable s := by
  apply inv_ofS padTable padSources (fun p mem => StepOk.src (padSteps p mem)) _ _ _ inv src
  all_goals decide +kernel

theorem padPointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true) (source : s.RIP.toNat ∈ padSources)
    (target : u.RIP.toNat ∈ padStores) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have sourcesChecked : ∀ p ∈ padSources, (0x4011b1 ≤ p ∧ p ≤ 0x4057e4) ∧
      regsOK { anchors := [], live := [], regs := [.rsp] } p = true := by decide +kernel
  have targetsChecked : ∀ p ∈ padStores, padTable.lookup p = some (.reg .store) ∧ phaseIndexPointer p .rax 0x3f7 = true := by
    decide +kernel
  obtain ⟨pp, allowed⟩ := sourcesChecked _ source
  obtain ⟨look, check⟩ := targetsChecked _ target
  have after := loopClause_after padInv inv src on step (StepOk.src (padSteps _ source))
  have index := sourceReg look after
  exact phaseIndexLanding check reached (phaseRspStep inv on pp allowed step) index.2

end ProvableZdr.Gate.Proof.Pid1Prov

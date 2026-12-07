import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransfer

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax Census.Prov WriteCensus

def encoderIndexPointer (pc : Nat) (base index : Reg) : Bool :=
  fixedPointerOperand pc && (pointerStoreAt pc).any fun p => match p.kind with
    | .regIdx b i scale d width => decide (b = base.fin ∧ i = index.fin ∧ scale = 0 ∧
        d.toNat ≤ 1 ∧ width ≤ 8) &&
        p.alternatives.any (fun a => a.caller.isNone && a.object == FixedObject.phaseLocals.objectBound)
    | _ => false

theorem encoderBufferLanding {h u base index} (check : encoderIndexPointer u.RIP.toNat base index = true)
    (reached : ReleasePC.reached u.RIP.toNat = true) (ptr : u.regValue base = 0x447bb0)
    (bound : (u.regValue index).toNat ≤ 0x81) : HoldsAt gateTable h u (ThreadContext.capture u) := by
  simp only [encoderIndexPointer, Bool.and_eq_true] at check
  obtain ⟨fixed, ptrs⟩ := check
  cases found : pointerStoreAt u.RIP.toNat with
  | none => simp [found] at ptrs
  | some site =>
    simp only [found, Option.any_some] at ptrs
    cases kind : site.kind <;> simp only [kind, Bool.and_eq_true, decide_eq_true_eq] at ptrs <;> try contradiction
    case regIdx b i scale d width =>
      obtain ⟨⟨rfl,rfl,rfl,disp,size⟩,alts⟩ := ptrs
      obtain ⟨alt,mem,good⟩ := List.any_eq_true.mp alts
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      obtain ⟨nocall,obj⟩ := good
      have none := Option.isNone_iff_eq_none.mp nocall
      have start : alt.object.start.At h Control.phaseSP := by rw [obj]; exact ⟨_,rfl,rfl⟩
      have room : Control.phaseSP + alt.object.capacity ≤ 2^64 := by rw [obj]; decide
      refine pointerLanding (ctx := ThreadContext.capture u) found mem (fixedPointerOperand_landing reached fixed)
        start room (b := (0x447bb0 : BitVec 64) + u.regValue index + d) (width := width) ?_ ?_ (by simp [none])
      · rw [kind]
        change some (u.regValue base + (u.regValue index <<< 0) + d,width) = _
        rw [ptr,BitVec.shiftLeft_zero]
      · rw [obj]
        change 0x4479d0 ≤ ((0x447bb0 : BitVec 64) + u.regValue index + d).toNat ∧
          ((0x447bb0 : BitVec 64) + u.regValue index + d).toNat + width ≤ 0x447fc8
        rw [BitVec.toNat_add,BitVec.toNat_add]
        change 0x4479d0 ≤ ((0x447bb0 + (u.regValue index).toNat) % 2^64 + d.toNat) % 2^64 ∧
          ((0x447bb0 + (u.regValue index).toNat) % 2^64 + d.toNat) % 2^64 + width ≤ 0x447fc8
        rw [Nat.mod_eq_of_lt (by omega : 0x447bb0 + (u.regValue index).toNat < 2^64),
          Nat.mod_eq_of_lt (by omega : 0x447bb0 + (u.regValue index).toNat + d.toNat < 2^64)]
        omega

end ProvableZdr.Gate.Proof.Pid1Prov

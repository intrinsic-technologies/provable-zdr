import P256.Proofs.Field.Subtract.Output
import P256.Proofs.Ecdh.FieldSubtract.Stores

set_option autoImplicit false
namespace P256.Proofs.Field.Subtract
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.SecretKeyFromBytes.Scalar
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem store_body_timed [Bindings] {s t u : RamState} {boundary : ReturnBoundary}
    (pre : BinaryFieldPre s boundary 0x113f20 24) (entry : Entry s t boundary)
    (ready : ReadyToStep u) (rip : u.RIP = 0x11403d)
    (frame : AgreesExcept (bodyComponents t) t u) :
    ∃ v, Advances boundary 4 u v ∧ ReadyToStep v ∧
      v.RIP = 0x11404c ∧ AgreesExcept [.mem (s.regValue .rdi) 32, .rip] u v ∧
      Nat256At v (s.regValue .rdi) (outputLimbs u).toNat := by
  have hd : (Operand.reg 7 : Operand 64).read u = s.regValue .rdi :=
    (frame.read (by simp [bodyComponents, bodyClobbers])).trans
      (entry.agrees.read (by simp [prologueComponents]))
  have code := programLoaded_codeIn (body_loaded
    (body_pre pre entry.agrees entry.rip entry.rsp) frame entry.loaded)
  have hp : StoreLimbsPre u := by
    refine ⟨rip, ?_, ?_⟩
    · intro i hi
      rw [hd]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      all_goals exact output_writable pre.toCalleePre (entry.agrees.trans frame) _ (by decide)
    · intro i hi offset len hc
      rw [hd]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      all_goals exact output_code_apart pre.toCalleePre _ (by decide) offset len hc
  obtain ⟨v, run, rv, _, hv⟩ := store_limbs_correct_timed boundary pre.outerBoundary u ready
    (programText_slice code 0x1403d storeLimbsBytes (by decide) storeLimbs_bytes) hp
  have fs := stores_frame hd hv
  have whole := (entry.agrees.trans frame).trans fs
  have represented := nat256At_readLimbs (s := v) (address := s.regValue .rdi) (by
    intro i hi
    exact whole.grow _ (Option.isSome_iff_exists.mpr
      (pre.outputAllocated _ (output_contains pre.toCalleePre hi))))
  have reads : readLimbs v (s.regValue .rdi) = outputLimbs u := by
    have ws := hv.writes
    simp only [storeLimbsEffect, Write.AllHold, hd] at ws
    change Limbs.mk _ _ _ _ = Limbs.mk _ _ _ _
    congr 1
    · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        (show memLoad v.external (s.regValue .rdi + 0) 64 = u.regValue .rsi from ws.1)
    · exact ws.2.1
    · exact ws.2.2.1
    · exact ws.2.2.2
  rw [reads] at represented
  exact ⟨v, run, rv, hv.rip, fs, represented⟩

end P256.Proofs.Field.Subtract

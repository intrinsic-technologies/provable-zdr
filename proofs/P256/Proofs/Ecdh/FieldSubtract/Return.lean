import P256.Proofs.Field.Subtract.Return
import P256.Proofs.Ecdh.FieldSubtract.Output
import P256.Proofs.Ecdh.FieldSubtract.Positions

set_option autoImplicit false
namespace P256.Proofs.Field.Subtract
open P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.SecretKeyFromBytes.Scalar
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem finish_body_timed [Bindings] {s t u : RamState} {boundary : ReturnBoundary}
    (pre : BinaryFieldPre s boundary 0x113f20 24) (entry : Entry s t boundary)
    (bodyRun : Advances boundary 83 t u)
    (ready : ReadyToStep u) (rip : u.RIP = 0x11403d)
    (frame : AgreesExcept (bodyComponents t) t u) :
    ∃ final, CalleeResult s final boundary 32 24 ∧
      Nat256At final (s.regValue .rdi) (outputLimbs u).toNat ∧ Advances boundary 94 s final ∧
      ∃ p z, Advances boundary 91 s p ∧ stackPtr p = stackPtr s - 16 ∧
        Advances boundary 93 s z ∧ stackPtr z = stackPtr s ∧ stackTop z = (returnBoundary s).rip := by
  obtain ⟨v, storeRun, storeReady, storeRip, stores, output⟩ :=
    store_body_timed pre entry ready rip frame
  have work := Return.work_frame pre entry frame stores
  have wholeFrame := Return.whole_frame pre entry work
  have wholeAgrees := (entry.agrees.trans frame).trans stores
  obtain ⟨saved, saved14, returnSlot⟩ := Return.saved_slots pre entry work
  have stage : Return.EpiloguePre s v
      (prologueComponents s ++ bodyComponents t ++ [.mem (s.regValue .rdi) 32, .rip]) := by
    refine ⟨storeReady, ScalarFrame.loaded_of_frame pre.toCalleePre wholeFrame,
      storeRip, ?_, saved, saved14, returnSlot, wholeAgrees⟩
    exact (stores.read (n := 64) (r := 4) (by simp)).trans
      ((frame.read (n := 64) (r := 4)
        (by simp [bodyComponents, bodyClobbers])).trans entry.rsp)
  obtain ⟨final, result⟩ := Return.epilogue_correct pre.toCalleePre stage
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        simp [prologueComponents, bodyComponents, bodyClobbers])
    (by simp [prologueComponents, bodyComponents, bodyClobbers])
    (by simp [prologueComponents, bodyComponents, bodyClobbers])
    (by simp [prologueComponents, bodyComponents, bodyClobbers])
  obtain ⟨p,z,first,sp1,three,sp3,word⟩ := Return.epiloguePositions pre.toCalleePre stage
  have lead := (entry.execution.trans bodyRun).trans storeRun
  refine ⟨final, ?_, ?_, lead.trans result.execution, p,z,lead.trans first,sp1,lead.trans three,sp3,word⟩
  · refine ⟨⟨94,
      ((entry.execution.trans bodyRun).trans storeRun).trans result.execution⟩,
      result.rip, result.rsp, result.bindingsSupported, result.machine,
      result.calleeSaved, result.directionFlag, result.mxcsr, result.fp87,
      ?_, result.loaded, (wholeAgrees.trans result.agrees).grow⟩
    intro a ha
    rw [result.external]
    exact wholeFrame a ha
  · exact ⟨output.1, fun i hi => by rw [result.external]; exact output.2 i hi⟩

end P256.Proofs.Field.Subtract

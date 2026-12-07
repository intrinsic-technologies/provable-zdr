import AesGcm.Proofs.Machine.CTR.BatchInput
import AesGcm.Proofs.Machine.Runtime.Preservation
import AesGcm.Proofs.Machine.LIR
import AesGcm.Proofs.Machine.Runtime.Tactics

namespace AesGcm.Proofs.Machine.CTR
open Prelude X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift AesGcm.CFG.Refine _root_.X86Proofs
open AesGcm.Proofs.Machine.Runtime

set_option maxHeartbeats 400000 in
theorem batch_begin (use256 : Bool) (code : CodeMap)
    (hcode : ∀ x ∈ LIR.fnCode, x ∈ code)
    (args : Values Value Reg.count) (mem : Ram) (sp destination : BitVec 64)
    (hTypes : GPRsTyped args) (hsp : args[4].get 64 = sp)
    (hdst : args[2].get 64 = destination)
    (hStack : Writable code mem (sp + 216) 16) :
    ∃ next : LIR.lifted.Location,
      LIR.program.runBlock (dialect code)
        ⟨(if use256 then .l1085da else .l10714a), args, mem⟩ = .jump next ∧
      next.label = (if use256 then .l108e98 else .l107a08) ∧
      next.store = memStore (memStore mem (sp + 224) (0#64)) (sp + 216) destination ∧
      (∀ r : Fin 53, r.val ∈ [2,3,4,5,9,12,13,14,15,22,39,50,51] →
        next.arguments[r] = args[r]) ∧
      GPRsTyped next.arguments ∧
      RamWriteFrame mem next.store [span (sp + 216) 16] := by
  have hStackRead := hStack.readable
  have hStackLow := hStackRead.low
  runtime_context [hsp, hdst]
  have hRange {m : Ram} {a : BitVec 64} {n : Nat}
      (h : Writable code m a n) : RangeApart a n
        (if use256 then 0x300085da else 0x3000714a) 25 := by
    cases use256
    · exact (storeOk_of_codeRange h (fun x hx ↦ hcode x (LIR.code_l10714a x hx))).apart
    · exact (storeOk_of_codeRange h (fun x hx ↦ hcode x (LIR.code_l1085da x hx))).apart
  cases use256
  all_goals
    have hhelperApart := @hRange
    simp only [Bool.false_eq_true, ↓reduceIte] at hhelperApart
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left
    · first
      | change LIR.program.runBlock (dialect code) ⟨.l10714a, args, mem⟩ = _
      | change LIR.program.runBlock (dialect code) ⟨.l1085da, args, mem⟩ = _
      aes_cfg_eval [LIR.program, hsp, hdst]
      runtime_guards transfer
      rfl
    · rfl
    · rfl
    · rintro ⟨r, hr⟩ hin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · runtime_typed
    · runtime_finish [span]

end AesGcm.Proofs.Machine.CTR

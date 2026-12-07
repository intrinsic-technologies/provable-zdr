import AesGcm.Proofs.Machine.LIR.Fn1034a0.Frame
import AesGcm.Proofs.Machine.LIR.Program
import AesGcm.Proofs.Machine.Runtime.Tactics

namespace AesGcm.Proofs.Machine.Tag

open Prelude X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift AesGcm.CFG.Refine _root_.X86Proofs
open AesGcm.Proofs.Machine.Runtime

def finalizeRam (mem : Ram) (dst src : BitVec 64) : Ram :=
  memStore (memStore mem (dst + 8) (memLoad mem (src + 24) 64)) dst
    (memLoad mem (src + 16) 64)

theorem finalize_runBlock (code : CodeMap) (hcode : ∀ x ∈ LIR.fnCode, x ∈ code)
    (args : Values Value Reg.count) (mem : Ram)
    (hr : Readable mem (args[6].get 64 + 16) 16)
    (hw : Writable code mem (args[7].get 64) 16)
    (hret : LoadOk (finalizeRam mem (args[7].get 64) (args[6].get 64)) (args[4].get 64) 8 ∧
      (memLoad (finalizeRam mem (args[7].get 64) (args[6].get 64))
        (args[4].get 64) 64).toNat < 2^32) :
    ∃ output,
      LIR.program.runBlock (dialect code) ⟨.l1034a0, args, mem⟩ = .returned output ∧
      output.store = finalizeRam mem (args[7].get 64) (args[6].get 64) ∧
      output.tag = some ⟨64, memLoad output.store (args[4].get 64) 64⟩ ∧
      output.values[4] = ⟨64, args[4].get 64 + 8⟩ ∧
      (∀ r : Fin 53, r.val ∈ [3, 5, 12, 13, 14, 15, 22, 39, 50, 51] →
        output.values[r] = args[r]) ∧
      (GPRsTyped args → GPRsTyped output.values) := by
  rcases hret with ⟨hretRead, hretLow⟩
  have hhelperApart {m : Ram} {a : BitVec 64} {n : Nat}
      (h : Writable code m a n) : RangeApart a n 0x300034a0 19 :=
    (storeOk_of_codeRange h (fun x hx => hcode x (LIR.code_l1034a0 x hx))).apart
  refine ⟨?_, ?exec, ?_, ?_, ?_, ?_, ?_⟩
  case exec =>
    aes_cfg_eval []
    simp only [finalizeRam, BitVec.ofNat_eq_ofNat] at hretRead hretLow
    simp only [BitVec.ofNat_eq_ofNat, hretRead, hretLow]
    runtime_guards returned
    rfl
  · rfl
  · rfl
  · rfl
  · rintro ⟨r, hr⟩ hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro hTypes
    runtime_typed

theorem finalizeRam_frame (mem : Ram) (dst src : BitVec 64)
    (hw : Readable mem dst 16) :
    RamWriteFrame mem (finalizeRam mem dst src) [span dst 16] := by
  have hlow := hw.low
  unfold finalizeRam
  runtime_finish [span]

theorem finalizeRam_words (mem : Ram) (dst src : BitVec 64)
    (hw : Readable mem dst 16) :
    memLoad (finalizeRam mem dst src) dst 64 = memLoad mem (src + 16) 64 ∧
    memLoad (finalizeRam mem dst src) (dst + 8) 64 = memLoad mem (src + 24) 64 := by
  have hlow := hw.low
  unfold finalizeRam
  constructor <;> runtime_finish []


end AesGcm.Proofs.Machine.Tag

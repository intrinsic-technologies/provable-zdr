import P256.Proofs.Common.Memory.LoadByte
import P256.Proofs.Field.Inverse.SafeGcd.Core.Input.Memory
import P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution.Output

set_option autoImplicit false

namespace P256.Proofs.Field.Inverse.SafeGcd.Core.Output

open Input

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
  X86Proofs.Refine X86Proofs.PreVMRefine Prelude P256.Proofs.Program P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.SecretKeyFromBytes.Scalar

theorem byte_at {mem : Ram} {address : BitVec 64} {byte : UInt8}
    (hr : Refine.Readable mem address 33)
    (hv : memLoad mem (address + 32) 8 = byte.toBitVec) :
    mem[address + 32]? = some byte := by
  have hp := hr.present 32 (by decide)
  change (mem[address + 32]?).isSome at hp
  cases hb : mem[address + 32]? with
  | none => simp only [hb, Option.isSome_none, Bool.false_eq_true] at hp
  | some b =>
    have he : b = byte := UInt8.toBitVec_inj.mp
      ((P256.Proofs.Common.Memory.memLoad8_of_byte hb).symm.trans hv)
    exact congrArg some he

variable [bindings : Bindings] {s t : RamState} {boundary : ReturnBoundary}

theorem result_of_post (pre : SafeGcdPre s boundary)
    (run : ∃ fuel, Advances boundary fuel s t) (ready : EntryReady Machine.fnCode t)
    (post : Machine.Core.Post (activation s) [outputRegion (activation s)] t)
    (mxcsr : t.MXCSR = s.MXCSR) (fcw : t.FP87_Control = s.FP87_Control) :
    CalleeResult s t boundary 40 704 := by
  have frame : MemoryWriteFrame s t #v[registerRegion s .rdi 40, Stack.region s 704] := by
    apply PreVMRefine.RamWriteFrame.memoryWriteFrame post.frame
    intro a ha r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · intro hc
      apply ha (Stack.region s 704) (by simp)
      have hlow := stack_sub_toNat pre.stack (offset  := 704) (by decide)
      change (stackPtr s - 704).toNat = (stackPtr s).toNat-704 at hlow
      change (stackPtr s - 704).toNat ≤ a ∧
        a < (stackPtr s - 704).toNat + ((stackPtr s).toNat - (stackPtr s - 704).toNat) at hc
      change (stackPtr s).toNat-704 ≤ a ∧
        a < (stackPtr s).toNat-704+((stackPtr s).toNat+8-((stackPtr s).toNat-704))
      rw [hlow] at hc
      omega
    · intro hc
      apply ha (registerRegion s .rdi 40) (by simp)
      change (s.regValue .rdi).toNat ≤ a ∧ a < (s.regValue .rdi).toNat + 40
      change (s.regValue .rdi).toNat ≤ a ∧ a < (s.regValue .rdi).toNat + 33 at hc
      omega
  refine ⟨run, post.rip, Value.eq_bits post.rsp,
    ⟨ready.ready.ram.smrr, ready.ready.ram.memoryType, pre.bindingsSupported.stringStride,
      ready.ready.features.lzcnt⟩,
    ready.ready.supported ready.sse, ?_, post.df, mxcsr, fcw, frame, ?_, post.frame.present⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Value.eq_bits (post.preserved 3 (by decide))
    · exact Value.eq_bits (post.preserved 5 (by decide))
    · exact Value.eq_bits (post.preserved 12 (by decide))
    · exact Value.eq_bits (post.preserved 13 (by decide))
    · exact Value.eq_bits (post.preserved 14 (by decide))
    · exact Value.eq_bits (post.preserved 15 (by decide))
  · intro a byte hb
    rw [frame a]
    · exact pre.loaded a byte hb
    · intro region hr hc
      exact pre.avoids region (by simpa using hr) a hc (.inl ⟨byte, hb⟩)

end P256.Proofs.Field.Inverse.SafeGcd.Core.Output

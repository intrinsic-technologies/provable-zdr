import P256.Proofs.Common.Memory.Fill.Stos.Spec
import X86Proofs.Instructions.Stos.Operation

set_option autoImplicit false

namespace P256.Proofs.Common.Memory.Fill.Stos

open X86Proofs X86 X86.Machine X86.UserProcess X86.Helpers

private theorem store_string_operation_raw [Bindings] (t : RamState) (h : DataReady t)
    (hmode : In64BitMode t) (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (ctx : Instruction_Context) (hes : t.ES = {userStackSegment with is_stack := some false})
    (hdf : DirectionFlagClear t.RFLAGS) (hlow : (rdi.read t).toNat + n / 8 ≤ 2^32)
    (hmem : ∀ i < n / 8, (t.external[rdi.read t + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.Operations.STORE_STRING 64 n ctx).run t = (.ok (), X86Proofs.stosSpec n t) := by
  have hwrite : (Logical_Mem_Write (size := n) (nullDataSegment t.ES) (rdi.read t)
      ((Operand.reg 0 : Operand n).read t) .Normal_Alignment false false .Memory_Type_Unknown
      false).run t = (.ok (), (Operand.mem (rdi.read t) : Operand n).write (dataAccess t "store")
        ((Operand.reg 0 : Operand n).read t)) := by
    rw [hes]
    exact logicalMemWrite_run t h false (rdi.read t) n hn _ hlow hmem
  unfold X86.Instructions.Operations.STORE_STRING
  have hn64 : (n : Int) ≤ 64 := by rcases hn with rfl | rfl | rfl | rfl <;> decide
  simp only [bitSliceGet_zero (N := (n : Int)) (by omega) hn64, Int.toNat_natCast,
    bitSlice_get_bits_self]
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind]
    refine (specM_bind_run _ _ (rax_run _)).trans ?_
    refine (specM_bind_run _ _ hmode).trans ?_
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (get_run t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ hwrite).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (directionFlag_run _ ?_)).trans ?_
    · exact hdf
    simp only [beq_self_eq_true, ↓reduceIte]
    refine (specM_bind_run _ _ (rdi_run _)).trans ?_
    refine (specM_bind_run _ _ (addInt64_run _ _ _)).trans ?_
    refine (writeRDI64_run _ _).trans ?_
    simp only [X86Proofs.stosSpec, Operand.read_reg_write_mem, Operand.read_reg_dataAccess]
    rfl

theorem stos_operation [Bindings] (t : RamState) (h : DataReady t) (hmode : In64BitMode t)
    (bytes : Nat) (hbytes : bytes = 1 ∨ bytes = 8) (ctx : Instruction_Context)
    (hes : t.ES = {userStackSegment with is_stack := some false})
    (hdf : DirectionFlagClear t.RFLAGS)
    (hdst : (rdi.read t).toNat + bytes ≤ 2^32)
    (_hdstPage : (rdi.read t).toNat % 4096 + bytes ≤ 4096)
    (hdstMem : ∀ i < bytes, (t.external[rdi.read t + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.Operations.STORE_STRING 64 (8 * bytes) ctx).run t =
      (.ok (), stosSpec bytes t) := by
  have hn : 8 * bytes = 8 ∨ 8 * bytes = 16 ∨ 8 * bytes = 32 ∨ 8 * bytes = 64 := by
    rcases hbytes with rfl | rfl <;> simp
  have hdiv : 8 * bytes / 8 = bytes := by omega
  have store := store_string_operation_raw t h hmode (8 * bytes) hn ctx hes hdf
    (by simpa only [hdiv] using hdst) (by simpa only [hdiv] using hdstMem)
  rcases hbytes with rfl | rfl <;> exact store

end P256.Proofs.Common.Memory.Fill.Stos

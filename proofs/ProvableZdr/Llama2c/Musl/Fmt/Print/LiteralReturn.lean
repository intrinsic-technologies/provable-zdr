import ProvableZdr.Llama2c.Musl.Fmt.Print.LiteralWriter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

theorem LiteralChild.returnPC {v m B p f n l d} (h : LiteralChild v m B p f n l d)
    (wr : Writable code m (B-8#64) 8) : d.ret=literalPC := by
  change memLoad d.mem d.rsp 64 = _
  rw [h.memory,h.stack]
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _
    ((KeptBytes.store m (B+136#64) (u32 n)).writable wr)

theorem literalResume {d : Call} {o : CFG.Output Value KernelData Reg.count} (ret : d.Returns o)
    (pc : d.ret=literalPC) (s : List (Frame KernelData)) :
    Thread.ret image (literalFrame::s) o = .next (coreAt 19 Fn.printf_core.b19 o.values o.store s) := by
  have tag := ret.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  unfold literalFrame
  rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookupCore]; rfl

/-- The writer's return value is unused here. The spilled count is
reloaded from the caller's frame before testing the literal length. -/
theorem literalReload {v m B n} (bp : v[5].get 64 = B+320#64)
    (rd : Readable m (B+136#64) 4) (count : memLoad m (B+136#64) 32 = u32 n)
    (fits : n ≤ intMax) :
    Walk (16+0) (block 19 Fn.printf_core.b19 v m) 12 Fn.printf_core.b12
      (fun w m' => LoopRegs v w ∧ m'=m ∧ w[8].get 64=u64 n ∧ w[9].get 64=0x7fffffff#64 ∧
        w[3]=v[3] ∧ w[12]=v[12] ∧ w[15]=v[15]) := by
  emit_step Fn.printf_core.b19_eval [bp,rd,count,widenCount fits]
  exact Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A nonempty literal advances to the saved delimiter cursor. The next
iteration adds its length and reexamines the cursor. -/
theorem literalAdvance {v m l} (len : v[12].get 64 = u64 l) (positive : 0<l) (fits : l ≤ intMax) :
    Walk (16+(16+0)) (block 12 Fn.printf_core.b12 v m) 14 Fn.printf_core.b14
      (fun w m' => LoopRegs v w ∧ m'=m ∧ w[8]=v[8] ∧ w[15]=v[15] ∧ word w 14=word v 3) := by
  have nz : (u64 l).setWidth 32 ≠ 0#32 := by
    rw [narrowCount]
    intro z
    have h := congrArg BitVec.toNat z
    change l % 2^32 = 0 at h
    change l ≤ 2147483647 at fits
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  emit_step Fn.printf_core.b12_eval [len,nz]
  emit_step Fn.printf_core.b13_eval []
  exact Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

/-- A zero-length literal starts the directive at the same cursor. -/
theorem literalDirective {v m} (empty : v[12].get 64 = 0#64) :
    Walk (16+0) (block 12 Fn.printf_core.b12 v m) 20 Fn.printf_core.b20
      (fun w m' => LoopRegs v w ∧ m'=m ∧ w[8]=v[8] ∧ w[3]=v[3] ∧ w[12]=v[12] ∧ w[15]=v[15]) := by
  emit_step Fn.printf_core.b12_eval [empty]
  exact Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

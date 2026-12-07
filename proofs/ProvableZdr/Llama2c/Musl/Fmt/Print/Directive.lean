import ProvableZdr.Llama2c.Musl.Fmt.Print.DryDirective
import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitHead

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

abbrev directiveMem (m : KernelData) (B : BitVec 64) :=
  memStore (memStore (memStore m (B+112#64) 0xffffffff#32) (B+96#64) 0#32) (B+136#64) 0xffffffff#32

structure ParserRegs (v w : Regs) (p : BitVec 64) : Prop where
  loop : LoopRegs v w
  cursor : word w 3=p
  count : w[8]=v[8]
  length : w[12]=v[12]
  bare : word w 10=0
  width : word w 11=0
  flags : word w 13=0

set_option maxHeartbeats 1500000 in
/-- The emitting pass traverses the ordinary flags, width and precision
tests for both release letters. The three parser stores are explicit. -/
theorem directiveStart {v m B p} (k : ArgKind) (fr : Region m B 336)
    (bp : v[5].get 64=B+320#64) (bx : v[3].get 64=p) (empty : v[12].get 64=0)
    (rd : Readable m (p+1#64) 1) (ch : memLoad m (p+1#64) 8=BitVec.ofNat 8 k.char) :
    Walk (16+(16+(16+(16+(16+(16+(16+(16+(16+(16+0)))))))))) (block 20 Fn.printf_core.b20 v m) 89 Fn.printf_core.b89
      (fun w m' => ParserRegs v w (p+1) ∧ m'=directiveMem m B) := by
  cases k <;> (
    dsimp only [ArgKind.char] at ch
    emit_step Fn.printf_core.b20_eval [bx,rd,ch]
    emit_step Fn.printf_core.b22_eval [bp,fr.wrL]
    emit_step Fn.printf_core.b23_eval []
    emit_step Fn.printf_core.b26_eval []
    emit_step Fn.printf_core.b55_eval [empty]
    emit_step Fn.printf_core.b48_eval []
    emit_step Fn.printf_core.b56_eval []
    emit_step Fn.printf_core.b57_eval []
    emit_step Fn.printf_core.b84_eval [bp,empty,fr.wrL]
    emit_step Fn.printf_core.b85_eval []
    refine Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,?_,rfl,rfl,rfl,?_,rfl⟩,rfl⟩
    · change v[3].get 64+1=p+1; rw [bx]
    · rfl)

end ProvableZdr.Llama2c.Musl.Fmt.Print

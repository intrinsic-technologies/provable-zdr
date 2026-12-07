import ProvableZdr.Llama2c.Musl.Fmt.Print.Directive

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

private theorem stateAddress : place_printf_core.pc Fn.printf_core.code 294 = 0x409818#64 := by decide +kernel
private theorem stateRelative : place_printf_core.rel32 Fn.printf_core.code 2 = 0xa3e1#32 := by decide +kernel

/-- The state byte gives the real pop_arg tag. The nonnull saved FILE
selects block 107 for both argument kinds. -/
theorem directiveState {v m B p} (k : ArgKind) (fr : Region m B 336)
    (bp : v[5].get 64=B+320#64) (ptr : word v 3=p) (bare : v[10].get 64=0#64)
    (width : word v 11=0) (flags : word v 13=0) (rd : Readable m p 1)
    (ch : memLoad m p 8 = BitVec.ofNat 8 k.char) (argpos : memLoad m (B+112#64) 32 = 0xffffffff#32)
    (tableRead : Readable m (stateWord k).addr 1) (tableVal : memLoad m (stateWord k).addr 8=BitVec.ofNat 8 k.code)
    (file : memLoad m (B+144#64) 64 ≠ 0#64) :
    Walk (16+(16+(16+(16+(16+(16+0)))))) (block 89 Fn.printf_core.b89 v m) 107 Fn.printf_core.b107
      (fun w m' => ParserRegs v w (p+1) ∧ m'=m ∧ word w 0=0 ∧ word w 6=BitVec.ofNat 64 k.code) := by
  unfold word at ptr
  cases k <;> (
    dsimp only [stateWord,ArgKind.char,ArgKind.code] at ch tableRead tableVal
    simp only [Nat.reduceSub,BitVec.reduceAdd] at tableRead tableVal
    emit_step Fn.printf_core.b89_eval [ptr,rd,ch]
    emit_step Fn.printf_core.b90_eval [bare,stateAddress,stateRelative,tableRead,tableVal,BitVec.zero_add]
    emit_step Fn.printf_core.b91_eval []
    emit_step Fn.printf_core.b92_eval []
    emit_step Fn.printf_core.b93_eval [bp,fr.rdL,argpos]
    emit_step Fn.printf_core.b106_eval [bp,fr.rdL,file]
    exact Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,congrArg (·+1#64) ptr,rfl,rfl,bare,width,flags⟩,rfl,rfl,rfl⟩)

end ProvableZdr.Llama2c.Musl.Fmt.Print

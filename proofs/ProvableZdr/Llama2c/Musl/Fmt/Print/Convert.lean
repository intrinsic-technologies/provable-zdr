import ProvableZdr.Llama2c.Musl.Fmt.Print.Dispatch
import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitHead
import ProvableZdr.Llama2c.Img.Evals268
import ProvableZdr.Llama2c.Img.Evals270

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

abbrev letterStore (m : KernelData) (B : BitVec 64) (k : ArgKind) :=
  memStore m (B+112#64) (u32 k.char)

/-- From the pop_arg continuation, a clear error flag and a bare conversion
select the standard dispatch. The character is reread from the format and
saved as a four-byte local before the table lookup. -/
theorem convertReady {m v B p f} (k : ArgKind) (fr : Region m B 336)
    (bp : v[5].get 64=B+320#64) (cursor : v[3].get 64=p+1#64)
    (file : memLoad m (B+144#64) 64=f) (rd : Readable m f 1) (clear : memLoad m f 8 &&& 32#8 = 0)
    (chRd : Readable m p 1) (ch : memLoad m p 8=BitVec.ofNat 8 k.char)
    (bare : v[10].get 64=0#64) (flags : v[13].get 64=0#64) :
    Walk (16+(16+(16+(16+0)))) (block 108 Fn.printf_core.b108 v m) 100 Fn.printf_core.b100
      (fun w m' => m'=letterStore m B k ∧ LoopRegs v w ∧ w[3]=v[3] ∧ w[8]=v[8] ∧
        w[10]=v[10] ∧ w[11]=v[11] ∧ w[12]=v[12] ∧ word w 13=0 ∧ word w 2=u64 (k.char-65)) := by
  cases k <;> (
    dsimp only [ArgKind.char] at ch ⊢
    emit_step Fn.printf_core.b108_eval [bp,fr.rdL]
    emit_step Fn.printf_core.b96_eval [bp,fr.rdL,file,rd,clear]
    emit_step Fn.printf_core.b97_eval [cursor,BitVec.add_sub_cancel,chRd,ch,bare,bp,fr.wrL]
    emit_step Fn.printf_core.b99_eval [bp,flags,fr.rdL,fr.hitL]
    exact Walk.here ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)

end ProvableZdr.Llama2c.Musl.Fmt.Print

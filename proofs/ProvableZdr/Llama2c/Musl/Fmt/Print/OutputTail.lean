import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputCalls
import ProvableZdr.Llama2c.Img.Evals327

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

structure TailRegs (v w : Regs) : Prop where
  loop : LoopRegs v w
  cursor : w[3]=v[3]
  flags : w[13]=v[13]
  payload : w[14]=v[14]
  total : w[15]=v[15]

/-- After the sign write the common formatter reloads the payload length,
zero width and accumulated count, then checks the minimum digit precision. -/
theorem prefixReload {v m B n l} (fr : Region m B 336) (bp : v[5].get 64=B+320#64)
    (length : memLoad m (B+128#64) 64=u64 l) (width : memLoad m (B+96#64) 32=0#32)
    (count : memLoad m (B+56#64) 32=u32 n) (fit : n≤intMax) (flags : v[13].get 64=0#64) :
    Walk (16+(16+0)) (block 539 Fn.printf_core.b539 v m) 544 Fn.printf_core.b544
      (fun w m' => TailRegs v w ∧ m'=m ∧ w[8].get 64=u64 n ∧ w[10].get 64=u64 l ∧ w[11].get 64=0) := by
  emit_step Fn.printf_core.b539_eval [bp,fr.rdL,length,count,width,widenCount fit]
  emit_step Fn.printf_core.b540_eval [bp,fr.rdL,flags]
  exact Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

/-- Strings and nonzero integers have no precision padding. The integer-zero
case has a one-byte precision and an empty digit span. -/
theorem paddingChoice {v m B l} (fr : Region m B 336) (bp : v[5].get 64=B+320#64)
    (length : v[10].get 64=u64 l) (pad : Bool) (zero : pad=true → l=0)
    (precision : memLoad m (B+136#64) 32 = if pad then 1#32 else u32 l) :
    Walk (16+0) (block 544 Fn.printf_core.b544 v m) (if pad then 545 else 547)
      (if pad then Fn.printf_core.b545 else Fn.printf_core.b547)
      (fun w m' => TailRegs v w ∧ m'=m ∧ w[8]=v[8] ∧ w[10]=v[10] ∧ w[11]=v[11] ∧
        w[1].get 64=(u32 l).setWidth 64) := by
  cases pad with
  | false =>
    change memLoad m (B+136#64) 32=u32 l at precision
    have le : (u32 l).toInt ≤ (u32 l).toInt := Int.le_refl _
    emit_step Fn.printf_core.b544_eval [bp,fr.rdL,length,precision,narrowCount,le,Int.lt_irrefl]
    exact Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  | true =>
    specialize zero rfl; subst l
    change memLoad m (B+136#64) 32=1#32 at precision
    emit_step Fn.printf_core.b544_eval [bp,fr.rdL,length,precision,Int.reduceLT]
    exact Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem payloadReady {v m B f} (fr : Region m B 336) (bp : v[5].get 64=B+320#64)
    (file : memLoad m (B+144#64) 64=f) (rd : Readable m f 1) (clear : memLoad m f 8 &&& 32#8=0#8) :
    Walk (16+0) (block 547 Fn.printf_core.b547 v m) 552 Fn.printf_core.b552
      (fun w m' => TailRegs v w ∧ m'=m ∧ w[8]=v[8] ∧ w[10]=v[10]) := by
  emit_step Fn.printf_core.b547_eval [bp,fr.rdL,file,rd,clear]
  exact Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

/-- The final payload call returns to block 553. The formatter restores its
count and uses the saved cursor and segment length for the next iteration. -/
theorem payloadReturn {v m B n} (fr : Region m B 336) (bp : v[5].get 64=B+320#64)
    (count : memLoad m (B+136#64) 32=u32 n) (fit : n≤intMax) (flags : v[13].get 64=0#64) :
    Walk (16+(16+(16+0))) (block 553 Fn.printf_core.b553 v m) 14 Fn.printf_core.b14
      (fun w m' => LoopRegs v w ∧ m'=m ∧ w[8].get 64=u64 n ∧ w[15]=v[15] ∧ word w 14=word v 3) := by
  emit_step Fn.printf_core.b553_eval [bp,fr.rdL,count,widenCount fit]
  emit_step Fn.printf_core.b548_eval [flags]
  emit_step Fn.printf_core.b13_eval []
  exact Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

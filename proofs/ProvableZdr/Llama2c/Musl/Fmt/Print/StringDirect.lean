import ProvableZdr.Llama2c.Musl.Stdio.FwritexDirect
import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriterTail
import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteResult

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

open Stdio Stdio.Fwritex

/-- The overflow branch enters the string callback by a tail jump. -/
theorem stringDirectRoute {c : Call} (e : Entry c) (ret : c.Returnable)
    (allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false)
    (overflow : (field (setup c) (fp c) 32 64-writePos c (setup c)).toNat<(count c).toNat)
    (target : field (setup c) (fp c) 72 64=snWritePC) (s : List (Frame KernelData)) :
    ∃ t inner, Thread.enterFn image "__fwritex" c.args c.mem s=some t ∧ TailChild c inner (setup c) ∧
      StepsLe image 55 t (snAt 0 Fn.sn_write.b0 inner.args inner.mem s) := by
  obtain ⟨t,v,start,front,regs,rax⟩ := setupEntry e allowed s
  have file := WriteRequest.fileAccessOfSpace e.file (setupFrame c).space
  obtain ⟨w,test,wr,_⟩ := choose regs file s
  rw [rax,ite_eq_left overflow] at test
  obtain ⟨inner,child,go⟩ := snTail wr (e.exitSetup ret) file target s
  have enter : Thread.enterFn image "sn_write" inner.args inner.mem s=some (snAt 0 Fn.sn_write.b0 inner.args inner.mem s) := by
    rw [Thread.enterFn_of_func lookupSnWrite]; rfl
  rw [enter] at go
  exact ⟨t,inner,start,child,((front.trans (StepsLe.blockAt Fwritex.lookup test (by decide : max 1 (Fn.__fwritex.counts 1).length≤4))).trans
    (StepsLe.blockAt Fwritex.lookup go (by decide : max 1 (Fn.__fwritex.counts 10).length≤10))).mono (by decide)⟩

/-- A full buffer drains its pending bytes followed by the new span,
using the original return address of __fwritex. -/
theorem stringDirectWithin {c : Call} {S co b d q space} (e : Entry c) (ret : c.Returnable)
    (allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false)
    (overflow : (field (setup c) (fp c) 32 64-writePos c (setup c)).toNat<(count c).toNat)
    (target : field (setup c) (fp c) 72 64=snWritePC)
    (room : ∀ inner, TailChild c inner (setup c) → SnInput inner S co b d q space) :
    ∃ t o, Thread.enterFn image "__fwritex" c.args c.mem []=some t ∧
      ExecWithin image (55+(Memcpy.bound q+36+(Memcpy.bound (count c).toNat+20)+12)) t o ∧
      c.Returns o ∧ word o.values 0=count c ∧ o.values[22]=c.args[22] ∧
      ∃ inner, TailChild c inner (setup c) ∧ SnResult inner S co b d q space o := by
  obtain ⟨t,inner,start,child,run⟩ := stringDirectRoute e ret allowed overflow target []
  obtain ⟨o,end_,h⟩ := snWriteWithin (room inner child)
  have cap : snCount inner=(count c).toNat := congrArg BitVec.toNat child.count
  rw [cap] at end_
  exact ⟨t,o,start,run.exec end_,child.returned (e.exitSetup ret) h.abi,h.count.trans child.count,h.df.trans child.df,inner,child,h⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

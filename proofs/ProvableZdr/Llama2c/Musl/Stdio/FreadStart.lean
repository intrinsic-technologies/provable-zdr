import ProvableZdr.Llama2c.Musl.Stdio.FreadPartial
import ProvableZdr.Llama2c.Musl.Stdio.Direction

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The same prefix contract handles both a completely empty FILE and a
partially buffered item. An empty window takes no memcpy or rpos store. -/
theorem startLoop {c} (e : Entry c) (ret : c.Returnable) (g : Layout c c.mem) (df : c.args[22].get 1=0)
    (s : List (Frame KernelData)) :
    ∃ t v m, Thread.enterFn image "fread" c.args c.mem s=some t ∧
      StepsLe image (44+Memcpy.bound (takeCount c).toNat) t (block 10 Fn.fread.b10 v m s) ∧
      Loop c v (takeCount c) ∧ Buffered c m := by
  by_cases empty : first c=last c
  · have count : takeCount c=0 := by
      apply BitVec.eq_of_toNat_eq; rw [takeCount,clipped_length,empty,BitVec.sub_self]; rfl
    obtain ⟨t,v,start,initial,regs⟩ := enter c e s
    obtain ⟨w,step,window⟩ := inspect e regs s
    rw [ite_eq_left empty] at step
    have before := initialFrame c
    have mark := markFrame c
    have suffix : KeptBytes (marked c) (marked c) (regions c (copyRegions++[.pos])) := KeptBytes.refl ..
    have whole : KeptBytes c.mem (marked c) (regions c bufferWrites) := before.trans suffix
    have pushes := Fgets.pushed_frame c
    have flagStore : KeptBytes (Fgets.pushed c) (prepared c) (regions c [.flag]) := KeptBytes.store _ _ _
    have after : KeptBytes (Fgets.pushed c) (marked c) (regions c [.flag,.mode]) := flagStore.trans mark
    refine ⟨t,w,marked c,start,(initial.trans (StepsLe.blockAt lookup step (by decide : max 1 (Fn.fread.counts 2).length≤9))).mono (by omega),
      ?_,whole,?_,g.load before .endPos 64 rfl (by decide),?_,?_,?_⟩
    · rw [count]
      exact ⟨window.file,window.sp,by rw [window.dest]; bv_omega,by rw [window.remaining]; bv_omega,window.items,window.width,window.total,window.df,window.ctrl⟩
    · rw [count,show first c+0=first c by bv_omega]; exact g.load before .pos 64 rfl (by decide)
    · apply ((g.move (prepFrame c)).load (W:=[.mode]) mark .flag 32 rfl (by decide)).trans
      exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (pushes.writable e.flagWrite)
    · exact (g.move pushes).exit after (pushedExit e ret) (by intro i; simp)
    · rw [count]; intro i hi; contradiction
  · obtain ⟨t,v,k,start,path,loop,buffer⟩ := bufferedPrefix e ret g df empty
    have ext := Direction.prefixUnder path s
    rw [Thread.enterFn_stack_eq start] at ext
    refine ⟨_,v,k,?_,ext,loop,buffer⟩
    rw [Thread.enterFn_stack (stack:=[]) s,start]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fread

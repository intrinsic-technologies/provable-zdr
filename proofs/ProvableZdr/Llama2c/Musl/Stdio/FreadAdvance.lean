import ProvableZdr.Llama2c.Musl.Stdio.FreadLayout

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev outMem (c : Call) (k : KernelData) := memStore k (fp c+8) (first c+takeCount c)
abbrev bufferWrites := initialRegions ++ copyRegions ++ [.pos]

structure Loop (c : Call) (v : Regs) (n : Ptr) : Prop where
  file : word v 5 = fp c
  sp : word v 4 = c.rsp-72
  dest : word v 12 = dst c+n
  remaining : word v 3 = size c-n
  items : word v 13 = 1
  width : word v 14 = size c
  total : word v 15 = size c
  df : v[22] = c.args[22]
  ctrl : savedControls v = savedControls c.args

structure Buffered (c : Call) (k : KernelData) : Prop where
  frame : KeptBytes c.mem k (regions c bufferWrites)
  pos : field k (fp c) 8 64 = first c+takeCount c
  end_ : field k (fp c) 16 64 = last c
  unlocked : memLoad k (flag c) 32 = 0
  exitFrame : Fgets.ExitFrame c k
  bytes : ∀ i < (takeCount c).toNat,
    memByte k (dst c+BitVec.ofNat 64 i) = memByte c.mem (first c+BitVec.ofNat 64 i)

theorem advance {c v k} (r : Registers c v) (left : word v 3 = size c) (len : Readable k (lengthSlot c) 8)
    (count : memLoad k (lengthSlot c) 64 = takeCount c) (write : Writable code k (fp c+8) 8)
    (pos : field k (fp c) 8 64 = first c) :
    ∃ w, (block 4 Fn.fread.b4 v k).blockStep image = .next (block 10 Fn.fread.b10 w (outMem c k)) ∧
      Loop c w (takeCount c) := by
  rw [Thread.blockStep_enter lookup,Fn.fread.b4_eval]
  have stack : Value.get 64 v[4]+8 = lengthSlot c := by change word v 4+8=_; rw [r.sp]; unfold lengthSlot slot; dsimp; bv_omega
  have ptr : Value.get 64 v[5] = fp c := r.file
  change memLoad k (fp c+8) 64 = first c at pos
  rw [stack,ptr,image_code,ite_eq_left len,ite_eq_left write,pos,count]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,⟨r.file,r.sp,congrArg (·+takeCount c) r.dest,congrArg (·-takeCount c) left,
    r.items,r.width,r.total,r.df,r.ctrl⟩⟩

/-- From public fread entry through its bulk copy and FILE cursor update.
A short FILE window leaves a positive count for the actual refill loop. -/
theorem bufferedPrefix {c} (e : Entry c) (ret : c.Returnable) (g : Layout c c.mem) (df : c.args[22].get 1 = 0)
    (nonempty : first c ≠ last c) :
    ∃ t u k, Thread.enterFn image "fread" c.args c.mem [] = some t ∧
      StepsLe image (44+Memcpy.bound (takeCount c).toNat) t (block 10 Fn.fread.b10 u k) ∧
      Loop c u (takeCount c) ∧ Buffered c k := by
  obtain ⟨t,v,entry,prep,regs⟩ := enter c e []
  obtain ⟨w,inspect_,win⟩ := inspect e regs []
  rw [ite_eq_right nonempty] at inspect_
  have inspected := StepsLe.blockAt lookup inspect_ (by decide : max 1 (Fn.fread.counts 2).length ≤ 9)
  obtain ⟨x,k,copied,xr,left,inner,bytes⟩ := copy win (g.copyRoom e) df
  let m := marked c
  let saved := savedCount c m
  have savedFrame : KeptBytes m saved (regions c [.count]) := KeptBytes.store ..
  have callFrame : KeptBytes saved (copyMem c m) (regions c [.call]) := KeptBytes.store ..
  have copyFrame : KeptBytes m k (regions c copyRegions) := (savedFrame.trans callFrame).trans inner
  have before := initialFrame c
  have entire : KeptBytes c.mem k (regions c (initialRegions++copyRegions)) := before.trans copyFrame
  have gm := g.move before
  have gs := gm.move savedFrame
  have cnt : memLoad k (lengthSlot c) 64 = takeCount c := by
    apply (gs.load (W:=[.call,.dst]) (callFrame.trans inner) .count 64 rfl (by decide)).trans
    exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ (before.writable (e.room.write 8 (by decide)))
  have original : field k (fp c) 8 64 = first c := g.load entire .pos 64 rfl (by decide)
  have wr := entire.writable (e.file.writeAt 8 8 (by decide) (by decide))
  obtain ⟨y,step,loop⟩ := advance xr left (entire.readable (g.read .count)) cnt wr original
  have moved := StepsLe.blockAt lookup step (by decide : max 1 (Fn.fread.counts 4).length ≤ 5)
  have update : KeptBytes k (outMem c k) (regions c [.pos]) := KeptBytes.store ..
  have full : KeptBytes c.mem (outMem c k) (regions c bufferWrites) := entire.trans update
  have preparedG := g.move (prepFrame c)
  have after : KeptBytes (prepared c) (outMem c k) (regions c ([.mode]++copyRegions++[.pos])) :=
    ((markFrame c).trans copyFrame).trans update
  have fromSpills : KeptBytes (Fgets.pushed c) (outMem c k) (regions c ([.flag,.mode]++copyRegions++[.pos])) :=
    (KeptBytes.store (Fgets.pushed c) (flag c) (0 : BitVec 32)).trans after
  refine ⟨t,y,_,entry,(((prep.trans inspected).trans copied).trans moved).mono (by omega),loop,
    full,memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr,
    g.load full .endPos 64 rfl (by decide),?_,?_,?_⟩
  · apply (preparedG.load after .flag 32 rfl (by decide)).trans
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((Fgets.pushed_frame c).writable e.flagWrite)
  · apply (g.move (Fgets.pushed_frame c)).exit fromSpills (pushedExit e ret)
    intro i; simp [copyRegions]
  · intro i hi
    exact (((g.move entire).byte (a:=.dst) update (by decide) hi).trans (bytes i hi)).trans
      (g.byte (a:=.src) before (by decide) hi)

end ProvableZdr.Llama2c.Musl.Stdio.Fread

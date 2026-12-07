import ProvableZdr.Llama2c.Musl.Stdio.FreadWindow
import ProvableZdr.Llama2c.Musl.Fn.Memcpy

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev lengthSlot (c : Call) := slot c (8 : Slot)
abbrev callSlot (c : Call) := slot c (10 : Slot)
abbrev copyPC : Ptr := 0x408972

def clipped (available requested : Ptr) : Ptr :=
  if !( (cmpSpec available requested).CF || (cmpSpec available requested).ZF) then requested else available

theorem clipped_length (a b : Ptr) : (clipped a b).toNat = min a.toNat b.toNat := by
  by_cases h : a.toNat < b.toNat
  · simp [clipped,Refine.cmpSpec_CF,h,Nat.min_eq_left (Nat.le_of_lt h)]
  · by_cases eq : a = b
    · subst b; simp [clipped,cmpSpec_ZF]
    · simp [clipped,Refine.cmpSpec_CF,cmpSpec_ZF,h,eq,Nat.min_eq_right (Nat.le_of_not_lt h)]

abbrev takeCount (c : Call) := clipped (last c-first c) (size c)
abbrev savedCount (c : Call) (m : KernelData) := memStore m (lengthSlot c) (takeCount c)
abbrev copyMem (c : Call) (m : KernelData) := memStore (savedCount c m) (callSlot c) copyPC

structure CopyRoom (c : Call) (m : KernelData) : Prop where
  injective : AllInjective m
  lenWrite : Writable code m (lengthSlot c) 8
  callRead : Readable m (callSlot c) 8
  callWrite : Writable code m (callSlot c) 8
  src : Readable m (first c) (takeCount c).toNat
  dest : Writable code m (dst c) (takeCount c).toNat
  separate : NumDisjoint (first c,(takeCount c).toNat) (dst c,(takeCount c).toNat)
  retApart : NumDisjoint (callSlot c,8) (dst c,(takeCount c).toNat)
  srcApart : ∀ p ∈ [lengthSlot c,callSlot c], Apart m p 8 (first c) (takeCount c).toNat

/-- Run the nested memcpy and its guarded return, copying the smaller of
the available FILE extent and the request. The frame includes both stack
words written by fread before it entered memcpy. -/
theorem copy {c v m} (w : Window c v) (room : CopyRoom c m) (df : c.args[22].get 1 = 0) :
    ∃ u out, StepsLe image (7+Memcpy.bound (takeCount c).toNat)
      (block 3 Fn.fread.b3 v m) (block 4 Fn.fread.b4 u out) ∧
      Registers c u ∧ word u 3 = size c ∧
      KeptBytes (copyMem c m) out [(dst c,(takeCount c).toNat)] ∧
      ∀ i < (takeCount c).toNat,
        memByte out (dst c+BitVec.ofNat 64 i) = memByte m (first c+BitVec.ofNat 64 i) := by
  have fk := KeptBytes.store m (lengthSlot c) (takeCount c)
  have pushed := fk.trans (KeptBytes.store (savedCount c m) (callSlot c) copyPC)
  have sp1 : Value.get 64 v[4]+8 = lengthSlot c := by change word v 4+8=_; rw [w.sp]; unfold lengthSlot slot; dsimp; bv_omega
  have sp2 : Value.get 64 v[4]-8 = callSlot c := by change word v 4-8=_; rw [w.sp]; unfold callSlot slot; dsimp; bv_omega
  have choose : Value.get 64 v[2]-Value.get 64 v[6] = last c-first c := by
    change word v 2-word v 6 = _; rw [w.stop,w.start]
  have total : Value.get 64 v[15] = size c := w.total
  have call_ : ∃ args, (block 3 Fn.fread.b3 v m).blockStep image =
      .ofOption (Thread.enterFn image "memcpy" args (copyMem c m) [.call "fread" 4 (some ⟨64,copyPC⟩)]) ∧
      word args 4 = callSlot c ∧ word args 7 = dst c ∧ word args 2 = takeCount c ∧ word args 6 = first c ∧
      CalleeSavedKept v args ∧ args[22] = v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b3_eval]
    dsimp only
    rw [choose,total,sp1,sp2,image_code,ite_eq_left room.lenWrite]
    erw [ite_eq_left (fk.writable room.callWrite),Thread.transfer_call_fn]
    exact ⟨_,rfl,rfl,w.dest,rfl,w.start,CalleeSavedKept.refl _,rfl⟩
  obtain ⟨args,call_,sp,dest,count,src,keep,adf⟩ := call_
  let cc : Call := ⟨args,copyMem c m⟩
  have rsp : cc.rsp = callSlot c := sp
  have pc : cc.ret = copyPC := by
    change memLoad (copyMem c m) cc.rsp 64 = _; rw [rsp]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (fk.writable room.callWrite)
  have ret : cc.Returnable := ⟨rsp ▸ pushed.readable room.callRead,pc ▸ (by decide : copyPC.toNat < Memory.userLimit)⟩
  have pre : (memcpySpec image.code).pre cc args (copyMem c m) := by
    refine ⟨⟨rfl,rfl⟩,AllInjective.of_space pushed.space room.injective,?_,?_,?_,?_,ret,?_⟩
    · change args[22].get 1=0; rw [adf,w.df]; exact df
    · change Readable _ (word args 6) (word args 2).toNat; rw [src,count]; exact pushed.readable room.src
    · change Writable _ _ (word args 7) (word args 2).toNat; rw [dest,count,image_code]; exact pushed.writable room.dest
    · change NumDisjoint (word args 6,_) (word args 7,_); rw [src,dest]; change NumDisjoint (_, (word args 2).toNat) (_, (word args 2).toNat)
      rw [count]; exact room.separate
    · change NumDisjoint (cc.rsp,8) (word args 7,(word args 2).toNat); rw [rsp,dest,count]; exact room.retApart
  obtain ⟨o,⟨abi,_,odf,memory,bytes⟩,path⟩ := StepsLe.call memcpy_within (t:=block 3 Fn.fread.b3 v m) (c:=cc) lookup call_ pre
  have guard := abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some ⟨64,copyPC⟩) o.tag = true := by rw [guard]; decide
  have resume : Thread.enter image "fread" 4 o.values o.store [] = some (block 4 Fn.fread.b4 o.values o.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have flow := path _ accept resume
  change StepsLe image (6+(Memcpy.bound (word args 2).toNat+1)) _ _ at flow
  rw [count] at flow
  obtain ⟨_,osp,os⟩ := abi
  obtain ⟨bx,bp,r12,r13,r14,r15,ctrl⟩ := keep.trans os
  change KeptBytes _ _ [(word args 7,(word args 2).toNat)] at memory
  rw [dest,count] at memory
  refine ⟨_,_,flow.mono (by omega),⟨bp.trans w.file,?_,r12.trans w.dest,r13.trans w.items,
    r14.trans w.width,r15.trans w.total,odf.trans (adf.trans w.df),ctrl.trans w.ctrl⟩,bx.trans w.remaining,memory,?_⟩
  · rw [osp,rsp]; unfold callSlot slot; dsimp; bv_omega
  · intro i hi
    have hi' : i < (word cc.args 2).toNat := by change i < (word args 2).toNat; rwa [count]
    have hb := bytes i hi'
    change memByte _ (word args 7+_) = memByte (copyMem c m) (word args 6+_) at hb
    rw [dest,src] at hb
    have addr := toNat_add_ofNat room.src.1 hi
    apply hb.trans
    apply pushed.2 _ (by have := room.src.1; omega)
    intro x hx
    simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ((room.srcApart _ (by simp)).sub room.src.1 (by omega) (by omega)).symm
    · exact ((room.srcApart _ (by simp)).sub room.src.1 (by omega) (by omega)).symm

end ProvableZdr.Llama2c.Musl.Stdio.Fread

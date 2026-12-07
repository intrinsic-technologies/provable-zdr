import ProvableZdr.Llama2c.Musl.Stdio.FwritexEntry
import ProvableZdr.Llama2c.Musl.Fn.Memcpy

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev childSlot (c : Call) := slot c (6 : Slot)
abbrev copyPC : Ptr := 0x408c64

structure CopyRoom (c : Call) (m : KernelData) (dst from_ : Ptr) (len : Nat) : Prop where
  injective : AllInjective m
  linkRead : Readable m (childSlot c) 8
  linkWrite : Writable code m (childSlot c) 8
  source : Readable m from_ len
  dest : Writable code m dst len
  separate : NumDisjoint (from_,len) (dst,len)
  linkDest : NumDisjoint (childSlot c,8) (dst,len)
  linkSource : Apart m (childSlot c) 8 from_ len

structure CopyResult (c : Call) (v w : Regs) (m k : KernelData) : Prop where
  saved : CalleeSavedKept v w
  sp : word w 4=c.rsp-40
  df : w[22]=v[22]
  frame : KeptBytes m k [(childSlot c,8),(word v 7,(word v 14).toNat)]
  bytes : ∀ i < (word v 14).toNat, memByte k (word v 7+BitVec.ofNat 64 i)=memByte m (word v 5+BitVec.ofNat 64 i)

/-- The call at 0x408c5f copies the chosen full buffer or trailing suffix
and returns to the instruction which advances wpos. -/
theorem copy {c v m} (room : CopyRoom c m (word v 7) (word v 5) (word v 14).toNat)
    (sp : word v 4=c.rsp-40) (df : v[22].get 1=0) (s : List (Frame KernelData)) :
    ∃ w k, StepsLe image (Memcpy.bound (word v 14).toNat+4) (block 4 Fn.__fwritex.b4 v m s) (block 5 Fn.__fwritex.b5 w k s) ∧
      CopyResult c v w m k := by
  let k := memStore m (childSlot c) copyPC
  have push : KeptBytes m k [(childSlot c,8)] := KeptBytes.store _ _ _
  have atLink : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [sp]; unfold childSlot slot; dsimp; bv_omega
  have transfer : ∃ args, (block 4 Fn.__fwritex.b4 v m s).blockStep image =
      .ofOption (Thread.enterFn image "memcpy" args k (.call "__fwritex" 5 (some ⟨64,copyPC⟩)::s)) ∧
      word args 4=childSlot c ∧ word args 7=word v 7 ∧ word args 6=word v 5 ∧ word args 2=word v 14 ∧
      CalleeSavedKept v args ∧ args[22]=v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.__fwritex.b4_eval,atLink,image_code,ite_eq_left room.linkWrite]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨args,call_,stack,dst,src,amount,saved,df'⟩ := transfer
  let inner : Call := ⟨args,k⟩
  have rsp : inner.rsp=childSlot c := stack
  have pc : inner.ret=copyPC := by
    change memLoad k inner.rsp 64=_; rw [rsp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ room.linkWrite
  have pre : (memcpySpec image.code).pre inner args k := by
    refine ⟨⟨rfl,rfl⟩,room.injective.of_space push.space,df' ▸ df,?_,?_,?_,?_,?_⟩
    · rw [show word inner.args 6=word v 5 from src,show word inner.args 2=word v 14 from amount]; exact push.readable room.source
    · rw [show word inner.args 7=word v 7 from dst,show word inner.args 2=word v 14 from amount,image_code]; exact push.writable room.dest
    · change NumDisjoint (word args 6,(word args 2).toNat) (_,_); rw [src,amount,dst]; exact room.separate
    · exact ⟨rsp ▸ push.readable room.linkRead,pc ▸ (by decide : copyPC.toNat<Memory.userLimit)⟩
    · change NumDisjoint (inner.rsp,8) (word args 7,(word args 2).toNat); rw [rsp,dst,amount]; exact room.linkDest
  obtain ⟨o,⟨abi,_,direction,fr,bytes⟩,path⟩ := StepsLe.call memcpy_within (c:=inner) lookup call_ pre
  have tag := abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some ⟨64,copyPC⟩) o.tag=true := by rw [tag]; decide
  have enter : Thread.enter image "__fwritex" 5 o.values o.store s=some (block 5 Fn.__fwritex.b5 o.values o.store s) := by rw [Thread.enter_of_func lookup]; rfl
  have walk := path _ accept enter
  change KeptBytes k o.store [(word args 7,(word args 2).toNat)] at fr
  rw [dst,amount] at fr
  refine ⟨_,_,walk.mono ?_,saved.trans abi.2.2,?_,direction.trans df',push.trans fr,?_⟩
  · change max 1 (Fn.__fwritex.counts 4).length+(Memcpy.bound (word args 2).toNat+1)≤_
    rw [amount,show max 1 (Fn.__fwritex.counts 4).length=3 by decide]; omega
  · rw [abi.2.1,rsp]; unfold childSlot slot; dsimp; bv_omega
  · intro i hi
    have b := bytes i (by change i<(word args 2).toNat; rwa [amount])
    change memByte o.store (word args 7+BitVec.ofNat 64 i)=memByte k (word args 6+BitVec.ofNat 64 i) at b
    rw [dst,src] at b
    have addr := toNat_add_ofNat room.source.1 hi
    apply b.trans (push.bytes _ (by have := room.source.1; omega) ?_)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact (room.linkSource.sub room.source.1 (by omega) (by omega)).symm

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex

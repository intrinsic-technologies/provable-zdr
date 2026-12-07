import ProvableZdr.Mallocng.Calloc.Area

namespace ProvableZdr.Mallocng.Calloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.StackWords

set_option maxRecDepth 8192

theorem tail_fill {c m₀ m p n v k} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n)
    (b : Back c p v) (sz : (word v 12).toNat = k) (small : k ≤ 4095) (hi : k ≤ n) :
    ∃ o, ExecWithin image 607 (blk 22 Fn.calloc.b22 v m []) o ∧ ClearPost c m₀ p n o := by
  have foot := a.foot f
  have r0 := foot 0 (by decide); have r1 := foot 1 (by decide); have r2 := foot 2 (by decide); have r3 := foot 3 (by decide)
  have off1 : word v 4 + 16 = slot c (1 : SlotId) := by rw [b.sp,slot]; dsimp; bv_omega
  have off2 : word v 4 + 8 = slot c (2 : SlotId) := by rw [b.sp,slot]; dsimp; bv_omega
  have off3 : word v 4 = slot c (3 : SlotId) := b.sp
  have site : ∃ u, (blk 22 Fn.calloc.b22 v m []).blockStep image = .ofOption (Thread.enterFn image "memset" u m []) ∧
      word u 7 = p ∧ (word u 2).toNat = k ∧ (word u 6).setWidth 8 = 0 ∧ word u 4 = c.rsp ∧
      CalleeSavedKept c.args u ∧ u[22].get 1 = 0 := by
    unfold word at off1 off2 off3
    rw [Thread.blockStep_enter lookup,Fn.calloc.b22_eval,off1,off2,off3]
    simp only [r1.1,r2.1,r3.1,↓reduceIte,Thread.transfer_jump_fn]
    exact ⟨_,rfl,b.ptr,sz,rfl,by change slot c (3:SlotId)+24 = c.rsp; unfold slot; dsimp; bv_omega,
      ⟨r3.2,r2.2,r1.2,congrArg Prod.fst b.ctrl,congrArg (fun q => q.2.1) b.ctrl,congrArg (fun q => q.2.2.1) b.ctrl,
        congrArg (fun q => q.2.2.2) b.ctrl⟩,b.df⟩
  obtain ⟨u,go,ptr,len,byte,sp,saved,df⟩ := site
  let d : Call := ⟨u,m⟩
  have end_ : d.ret = c.ret := by
    change memLoad m (word u 4) 64 = c.ret; rw [sp]
    simpa [slot,Call.ret,saveList,readSaved] using r0.2
  have prep : Fill.spec.pre d u m := by
    refine ⟨⟨rfl,rfl⟩,?_,by change (word u 2).toNat ≤ 4096; omega,by change (word u 7).toNat % 16 = 0; rw [ptr]; exact a.align,byte,df,⟨?_,by rw [end_]; exact a.ret.2⟩,?_⟩
    · change Writable image.code m (word u 7) (word u 2).toNat; rw [ptr,len]
      exact f.writable (a.write.sub (Nat.le_refl _) (Nat.add_le_add_left hi _))
    · change Readable m (word u 4) 8; rw [sp]; simpa [slot] using r0.1
    · change Apart m (word u 4) 8 (word u 7) (word u 2).toNat; rw [sp,ptr,len]
      simpa [slot,pos] using a.apart (i:=0) (k:=k) f 0 (by omega)
  obtain ⟨t,o,entered,run,back,ax,written,flag⟩ := Fill.within d u m prep
  rw [entered] at go
  have frame : KeptBytes m o.store [(p,k)] := by change KeptBytes m o.store [(word u 7,(word u 2).toNat)] at written; rwa [ptr,len] at written
  refine ⟨o,(StepsLe.blockAt lookup go (n:=7) (by decide)).exec run,⟨back.1.trans (by rw [end_]),?_,saved.trans back.2.2⟩,
    ax.trans ptr, f.extend frame (a:=p) (n:=n) (by simp [zones]) (Nat.le_refl _) (Nat.add_le_add_left hi _) a.read.1,?_⟩
  · exact back.2.1.trans (congrArg (· + 8) sp)
  · change o.values[22] = u[22] at flag; rw [flag]; exact df

end ProvableZdr.Mallocng.Calloc

import ProvableZdr.Mallocng.Malloc.Failure

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call Range KeptBytes NumDisjoint savedControls StepsLe ExecWithin)
open ProvableZdr.Llama2c.StackWords
open AllocSlot (saved spills SavedWords)

/-- All six callee-saves and the outer return address fall in the TLS exclusion. -/
theorem saved_within {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) (i : Fin 7) :
    Within (slot c.call i,8) (scratchBase c,stackScratch+8) := by
  have depth := hp.stack.1
  have lim := i.isLt
  have pos : 8*i.val≤c.call.rsp.toNat := by unfold stackScratch at depth; omega
  simp only [Within,slot,scratchBase,ProvableZdr.Llama2c.rsp_sub_toNat pos,ProvableZdr.Llama2c.rsp_sub_toNat depth]
  unfold stackScratch at *; omega

theorem errnoFooter {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) :
    SavedWords c.call (memStore (errnoPush c.call) (errnoAddr c.tp) (12:BitVec 32)) := by
  let b := c.call.rsp-80
  let m := saved c.call
  let z := errnoPush c.call
  have room := stack_words hp 6 (by decide)
  have base := SavedWords.prologue c.call room
  have initial := save_kept c.call (spills c.call) c.call.mem
  have push := KeptBytes.store m b errnoPC
  have enomem := KeptBytes.store z (errnoAddr c.tp) (12:BitVec 32)
  have sub := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
  have rd : Readable c.call.mem b 8 := hp.stack.2.1.sub sub.1 sub.2
  have limit := hp.stack.1
  have atB : b.toNat=c.call.rsp.toNat-80 := ProvableZdr.Llama2c.rsp_sub_toNat (by unfold stackScratch at limit; omega : 80≤c.call.rsp.toNat)
  have fm := base.kept push (fun i w hw => by
    obtain rfl := List.mem_singleton.mp hw
    apply (hp.inj.of_space initial.space).apart (room.read i).1 rd.1
    have hi := i.isLt
    have eq : (slot c.call i).toNat = c.call.rsp.toNat-8*i.val :=
      ProvableZdr.Llama2c.rsp_sub_toNat (by unfold stackScratch at limit; omega)
    exact Or.inr (by dsimp only; rw [atB,eq]; unfold stackScratch at limit; omega))
  apply fm.kept enomem
  intro i w hw
  obtain rfl := List.mem_singleton.mp hw
  apply ((hp.inj.of_space initial.space).of_space push.space).apart (room.read i).1 hp.errno.2.2.1.1
  exact (NumDisjoint.within (show Within (errnoAddr c.tp,4) _ from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (saved_within hp i) hp.tlsApart.2).symm

/-- Every request above PTRDIFF_MAX minus the allocator's guard allowance takes
the ENOMEM path, returns NULL without a syscall, restores the stack and preserves DF. -/
theorem oversize_run {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) (huge : requestMax<(word c.call.args 7).toNat) :
    ∃ o, ExecWithin image 64 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧ c.call.Returns o ∧
      o.store=memStore (errnoPush c.call) (errnoAddr c.tp) (12:BitVec 32) ∧ word o.values 0=0 ∧ o.values[22]=c.call.args[22] := by
  obtain ⟨v,entry,sp,k⟩ := malloc_entry c.call [] (stack_words hp 6 (by decide))
  rw [ite_eq_left huge] at entry
  have same (i : Nat) (hi : i<Reg.count := by decide) (a0 : i≠0 := by decide) (a4 : i≠4 := by decide) (cf : i≠16 := by decide) :=
    k i hi a0 a4 cf
  have ctl : savedControls v=savedControls c.call.args := by simp only [savedControls,word,same 53,same 39]
  obtain ⟨w,call,ax,top,ctrl,dir⟩ := get_errno hp v sp ctl (same 22)
  obtain ⟨W,stores,_⟩ := errnoPush_frame hp
  have write : Writable image.code (errnoPush c.call) (word w 0) 4 := by rw [ax,← hp.code]; exact stores.writable hp.errno.2.2.2
  obtain ⟨y,err,ysp,yctl,ydf⟩ := b22_enomem w _ write
  rw [ax] at err
  obtain ⟨u,clear,zero,usp,uctl,udf⟩ := b23_null y _
  obtain ⟨o,ret,returns,store,result,df⟩ := malloc_return c.call u _ (errnoFooter hp)
    (usp.trans (ysp.trans top)) hp.ret (uctl.trans (yctl.trans ctrl))
  have path := (((StepsLe.blockAt (n:=16) func_malloc entry (by decide)).trans call).trans
    (StepsLe.blockAt (n:=2) func_malloc err (by decide))).trans (StepsLe.blockAt (n:=2) func_malloc clear (by decide))
  exact ⟨o,(path.exec ret).mono (by decide),returns,store,result.trans zero,df.trans (udf.trans (ydf.trans dir))⟩

end ProvableZdr.Mallocng.Malloc

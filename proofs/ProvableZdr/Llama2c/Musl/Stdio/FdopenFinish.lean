import ProvableZdr.Llama2c.Musl.Stdio.FdopenInsert

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def Inserted (c : Call) (p old : Ptr) (m k : KernelData) : Prop :=
  ∃ child : Call, ListAdd.file child=p ∧ child.rsp=childSlot c ∧ child.mem=listMem c m ∧ k=ListAdd.result child old

theorem insertReturn {c m p old v} (g : ListRoom c p old m) (ft : Footer c m) (ret : c.Returnable) (r : Live c p v) :
    ∃ o, ExecWithin image 40 (block 20 Fn.__fdopen.b20 v m) o ∧ c.Returns o ∧ word o.values 0=p ∧ Inserted c p old m o.store := by
  have atLink : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot slot; dsimp; bv_omega
  have valid : ListAdd.Cell.Valid old .ret := by simp [ListAdd.Cell.Valid]
  have wr : Writable code m (childSlot c) 8 := g.write .ret valid
  have step : ∃ args, (block 20 Fn.__fdopen.b20 v m).blockStep image=.ofOption (Thread.enterFn image "__ofl_add"
      args (listMem c m) [.call "__fdopen" 21 (some ⟨64,insertPC⟩)]) ∧ word args 4=childSlot c ∧ word args 7=p ∧ CalleeSavedKept v args := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b20_eval,atLink,image_code,ite_eq_left wr]
    exact ⟨_,rfl,rfl,r.bx,CalleeSavedKept.refl _⟩
  obtain ⟨args,step,sp,ptr,saved⟩ := step
  let child : ListAdd.Context := ⟨⟨args,listMem c m⟩,old⟩
  have geom : ListAdd.Room child.toCall old := g.child ptr sp rfl
  have pre : ListAdd.spec.pre child args (listMem c m) := ⟨⟨rfl,rfl⟩,geom⟩
  obtain ⟨o,⟨rest,ax,mem⟩,resume⟩ := StepsLe.call ListAdd.within (c:=child) lookup step pre
  have pc : child.ret=insertPC := by
    change memLoad (listMem c m) (word args 4) 64=insertPC; rw [sp]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have acc : Frame.accepts (some ⟨64,insertPC⟩) o.tag=true := by rw [rest.1,pc]; decide
  have enter : Thread.enter image "__fdopen" 21 o.values o.store []=some (block 21 Fn.__fdopen.b21 o.values o.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have run := resume _ acc enter
  let pushed := KeptBytes.store m (childSlot c) insertPC
  have footer1 := ft.kept pushed (by
    intro i hi w hw; obtain rfl := List.mem_singleton.mp hw; exact g.footerApart i hi .ret valid)
  have footer2 : Footer c o.store := by
    rw [mem]; apply footer1.kept (ListAdd.frame child.toCall old _ _)
    intro i hi w hw; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    rw [listAddr (c:=c) (child:=child.toCall) (old:=old) ptr sp]; exact Apart.of_space' pushed.space (g.footerApart i hi x.1 (ListAdd.valid child.toCall old x hx).1)
  have sp' : word o.values 4=slot c (5 : Slot) := by rw [rest.2.1]; change word args 4+8=_; rw [sp]; unfold childSlot slot; dsimp; bv_omega
  have live := r.toRegisters.kept (saved.trans rest.2.2) sp'
  obtain ⟨out,done_,abi,result,store⟩ := finish footer2 ret live.toRemain
  exact ⟨out,run.exec done_,abi,result.trans (ax.trans ptr),child.toCall,ptr,sp,rfl,store.trans mem⟩

theorem Inserted.links {c p old m k fs kind} (post : Inserted c p old m k) (g : ListRoom c p old m)
    (initial : Linked (listMem c m) 0 old fs) (distinct : (fs.map (·.ptr)).Nodup) (nonnull : ∀ f∈fs, f.ptr≠0)
    (prev : field k p 104 64=0) (keepNext : ∀ f∈fs, field k f.ptr 112 64=field (listMem c m) f.ptr 112 64)
    (keepPrev : ∀ f∈fs, f.ptr≠old → field k f.ptr 104 64=field (listMem c m) f.ptr 104 64) :
    Linked k 0 (memLoad k ListAdd.head 64) (⟨p,kind⟩::fs) := by
  obtain ⟨child,arg,sp,mem,rfl⟩ := post
  have room := g.child arg sp mem
  rw [←arg] at prev ⊢
  rw [←mem] at initial keepNext keepPrev
  exact ListAdd.linked room initial distinct nonnull prev keepNext keepPrev

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen

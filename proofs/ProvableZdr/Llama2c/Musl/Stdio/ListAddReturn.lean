import ProvableZdr.Llama2c.Musl.Stdio.ListAddLinks

namespace ProvableZdr.Llama2c.Musl.Stdio.ListAdd
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem publish {c old v} (g : Room c old) (r : Saved c v) (sp : word v 4=c.rsp-8)
    (ax : word v 0=head) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 9 (block 3 Fn.__ofl_add.b3 v (staged c old) s) (block 4 Fn.__ofl_add.b4 w (result c old) s) ∧
      Saved c w ∧ word w 4=c.rsp-8 := by
  let m := staged c old
  let k := result c old
  have preFrame := frame c old (locked c++links c old) c.mem
  have wr : Writable code m head 8 := preFrame.writable (g.write .head (by simp [Cell.Valid]) (by decide))
  have wr2 : Writable code m (c.rsp-16) 8 := preFrame.writable (g.write .link (by simp [Cell.Valid]) (by decide))
  have bx : Value.get 64 v[3]=file c := r.bx
  have atLink : Value.get 64 v[4]-8=c.rsp-16 := by change word v 4-8=_; rw [sp]; bv_omega
  have mem : k=memStore (memStore m head (file c)) (c.rsp-16) (0x40f278 : Ptr) := by
    unfold k result finishSpills; rw [store_append]; rfl
  have call_ : ∃ a, (block 3 Fn.__ofl_add.b3 v m s).blockStep image=.ofOption (Thread.enterFn image "__ofl_unlock" a k
      (.call "__ofl_add" 4 (some ⟨64,0x40f278⟩)::s)) ∧ word a 4=c.rsp-16 ∧ Saved c a := by
    unfold word at ax; rw [Thread.blockStep_enter lookup,Fn.__ofl_add.b3_eval]; dsimp only
    simp only [atLink,ax,bx,image_code,writable_memStore_iff,wr,wr2,↓reduceIte]; rw [mem]
    exact ⟨_,rfl,rfl,r.kept (CalleeSavedKept.refl _)⟩
  obtain ⟨a,step,stack,reg⟩ := call_
  let child : Call := ⟨a,k⟩
  have f := frame c old (finishSpills c old) c.mem
  have pc : child.ret=0x40f278 := by
    change memLoad k (word a 4) 64=_; rw [stack,mem]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((KeptBytes.store m head (file c)).writable wr2)
  have lk : memLoad k lock 32=0 := by
    apply (f.load g.lockWord.1.1 ?_).trans g.lockWord.2
    intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact g.lockApart _ ((valid c old) y hy).1
  have pre : ListLock.listUnlockSpec.pre child a k := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,by rw [pc]; decide⟩,f.readable g.lockWord.1,lk⟩
    change Readable k (word a 4) 8; rw [stack]; exact f.readable (g.read .link (by simp [Cell.Valid]))
  obtain ⟨o,⟨ret,out⟩,resume⟩ := StepsLe.call ListLock.list_unlock_within (c:=child) lookup step pre
  have acc : Frame.accepts (some ⟨64,0x40f278⟩) o.tag=true := by rw [ret.1,pc]; decide
  have here : Thread.enter image "__ofl_add" 4 o.values o.store s=some (block 4 Fn.__ofl_add.b4 o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; rfl
  have path := resume _ acc here
  rw [out] at path
  exact ⟨_,path,reg.kept ret.2.2,by rw [ret.2.1]; change word a 4+8=_; rw [stack]; bv_omega⟩

theorem finish {c old v} (g : Room c old) (r : Saved c v) (sp : word v 4=c.rsp-8) :
    ∃ o, ExecWithin image 3 (block 4 Fn.__ofl_add.b4 v (result c old)) o ∧ c.Returns o ∧ word o.values 0=file c ∧ o.store=result c old := by
  let m := result c old
  have f := frame c old (finishSpills c old) c.mem
  have read (i : Cell) (live : i.Valid old) := load g i live _ (valid c old) c.mem rfl
  have pc : memLoad m c.rsp 64=c.ret := by
    have h := read .ret (by simp [Cell.Valid])
    refine h.trans ?_
    by_cases e : old=0
    · unfold finishSpills links; rw [ite_eq_left e]; rfl
    · unfold finishSpills links; rw [ite_eq_right e]; rfl
  have bx : memLoad m (c.rsp-8) 64=word c.args 3 := by
    have h := read .bx (by simp [Cell.Valid])
    refine h.trans ?_
    by_cases e : old=0
    · unfold finishSpills links; rw [ite_eq_left e]; rfl
    · unfold finishSpills links; rw [ite_eq_right e]; rfl
  have rd1 : Readable m (c.rsp-8) 8 := f.readable (g.read .bx (by simp [Cell.Valid]))
  have rd0 : Readable m c.rsp 8 := f.readable g.ret.1
  have atRet : Value.get 64 v[4]+8=c.rsp := by change word v 4+8=_; rw [sp]; bv_omega
  have z : ∃ o, (block 4 Fn.__ofl_add.b4 v m).blockStep image=.done o ∧ c.Returns o ∧ word o.values 0=file c ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.__ofl_add.b4_eval,atRet]; unfold word at sp; rw [sp]
    rw [ite_eq_left rd1,pc,ite_eq_left (And.intro rd0 g.ret.2)]
    exact ⟨_,rfl,⟨rfl,by change c.rsp-8+16=c.rsp+8; bv_omega,bx,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,r.bx,rfl⟩
  obtain ⟨o,done_,post⟩ := z
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),post⟩

structure Context extends Call where
  old : Ptr

def spec : FnSpec KernelData where
  Ctx := Context
  pre c v m := c.Holds v m ∧ Room c.toCall c.old
  post c o := c.Returns o ∧ word o.values 0=file c.toCall ∧ o.store=result c.toCall c.old

/-- The real __ofl_add returns its input FILE and installs it at the head of a
possibly nonempty list, with the complete store footprint from both lock calls. -/
theorem within : SatisfiesWithin image "__ofl_add" spec (fun _ => 32) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,g⟩
  obtain ⟨t,v,ent,a,sp,ax,r⟩ := acquire g []
  obtain ⟨u,b,r',sp',ax'⟩ := link g r sp ax []
  obtain ⟨w,e,r'',sp''⟩ := publish g r' sp' ax' []
  obtain ⟨o,z,post⟩ := finish g r'' sp''
  exact ⟨_,_,ent,a.exec (b.exec (e.exec z)),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.ListAdd

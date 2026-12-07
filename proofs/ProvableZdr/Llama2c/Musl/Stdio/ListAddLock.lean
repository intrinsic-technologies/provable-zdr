import ProvableZdr.Llama2c.Musl.Stdio.ListAddFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.ListAdd
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Saved (c : Call) (v : Regs) : Prop where
  bx : word v 3=file c
  bp : word v 5=word c.args 5
  r12 : word v 12=word c.args 12
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

theorem Saved.kept {c v w} (r : Saved c v) (s : CalleeSavedKept v w) : Saved c w :=
  ⟨s.1.trans r.bx,s.2.1.trans r.bp,s.2.2.1.trans r.r12,s.2.2.2.1.trans r.r13,
    s.2.2.2.2.1.trans r.r14,s.2.2.2.2.2.1.trans r.r15,s.2.2.2.2.2.2.trans r.ctrl⟩

theorem enterValid (c : Call) (old : Ptr) : Valid old (enterSpills c) := by
  intro x hx; simp only [enterSpills,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;> simp [Cell.Valid]

theorem lockedValid (c : Call) (old : Ptr) : Valid old (locked c) := by
  intro x hx; rcases List.mem_append.mp hx with pre|last
  · exact enterValid c old x pre
  · obtain rfl := List.mem_singleton.mp last; simp [Cell.Valid]

theorem acquire {c old} (g : Room c old) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "__ofl_add" c.args c.mem s=some t ∧ StepsLe image 15 t
      (block 1 Fn.__ofl_add.b1 w (store c old (locked c) c.mem) s) ∧
      word w 4=c.rsp-8 ∧ word w 0=head ∧ Saved c w := by
  have ent : Thread.enterFn image "__ofl_add" c.args c.mem s=some (block 0 Fn.__ofl_add.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  let m := store c old (enterSpills c) c.mem
  have wr1 := g.write .bx (by simp [Cell.Valid]) (by decide)
  have wr2 := g.write .link (by simp [Cell.Valid]) (by decide)
  have step : ∃ args, (block 0 Fn.__ofl_add.b0 c.args c.mem s).blockStep image=.ofOption (Thread.enterFn image
      "__ofl_lock" args m (.call "__ofl_add" 1 (some ⟨64,0x40f260⟩)::s)) ∧ word args 4=c.rsp-16 ∧ Saved c args := by
    rw [Thread.blockStep_enter lookup,Fn.__ofl_add.b0_eval]; dsimp only
    simp only [image_code,writable_memStore_iff]; erw [ite_eq_left wr1,ite_eq_left wr2]
    exact ⟨_,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨args,step,sp,r⟩ := step
  let call : Call := ⟨args,m⟩
  have kept := frame c old (enterSpills c) c.mem
  have pc : call.ret=0x40f260 := by
    change memLoad m (word args 4) 64=_; rw [sp]
    exact load g .link (by simp [Cell.Valid]) _ (enterValid c old) c.mem rfl
  have inner : call.rsp-16=c.rsp-32 := by change word args 4-16=_; rw [sp]; bv_omega
  have nd : memLoad m need 8=0 := by
    apply (kept.load g.needLocks.1.1 ?_).trans g.needLocks.2
    intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact g.needApart _ (enterValid c old y hy).1
  have pre : OpenList.spec.pre call args m := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,by rw [pc]; decide⟩,?_,?_,?_,kept.readable g.needLocks.1,nd,?_⟩
    · change Readable m (word args 4) 8; rw [sp]; exact kept.readable (g.read .link (by simp [Cell.Valid]))
    · rw [inner]; exact kept.readable (g.read .inner (by simp [Cell.Valid]))
    · rw [inner]; exact kept.writable (g.write .inner (by simp [Cell.Valid]) (by decide))
    · rw [inner]; change Apart m (word args 4) 8 (c.rsp-32) 8; rw [sp]
      exact Apart.of_space' kept.space (g.apart .link .inner (by simp [Cell.Valid]) (by simp [Cell.Valid]) (by decide))
    · rw [inner]; exact Apart.of_space' kept.space (g.needApart .inner (by simp [Cell.Valid]))
  obtain ⟨o,⟨ret,mem,ax⟩,resume⟩ := StepsLe.call OpenList.within (c:=call) lookup step pre
  have accept : Frame.accepts (some ⟨64,0x40f260⟩) o.tag=true := by rw [ret.1,pc]; decide
  have here : Thread.enter image "__ofl_add" 1 o.values o.store s=some (block 1 Fn.__ofl_add.b1 o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; rfl
  have run := resume _ accept here
  have eq : o.store=store c old (locked c) c.mem := by rw [mem,OpenList.saved,inner,locked,store_append]; rfl
  rw [eq] at run
  exact ⟨_,_,ent,run,by rw [ret.2.1]; change word args 4+8=_; rw [sp]; bv_omega,ax,r.kept ret.2.2⟩

end ProvableZdr.Llama2c.Musl.Stdio.ListAdd

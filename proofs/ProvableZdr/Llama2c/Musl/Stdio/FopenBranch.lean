import ProvableZdr.Llama2c.Musl.Stdio.FopenReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem Footer.restore {c m k} (h : Footer c m) (rd : ∀ i : Slot, i.val≤4 → Readable k (slot c i) 8)
    (eq : ∀ i : Slot, i.val≤4 → memLoad k (slot c i) 64=memLoad m (slot c i) 64) : Footer c k := by
  have pc := eq 0 (by decide)
  have top : slot c (0 : Slot)=c.rsp := by simp [slot]
  rw [top] at pc
  exact ⟨rd,pc.trans h.pc,(eq 1 (by decide)).trans h.r13,(eq 2 (by decide)).trans h.r12,
    (eq 3 (by decide)).trans h.bp,(eq 4 (by decide)).trans h.bx⟩

theorem Footer.kept {c m k xs} (h : Footer c m) (fr : KeptBytes m k xs)
    (sep : ∀ i : Slot, i.val≤4 → ∀ w∈xs, Apart m (slot c i) 8 w.1 w.2) : Footer c k :=
  h.restore (fun i hi => fr.readable (h.rd i hi)) (fun i hi => fr.load (h.rd i hi).1 (sep i hi))

theorem errorReturn {c m v} (f : Footer c m) (ret : c.Returnable) (h : Remain c v) (ax : word v 0= -1) :
    ∃ o, ExecWithin image 13 (block 6 Fn.fopen.b6 v m []) o ∧ c.Returns o ∧ word o.values 0=0 ∧ o.store=m := by
  have neg : ∃ w, (block 6 Fn.fopen.b6 v m []).blockStep image=.next (block 15 Fn.fopen.b15 w m []) ∧ Remain c w := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b6_eval]; unfold word at ax; rw [ax]
    simp only [BitVec.and_self,Refine.testFlags_SF]
    exact ⟨_,rfl,⟨h.sp,h.r14,h.r15,h.ctrl⟩⟩
  obtain ⟨w,jump,reg⟩ := neg
  have zero : ∃ u, (block 15 Fn.fopen.b15 w m []).blockStep image=.next (block 12 Fn.fopen.b12 u m []) ∧
      Remain c u ∧ word u 2=0 := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b15_eval]
    exact ⟨_,rfl,⟨reg.sp,reg.r14,reg.r15,reg.ctrl⟩,rfl⟩
  obtain ⟨u,step,r,dx⟩ := zero
  obtain ⟨o,ep,abi,val,mem⟩ := finish f ret r
  exact ⟨o,(StepsLe.blockAt lookup jump (n:=4) (by decide)).exec ((StepsLe.blockAt lookup step (n:=2) (by decide)).exec ep),
    abi,val.trans dx,mem⟩

abbrev fd (token : Bool) : Ptr := if token then 4 else 3
abbrev childPC : Ptr := 0x40883e
abbrev childMem (c : Call) (m : KernelData) := memStore m (slot c (6 : Slot)) childPC

structure Child (c inner : Call) (m : KernelData) (token : Bool) : Prop where
  ptr : word inner.args 6=OpenEntry.mode c
  descriptor : word inner.args 7=fd token
  bp : word inner.args 5=fd token
  sp : inner.rsp=slot c (6 : Slot)
  mem : inner.mem=childMem c m
  r14 : word inner.args 14=word c.args 14
  r15 : word inner.args 15=word c.args 15
  ctrl : savedControls inner.args=savedControls c.args

theorem dispatch {c m v token} (r : Saved c v) (ax : word v 0=fd token) (write : Writable code m (slot c (6 : Slot)) 8)
    (s : List (Frame KernelData)) :
    ∃ inner t, Thread.enterFn image "__fdopen" inner.args inner.mem (.call "fopen" 11 (some ⟨64,childPC⟩)::s)=some t ∧
      StepsLe image 9 (block 6 Fn.fopen.b6 v m s) t ∧ Child c inner m token := by
  have pos : ∃ w, (block 6 Fn.fopen.b6 v m s).blockStep image=.next (block 7 Fn.fopen.b7 w m s) ∧
      Saved c w ∧ word w 5=fd token ∧ word w 8=fd token := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b6_eval]; unfold word at ax; rw [ax]
    cases token <;> simp only [fd,Bool.false_eq_true,↓reduceIte,BitVec.and_self,Refine.testFlags_SF]
    all_goals exact ⟨_,rfl,⟨⟨r.sp,r.r14,r.r15,r.ctrl⟩,r.mode,r.r12,r.flags⟩,rfl,rfl⟩
  obtain ⟨w,branch,r',bp,id⟩ := pos
  have skip : ∃ u, (block 7 Fn.fopen.b7 w m s).blockStep image=.next (block 10 Fn.fopen.b10 u m s) ∧
      Saved c u ∧ word u 5=fd token ∧ word u 8=fd token := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b7_eval]
    have flags : Value.get 64 w[13]=0 := r'.flags
    rw [flags]
    exact ⟨_,rfl,⟨⟨r'.sp,r'.r14,r'.r15,r'.ctrl⟩,r'.mode,r'.r12,rfl⟩,bp,id⟩
  obtain ⟨u,go,reg,bp',id'⟩ := skip
  have atLink : Value.get 64 u[4]-8=slot c (6 : Slot) := by change word u 4-8=_; rw [reg.sp]; unfold slot; dsimp; bv_omega
  have jump : ∃ args, (block 10 Fn.fopen.b10 u m s).blockStep image=.ofOption (Thread.enterFn image "__fdopen" args
      (childMem c m) (.call "fopen" 11 (some ⟨64,childPC⟩)::s)) ∧ Child c ⟨args,childMem c m⟩ m token := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b10_eval,atLink,image_code,ite_eq_left write]
    unfold word at id'; rw [id']
    refine ⟨_,rfl,⟨reg.mode,?_,bp',rfl,rfl,reg.r14,reg.r15,reg.ctrl⟩⟩
    cases token <;> rfl
  obtain ⟨args,call_,child⟩ := jump
  have entered : ∃ t, Thread.enterFn image "__fdopen" args (childMem c m) (.call "fopen" 11 (some ⟨64,childPC⟩)::s)=some t := by
    change ∃ t, Thread.enterFn image (OpenEntry.name true) _ _ _=some t
    rw [Thread.enterFn_of_func (OpenEntry.lookup true)]; exact ⟨_,rfl⟩
  obtain ⟨t,ent⟩ := entered; rw [ent] at call_
  exact ⟨⟨args,childMem c m⟩,t,ent,(StepsLe.blockAt lookup branch (n:=4) (by decide)).trans
    ((StepsLe.blockAt lookup go (n:=2) (by decide)).trans (StepsLe.blockAt lookup call_ (n:=3) (by decide))),child⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fopen

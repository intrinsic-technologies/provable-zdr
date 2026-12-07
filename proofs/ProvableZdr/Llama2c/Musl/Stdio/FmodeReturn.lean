import ProvableZdr.Llama2c.Musl.Stdio.FmodeCalls

namespace ProvableZdr.Llama2c.Musl.Stdio.Fmode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev finalMem (c : Call) := afterMem c .cloexec

theorem noFlags {c} (h : Layout c) {v} (sp : word v 4=slot c (3 : Slot)) (ax : word v 0=0) (regs : Saved c .cloexec v) :
    ∃ w, StepsLe image 8 (block 4 Fn.__fmodeflags.b4 v (finalMem c)) (block 7 Fn.__fmodeflags.b7 w (finalMem c)) ∧
      word w 4=slot c (3 : Slot) ∧ Saved c .cloexec w := by
  have literals := h.savedLiterals (afterSearch c .cloexec)
  have rd : Readable (finalMem c) (mode c) 1 := literals.modeRead.sub (Nat.le_refl _) (by omega)
  have bp : Value.get 64 v[5]=mode c := regs.bp
  have bx : Value.get 64 v[3]=0 := regs.bx
  have head : memLoad (finalMem c) (mode c) 8=114 := literals.readMode
  have step : ∃ w, (block 4 Fn.__fmodeflags.b4 v (finalMem c)).blockStep image=.next (block 7 Fn.__fmodeflags.b7 w (finalMem c)) ∧
      word w 4=slot c (3 : Slot) ∧ Saved c .cloexec w := by
    rw [Thread.blockStep_enter lookup,Fn.__fmodeflags.b4_eval,bp,ite_eq_left rd,head]
    unfold word at ax; rw [ax,bx]
    simp only [cmpSpec_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.__fmodeflags.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,sp,⟨rfl,regs.bp,regs.r12,regs.r13,regs.r14,regs.r15,regs.ctrl⟩⟩
  obtain ⟨w,go,post⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by decide),post⟩

theorem finish {c} (h : Layout c) (ret : c.Returnable) {v} (sp : word v 4=slot c (3 : Slot)) (regs : Saved c .cloexec v) :
    ∃ o, ExecWithin image 5 (block 7 Fn.__fmodeflags.b7 v (finalMem c)) o ∧
      c.Returns o ∧ word o.values 0=0 ∧ o.store=finalMem c := by
  let xs := afterSearch c .cloexec
  have nz : ∀ a ∈ xs, a.1≠0 := by simp +decide [xs,afterSearch,before,initial,stores]
  have seen (i : Slot) := save_load c h.room i xs c.mem rfl nz
  have top : slot c (0 : Slot)=c.rsp := by simp [slot]
  have outer : memLoad (finalMem c) c.rsp 64=c.ret := by
    have here := seen 0; rw [top] at here; exact here
  have bp : memLoad (finalMem c) (slot c (1 : Slot)) 64=word c.args 5 := seen 1
  have bx : memLoad (finalMem c) (slot c (2 : Slot)) 64=word c.args 3 := seen 2
  have f := save_kept c xs c.mem
  have rd (i : Slot) : Readable (finalMem c) (slot c i) 8 := f.readable (h.room.read i)
  have at2 : Value.get 64 v[4]+8=slot c (2 : Slot) := by change word v 4+8=_; rw [sp]; unfold slot; dsimp; bv_omega
  have at1 : Value.get 64 v[4]+16=slot c (1 : Slot) := by change word v 4+16=_; rw [sp]; unfold slot; dsimp; bv_omega
  have at0 : Value.get 64 v[4]+24=c.rsp := by change word v 4+24=_; rw [sp]; unfold slot; dsimp; bv_omega
  have old : Value.get 64 v[3]=0 := regs.bx
  have done_ : ∃ o, (block 7 Fn.__fmodeflags.b7 v (finalMem c)).blockStep image=.done o ∧
      c.Returns o ∧ word o.values 0=0 ∧ o.store=finalMem c := by
    rw [Thread.blockStep_enter lookup,Fn.__fmodeflags.b7_eval,at2,at1,at0,ite_eq_left (rd 2),ite_eq_left (rd 1),
      outer,ite_eq_left (And.intro (f.readable ret.1) ret.2),old]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,by change word v 4+32=c.rsp+8; rw [sp]; unfold slot; dsimp; bv_omega,
      bx,bp,regs.r12,regs.r13,regs.r14,regs.r15,regs.ctrl⟩,rfl,rfl⟩
  obtain ⟨o,z,post⟩ := done_
  exact ⟨o,ExecWithin.doneAt lookup z (by decide),post⟩

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Layout c ∧ c.Returnable
  post c o := c.Returns o ∧ word o.values 0=0 ∧ o.store=finalMem c

/-- musl decodes the release mode rb as O_RDONLY after three unsuccessful searches. -/
theorem within : SatisfiesWithin image "__fmodeflags" spec (fun _ => 238) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,h,ret⟩
  obtain ⟨v,first,sp,ax,saved⟩ := plus h
  obtain ⟨w,flags,sp',saved'⟩ := readMode h sp ax saved
  obtain ⟨u,second,sp'',ax'',saved''⟩ := exclusive h sp' saved'
  obtain ⟨a,third,stack,zero,held⟩ := cloexec h sp'' ax'' saved''
  obtain ⟨b,choose,stack',held'⟩ := noFlags h stack zero held
  obtain ⟨o,end_,post⟩ := finish h ret stack' held'
  refine ⟨_,o,?_,first.exec (flags.exec (second.exec (third.exec (choose.exec end_)))),post⟩
  rw [Thread.enterFn_of_func lookup]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fmode

import ProvableZdr.Llama2c.Musl.Stdio.FdopenSearch

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Live (c : Call) (p : Ptr) (v : Regs) : Prop extends Registers c v where
  bx : word v 3=p

theorem Live.kept {c p v w} (r : Live c p v) (sp : word w 4=word v 4) (save : CalleeSavedKept v w) :
    Live c p w := ⟨r.toRegisters.kept save (sp.trans r.sp),save.1.trans r.bx⟩

/-- With '+' absent, the first byte of "rb" selects musl's no-write flag. -/
theorem setFlags {c m p v} (r : Live c p v) (ax : word v 0=0) (l : ModeSearch.Literals m (mode c))
    (wr : Writable code m p 4) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 8 (block 6 Fn.__fdopen.b6 v m s) (block 7 Fn.__fdopen.b7 w (memStore m p (8 : BitVec 32)) s) ∧
      Live c p w := by
  have branch : ∃ u, (block 6 Fn.__fdopen.b6 v m s).blockStep image=.next (block 25 Fn.__fdopen.b25 u m s) ∧ Live c p u := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b6_eval]; unfold word at ax; rw [ax]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.__fdopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,r.kept rfl (CalleeSavedKept.refl _)⟩
  obtain ⟨u,go,reg⟩ := branch
  have rd : Readable m (mode c) 1 := l.modeRead.sub (Nat.le_refl _) (by omega)
  have bp : Value.get 64 u[5]=mode c := reg.mode
  have bx : Value.get 64 u[3]=p := reg.bx
  have store : ∃ w, (block 25 Fn.__fdopen.b25 u m s).blockStep image=.next (block 7 Fn.__fdopen.b7 w (memStore m p (8 : BitVec 32)) s) ∧ Live c p w := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b25_eval,bp,bx,ite_eq_left rd,image_code,ite_eq_left wr,l.readMode]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fdopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,reg.kept rfl (CalleeSavedKept.refl _)⟩
  obtain ⟨w,go',reg'⟩ := store
  exact ⟨w,(StepsLe.blockAt lookup go (n:=2) (by decide)).trans (StepsLe.blockAt lookup go' (n:=6) (by decide)),reg'⟩

/-- Neither close-on-exec nor append is requested. The actual branches skip
both fcntl paths and load the new FILE's flags before initializing its fields. -/
theorem readFlags {c m p v} (r : Live c p v) (ax : word v 0=0) (l : ModeSearch.Literals m (mode c))
    (rd : Readable m p 4) (flags : memLoad m p 32=8) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 5 (block 8 Fn.__fdopen.b8 v m s) (block 13 Fn.__fdopen.b13 w m s) ∧ Live c p w ∧ word w 0=8 := by
  have noE : ∃ u, (block 8 Fn.__fdopen.b8 v m s).blockStep image=.next (block 11 Fn.__fdopen.b11 u m s) ∧ Live c p u := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b8_eval]; unfold word at ax; rw [ax]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.__fdopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,r.kept rfl (CalleeSavedKept.refl _)⟩
  obtain ⟨u,go,reg⟩ := noE
  have modeRd : Readable m (mode c) 1 := l.modeRead.sub (Nat.le_refl _) (by omega)
  have bp : Value.get 64 u[5]=mode c := reg.mode
  have noA : ∃ w, (block 11 Fn.__fdopen.b11 u m s).blockStep image=.next (block 12 Fn.__fdopen.b12 w m s) ∧ Live c p w := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b11_eval,bp,ite_eq_left modeRd,l.readMode]
    simp only [cmpSpec_ZF]
    exact ⟨_,rfl,reg.kept rfl (CalleeSavedKept.refl _)⟩
  obtain ⟨w,go',reg'⟩ := noA
  have bx : Value.get 64 w[3]=p := reg'.bx
  have read : ∃ t, (block 12 Fn.__fdopen.b12 w m s).blockStep image=.next (block 13 Fn.__fdopen.b13 t m s) ∧
      Live c p t ∧ word t 0=8 := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b12_eval,bx,ite_eq_left rd,flags]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fdopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,reg'.kept rfl (CalleeSavedKept.refl _),rfl⟩
  obtain ⟨t,go'',reg'',ax'⟩ := read
  exact ⟨t,(StepsLe.blockAt lookup go (n:=2) (by decide)).trans ((StepsLe.blockAt lookup go' (n:=2) (by decide)).trans
    (StepsLe.blockAt lookup go'' (n:=1) (by decide))),reg'',ax'⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen

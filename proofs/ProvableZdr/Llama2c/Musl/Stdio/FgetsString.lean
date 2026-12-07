import ProvableZdr.Llama2c.Musl.Stdio.FgetsFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem ExitFrame.kept {c m out W} (h : ExitFrame c m) (writes : KeptBytes m out W)
    (away : ∀ i : Slot, i.val ≤ 6 → ∀ r ∈ W, Apart m (slot c i) 8 r.1 r.2) : ExitFrame c out :=
  ⟨fun i hi => writes.readable (h.read i hi),fun i hi =>
    (writes.load (h.read i hi).1 (away i hi)).trans (h.saved i hi),h.low⟩

/-- Musl terminates a successful read at the current output pointer, skips
the unlock call on the single-threaded path and returns the original buffer. -/
theorem terminate {c v m} (regs : Registers c v) (frame : ExitFrame c m) (nonnull : dest c ≠ 0)
    (end_ : Ptr) (nx : word v 12 = end_) (writable : Writable code m end_ 1)
    (apart : ∀ i : Slot, i.val ≤ 6 → Apart m (slot c i) 8 end_ 1) :
    ∃ o, ExecWithin image 14 (block 22 Fn.fgets.b22 v m) o ∧
      c.Returns o ∧ word o.values 0 = dest c ∧ o.store = memStore m end_ (0 : BitVec 8) := by
  let out := memStore m end_ (0 : BitVec 8)
  have test_ : ∃ w, (block 22 Fn.fgets.b22 v m).blockStep image = .next (block 23 Fn.fgets.b23 w m) ∧
      Registers c w ∧ word w 12 = end_ := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b22_eval]
    have ptr : Value.get 64 v[13] = dest c := regs.dest
    simp only [ptr,BitVec.and_self,testFlags,Option.getD_some,beq_iff_eq,nonnull,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨regs.file,regs.sp,regs.dest,regs.lock,regs.ctrl⟩,nx⟩
  obtain ⟨w,test_,wf,wn⟩ := test_
  have zero : ∃ u, (block 23 Fn.fgets.b23 w m).blockStep image = .next (block 24 Fn.fgets.b24 u out) ∧ Registers c u := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b23_eval]
    change Value.get 64 w[12] = end_ at wn
    rw [wn,image_code,ite_eq_left writable]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨wf.file,wf.sp,wf.dest,wf.lock,wf.ctrl⟩⟩
  obtain ⟨u,zero,uf⟩ := zero
  have result : ∃ x, (block 24 Fn.fgets.b24 u out).blockStep image = .next (block 25 Fn.fgets.b25 x out) ∧
      word x 4 = c.rsp-72 ∧ word x 14 = 0 ∧ savedControls x = savedControls c.args ∧ word x 0 = dest c := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b24_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,uf.sp,uf.lock,uf.ctrl,uf.dest⟩
  obtain ⟨x,result,sp,lock,ctrl,val⟩ := result
  have skip : ∃ y, (block 25 Fn.fgets.b25 x out).blockStep image = .next (block 26 Fn.fgets.b26 y out) ∧
      word y 4 = c.rsp-72 ∧ savedControls y = savedControls c.args ∧ word y 0 = dest c := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b25_eval]
    unfold word at lock; rw [lock]
    change ∃ y, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,sp,ctrl,val⟩
  obtain ⟨y,skip,sp,ctrl,val⟩ := skip
  have updated : ExitFrame c out := frame.kept (KeptBytes.store ..) (fun i hi _ hr => by
    obtain rfl := List.mem_singleton.mp hr; exact apart i hi)
  obtain ⟨o,path,abi,rc,store⟩ := epilogue updated sp ctrl
  exact ⟨o,ExecWithin.step lookup (N:=2) (by decide) (by decide) test_
    (ExecWithin.step lookup (N:=1) (by decide) (by decide) zero
    (ExecWithin.step lookup (N:=1) (by decide) (by decide) result
    (ExecWithin.step lookup (N:=2) (by decide) (by decide) skip path))),abi,rc.trans val,store⟩

/-- On the first iteration the destination is still the base of the caller's
buffer. After the unsigned __uflow result, copy it and test it against LF. -/
theorem head {c v m} (regs : Registers c v) (pos : word v 12 = dest c) (left : word v 15 = 511)
    (byte : UInt8) (value : word v 0 = byte.toBitVec.setWidth 64) (write : Writable code m (dest c) 1) :
    let newStore := memStore m (dest c) byte.toBitVec
    ∃ w, StepsLe image 11 (block 29 Fn.fgets.b29 v m)
      (if byte = 10 then block 22 Fn.fgets.b22 w newStore else block 17 Fn.fgets.b17 w newStore) ∧
      Registers c w ∧ word w 12 = dest c+1 ∧ word w 15 = 510 := by
  dsimp only
  let k := memStore m (dest c) byte.toBitVec
  have positive : ∃ x, (block 29 Fn.fgets.b29 v m).blockStep image = .next (block 30 Fn.fgets.b30 x m) ∧
      Registers c x ∧ word x 0 = word v 0 ∧ word x 12 = dest c ∧ word x 15 = 511 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b29_eval]
    have bit : ((Value.get 64 v[0]).setWidth 32).msb = false := by
      change ((word v 0).setWidth 32).msb = false; rw [value]; simp [BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.and_self,testFlags,Option.getD_some,bit,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨regs.file,regs.sp,regs.dest,regs.lock,regs.ctrl⟩,rfl,pos,left⟩
  obtain ⟨x,positive,xf,ax,xp,xn⟩ := positive
  have move : ∃ y, (block 30 Fn.fgets.b30 x m).blockStep image = .next (block 15 Fn.fgets.b15 y m) ∧
      Registers c y ∧ word y 0 = word v 0 ∧ word y 2 = dest c ∧ word y 15 = 511 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b30_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨xf.file,xf.sp,xf.dest,xf.lock,xf.ctrl⟩,ax,xp,xn⟩
  obtain ⟨y,move,yf,ay,yp,yn⟩ := move
  have copy : ∃ z, (block 15 Fn.fgets.b15 y m).blockStep image = .next
      (if byte = 10 then block 22 Fn.fgets.b22 z k else block 16 Fn.fgets.b16 z k) ∧
      Registers c z ∧ word z 12 = dest c+1 ∧ word z 15 = 510 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b15_eval]
    have bits : (Value.get 64 y[0]).setWidth 8 = byte.toBitVec := by
      change (word y 0).setWidth 8 = _; rw [ay,value]; simp
    change Value.get 64 y[2] = dest c at yp
    change Value.get 64 y[15] = 511 at yn
    dsimp only; rw [yp,image_code,ite_eq_left write,bits,yn]
    have iff : (byte.toBitVec == (10 : BitVec 8)) = decide (byte = 10) := by rfl
    simp only [cmpSpec_ZF,iff,decide_eq_true_eq]
    by_cases lf : byte = 10
    · simp only [ite_eq_left lf,Thread.transfer_jump_local,Thread.enter_of_func lookup,
        Fn.fgets.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨?_,?step,?_⟩
      case step => rfl
      exact ⟨⟨yf.file,yf.sp,yf.dest,yf.lock,yf.ctrl⟩,rfl,rfl⟩
    · simp only [ite_eq_right lf,Thread.transfer_jump_local,Thread.enter_of_func lookup,
        Fn.fgets.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨?_,?step,?_⟩
      case step => rfl
      exact ⟨⟨yf.file,yf.sp,yf.dest,yf.lock,yf.ctrl⟩,rfl,rfl⟩
  obtain ⟨z,copy,zf,zp,zn⟩ := copy
  have route := ((StepsLe.blockAt lookup positive (by decide : max 1 (Fn.fgets.counts 29).length ≤ 2)).trans
    (StepsLe.blockAt lookup move (by decide : max 1 (Fn.fgets.counts 30).length ≤ 2))).trans
    (StepsLe.blockAt lookup copy (by decide : max 1 (Fn.fgets.counts 15).length ≤ 5))
  by_cases lf : byte = 10
  · simp only [ite_eq_left lf] at route ⊢
    exact ⟨z,route.mono (by decide),zf,zp,zn⟩
  · simp only [ite_eq_right lf] at route ⊢
    have again : ∃ u, (block 16 Fn.fgets.b16 z k).blockStep image = .next (block 17 Fn.fgets.b17 u k) ∧
        Registers c u ∧ word u 12 = dest c+1 ∧ word u 15 = 510 := by
      rw [Thread.blockStep_enter lookup,Fn.fgets.b16_eval]
      unfold word at zn; rw [zn]
      change ∃ u, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨zf.file,zf.sp,zf.dest,zf.lock,zf.ctrl⟩,zp,zn⟩
    obtain ⟨u,again,good⟩ := again
    exact ⟨u,route.trans (StepsLe.blockAt lookup again (by decide : max 1 (Fn.fgets.counts 16).length ≤ 2)),good⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fgets

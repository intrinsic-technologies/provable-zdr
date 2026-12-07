import ProvableZdr.Llama2c.Musl.Stdio.WriteComplete

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords

def failed (c : Call) (m : KernelData) :=
  let p := file c
  memStore (memStore (memStore m p (memLoad m p 32 ||| 32)) (p+56) (0 : Ptr)) (p+32) (0 : BitVec 128)

private noncomputable abbrev errorSite (n : Ptr) (v : Regs) (m : KernelData) :=
  if n.setWidth 32=2 then block 6 Fn.__stdio_write.b6 v m [] else block 8 Fn.__stdio_write.b8 v m []

/-- An error marks F_ERR and clears the output window. If only the caller's
vector remains, the callback subtracts its unconsumed length from the original count. -/
theorem failure {c address n remain v m} (live : Loop c address n remain v) (room : FileRoom c m)
    (readLen : n.setWidth 32≠2 → Readable (failed c m) (address+8) 8) :
    ∃ o, ExecWithin image 18 (block 7 Fn.__stdio_write.b7 v m []) o ∧ c.Returns o ∧
      word o.values 0=(if n.setWidth 32=2 then 0 else count c-memLoad (failed c m) (address+8) 64) ∧
      o.store=failed c m ∧ KeptBytes m o.store [(file c,232)] := by
  let p := file c
  have f := room.fileAccess
  have k₁ := f.storeField (KeptBytes.refl m [(p,232)]) 0 32 (memLoad m p 32 ||| 32) (by decide) (by decide)
  change KeptBytes m (memStore m (p+0) (memLoad m p 32 ||| 32)) [(p,232)] at k₁
  rw [show p+0=p by bv_omega] at k₁
  have k₂ := f.storeField k₁ 56 64 (0 : Ptr) (by decide) (by decide)
  have all_ : KeptBytes m (failed c m) [(p,232)] := f.storeField k₂ 32 128 0 (by decide) (by decide)
  have restored := room.restore all_
  have owner : Value.get 64 v[15]=p := live.owner
  have bx : Value.get 64 v[3]=n := live.n32
  have flag : Writable code m p 4 := by simpa using f.writeAt 0 4 (by decide) (by decide)
  have mark : ∃ x, (block 7 Fn.__stdio_write.b7 v m []).blockStep image=.next (errorSite n x (failed c m)) ∧
      word x 0=0 ∧ word x 13=address ∧ word x 4=c.rsp-104 ∧ savedControls x=savedControls c.args := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b7_eval]; dsimp only
    simp only [owner,bx,image_code,writable_memStore_iff,flag,↓reduceIte]
    erw [ite_eq_left (f.writeAt 56 8 (by decide) (by decide)),ite_eq_left (f.writeAt 32 16 (by decide) (by decide))]
    simp only [cmpSpec_ZF,beq_iff_eq]
    by_cases two : n.setWidth 32=2
    all_goals
      simp only [errorSite,two,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_write.ir,
        Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,rfl,live.iov,live.sp,live.controls⟩
  obtain ⟨x,mark,zero,ptr,stack,ctrl⟩ := mark
  have first := StepsLe.blockAt lookup mark (by decide : max 1 (Fn.__stdio_write.counts 7).length≤7)
  by_cases two : n.setWidth 32=2
  · simp only [errorSite,two,↓reduceIte] at first ⊢
    obtain ⟨o,fin,ret,val,mem⟩ := epilogue stack ctrl restored
    exact ⟨o,(first.exec fin).mono (by decide),ret,val.trans zero,mem,mem ▸ all_⟩
  · simp only [errorSite,two,↓reduceIte] at first ⊢
    have off : c.rsp-104+8=c.rsp-96 := by bv_omega
    have step : ∃ w, (block 8 Fn.__stdio_write.b8 x (failed c m) []).blockStep image=.next (block 6 Fn.__stdio_write.b6 w (failed c m) []) ∧
        word w 0=count c-memLoad (failed c m) (address+8) 64 ∧ word w 4=c.rsp-104 ∧ savedControls w=savedControls c.args := by
      rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b8_eval]
      unfold word at stack ptr
      simp only [stack,ptr,off]
      erw [ite_eq_left (restored.read 12),ite_eq_left (readLen two)]
      simp only [restored.length,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_write.ir,
        Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,rfl,stack,ctrl⟩
    obtain ⟨w,g,val,sp,sc⟩ := step
    obtain ⟨o,fin,ret,rc,mem⟩ := epilogue sp sc restored
    exact ⟨o,((first.trans (StepsLe.blockAt lookup g (by decide : max 1 (Fn.__stdio_write.counts 8).length≤3))).exec fin),
      ret,rc.trans val,mem,mem ▸ all_⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest

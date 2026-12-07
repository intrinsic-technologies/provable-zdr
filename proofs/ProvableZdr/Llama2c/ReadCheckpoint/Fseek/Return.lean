import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Child

/-! After the seek callback: a nonnegative result clears `F_EOF` and the read window, restores
the three saved registers and returns zero. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.Fseek
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

abbrev Out := CFG.Output Value KernelData Reg.count

/-- The FILE after a successful seek: `F_EOF` cleared, `rpos = rend = 0`. -/
def final (c : Call) (m : KernelData) :=
  memStore (memStore m (fp c) (memLoad m (fp c) 32 &&& 4294967279)) (fp c+8) (0 : BitVec 128)

/-- The saved words and the return StackWords.slot, read back at block 8. -/
structure Back (c : Call) (m : KernelData) : Prop where
  r3 : Readable m (c.rsp-24) 8
  r2 : Readable m (c.rsp-24+8) 8
  r1 : Readable m (c.rsp-24+16) 8
  r0 : Readable m (c.rsp-24+24) 8
  v3 : memLoad m (c.rsp-24) 64=word c.args 3
  v2 : memLoad m (c.rsp-24+8) 64=word c.args 5
  v1 : memLoad m (c.rsp-24+16) 64=word c.args 12
  v0 : memLoad m (c.rsp-24+24) 64=c.ret
  low : c.ret.toNat<Memory.userLimit

set_option maxHeartbeats 650000 in
theorem finish {c v m} (r : Live c v) (pos : (word v 0).msb=false)
    (wf : Writable image.code m (fp c) 4)
    (w8 : Writable image.code (memStore m (fp c) (memLoad m (fp c) 32 &&& 4294967279)) (fp c+8) 16)
    (back : Back c (final c m)) :
    ∃ o, ExecWithin image 12 (block 6 Fn.__fseeko_unlocked.b6 v m) o ∧
      c.Returns o ∧ word o.values 0=0 ∧ o.store=final c m := by
  change (Value.get 64 v[0]).msb=false at pos
  have s6 : ∃ w, (block 6 Fn.__fseeko_unlocked.b6 v m).blockStep image=.next (block 7 Fn.__fseeko_unlocked.b7 w m) ∧
      Live c w ∧ Value.get 128 w[23]=0 := by
    rw [Thread.blockStep_enter lookup,Fn.__fseeko_unlocked.b6_eval]
    simp only [BitVec.and_self,Refine.testFlags_SF,pos,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.__fseeko_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.whence,r.offset,r.r13,r.r14,r.r15,r.ctrl⟩,rfl⟩
  obtain ⟨w,go6,rw',x0⟩ := s6
  have s7 : ∃ u, (block 7 Fn.__fseeko_unlocked.b7 w m).blockStep image=.next (block 8 Fn.__fseeko_unlocked.b8 u (final c m)) ∧
      Live c u ∧ word u 0=0 := by
    have file : Value.get 64 w[3]=fp c := rw'.file
    rw [Thread.blockStep_enter lookup,Fn.__fseeko_unlocked.b7_eval,file]
    dsimp only
    rw [ite_eq_left wf,ite_eq_left w8,x0]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fseeko_unlocked.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rw'.sp,rw'.file,rw'.whence,rw'.offset,rw'.r13,rw'.r14,rw'.r15,rw'.ctrl⟩,rfl⟩
  obtain ⟨u,go7,ru,u0⟩ := s7
  have s8 : ∃ o, (block 8 Fn.__fseeko_unlocked.b8 u (final c m)).blockStep image=.done o ∧
      c.Returns o ∧ word o.values 0=0 ∧ o.store=final c m := by
    have sp : Value.get 64 u[4]=c.rsp-24 := ru.sp
    rw [Thread.blockStep_enter lookup,Fn.__fseeko_unlocked.b8_eval,sp]
    simp only [back.r3,back.r2,back.r1,back.r0,back.v0,back.low,and_self,↓reduceIte,Thread.transfer_returned,
      Thread.ret_nil]
    refine ⟨_,rfl,⟨rfl,?_,back.v3,back.v2,back.v1,ru.r13,ru.r14,ru.r15,ru.ctrl⟩,u0,rfl⟩
    change c.rsp-24+32=c.rsp+8; bv_omega
  obtain ⟨o,done8,post⟩ := s8
  refine ⟨o,?_,post⟩
  exact (((StepsLe.blockAt lookup go6 (by decide : max 1 (Fn.__fseeko_unlocked.counts 6).length≤4)).trans
    (StepsLe.blockAt lookup go7 (by decide : max 1 (Fn.__fseeko_unlocked.counts 7).length≤4))).exec
    (ExecWithin.doneAt lookup done8 (by decide : ((Fn.__fseeko_unlocked.ir place___fseeko_unlocked).counts 8).length≤4))).mono
    (by decide)

end ProvableZdr.Llama2c.ReadCheckpoint.Fseek

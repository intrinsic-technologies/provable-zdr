import ProvableZdr.Llama2c.Musl.Stdio.PrintEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxHeartbeats 800000 in
theorem dispatch {c v} (h : Entry c) (x : Bool) (r : Live c v) (s : List (Frame KernelData)) :
    ∃ inner, Child c x inner ∧ (callBlock x v (pushed c x) s).blockStep image=
      .ofOption (Thread.enterFn image "vfprintf" inner.args inner.mem (frames x s)) := by
  have addr {off : Nat} (idx : Slot) (sum : 8*idx.val+off=216) : Value.get 64 v[4]+BitVec.ofNat 64 off=slot c idx := by
    change word v 4+BitVec.ofNat 64 off=_; rw [r.stack]; unfold slot
    have eq := congrArg (BitVec.ofNat 64) sum
    rw [BitVec.ofNat_add] at eq; bv_omega
  have apEq : Value.get 64 v[4]+8=ap c := addr 26 (by decide : 8*(26 : Slot).val+8=216)
  have next : Value.get 64 v[4]+16=slot c (25 : Slot) := addr 25 (by decide : 8*(25 : Slot).val+16=216)
  have float : Value.get 64 v[4]+12=fpSlot c := by change word v 4+12=_; rw [r.stack]; unfold fpSlot ap slot; dsimp; bv_omega
  have area : Value.get 64 v[4]+32=saveArea c := addr 23 (by decide : 8*(23 : Slot).val+32=216)
  have base : Value.get 64 v[4]+24=slot c (24 : Slot) := addr 24 (by decide : 8*(24 : Slot).val+24=216)
  have overflow : Value.get 64 v[4]+224=c.rsp+8 := by change word v 4+224=_; rw [r.stack]; bv_omega
  have link : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.stack]; unfold childSlot slot; dsimp; bv_omega
  have fr := save_kept c (registerSpills c x) c.mem
  have w0 := fr.writable h.gpWrite
  have w1 := fr.writable (h.room.write 25 (by decide))
  have w2 := fr.writable h.fpWrite
  have w3 := fr.writable (h.room.write 24 (by decide))
  have w4 := fr.writable (h.room.write 28 (by decide))
  cases x
  all_goals
    rw [Thread.blockStep_enter (lookup _)]
    simp only [Bool.false_eq_true,↓reduceIte]
    first | rw [Fn.printf.b2_eval] | rw [Fn.fprintf.b2_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff,apEq,next,float,area,base,overflow,link]
    erw [ite_eq_left w0,ite_eq_left w1,ite_eq_left w2,ite_eq_left w3,ite_eq_left w4]
    refine ⟨⟨_,_⟩,?_,rfl⟩
  · refine ⟨rfl,?_,r.di,rfl,r.saved,rfl⟩
    change place_printf.pc Fn.printf.code 21+7+(place_printf.rel32 Fn.printf.code 0).signExtend 64=stdout
    decide +kernel
  · exact ⟨rfl,r.di,r.si,rfl,r.saved,rfl⟩

theorem route {c} (h : Entry c) (x : Bool) (s : List (Frame KernelData)) :
    ∃ t inner, Thread.enterFn image (name x) c.args c.mem s=some t ∧ Child c x inner ∧
      ∀ u, Thread.enterFn image "vfprintf" inner.args inner.mem (frames x s)=some u → StepsLe image 18 t u := by
  obtain ⟨t,v,start,front,r⟩ := enter h x s
  obtain ⟨inner,child,go⟩ := dispatch h x r s
  refine ⟨t,inner,start,child,?_⟩
  intro u entered; rw [entered] at go
  exact front.trans (StepsLe.blockAt (lookup x) go (by cases x <;> decide : max 1 ((ir x).counts 2).length≤10))

theorem Child.retStep {c x inner o} (h : Entry c) (child : Child c x inner) (abi : inner.Returns o) (s : List (Frame KernelData)) :
    Thread.ret image (frames x s) o=.next (retBlock x o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) (child.guard h))
  unfold frames; rw [Thread.ret_call,tag,ite_eq_left (by cases x <;> decide),Thread.enter_of_func (lookup x)]; cases x <;> rfl

theorem finish {c x inner mid} (child : Child c x inner) (abi : inner.Returns mid)
    (rd : Readable mid.store c.rsp 8) (ret : memLoad mid.store c.rsp 64=c.ret) (low : c.ret.toNat<Memory.userLimit) :
    ∃ o, ExecWithin image 2 (retBlock x mid.values mid.store []) o ∧
      c.Returns o ∧ word o.values 0=word mid.values 0 ∧ o.store=mid.store := by
  have saved := child.saved.trans abi.2.2
  have addr : Value.get 64 mid.values[4]+216=c.rsp := by change word _ 4+216=_; rw [abi.2.1,child.stack]; unfold childSlot slot; dsimp; bv_omega
  have sp : Value.get 64 mid.values[4]+224=c.rsp+8 := by change word _ 4+224=_; rw [abi.2.1,child.stack]; unfold childSlot slot; dsimp; bv_omega
  have step : ∃ o, (retBlock x mid.values mid.store []).blockStep image=.done o ∧ c.Returns o ∧ word o.values 0=word mid.values 0 ∧ o.store=mid.store := by
    cases x
    all_goals
      rw [Thread.blockStep_enter (lookup _)]
      simp only [Bool.false_eq_true,↓reduceIte]
      first | rw [Fn.printf.b3_eval] | rw [Fn.fprintf.b3_eval]
      rw [addr,ret,ite_eq_left ⟨rd,low⟩,sp]
      simp only [Thread.transfer_returned,Thread.ret_nil]
      exact ⟨_,rfl,⟨rfl,rfl,saved⟩,rfl,rfl⟩
  obtain ⟨o,go,post⟩ := step
  exact ⟨o,ExecWithin.doneAt (lookup x) go (by cases x <;> decide),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.Print

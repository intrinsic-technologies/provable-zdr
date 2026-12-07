import ProvableZdr.Llama2c.Musl.Stdio.OpenValidate
import ProvableZdr.Llama2c.Musl.Stdio.Heap

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev target (fd : Bool) : Sym := if fd then "malloc" else "__fmodeflags"
abbrev calledPC (fd : Bool) : Ptr := if fd then 0x40ebd1 else 0x4087eb
abbrev calledFrame (fd : Bool) : Frame KernelData := Frame.call (name fd) 3 (some (⟨64,calledPC fd⟩ : Value))
abbrev arg (c : Call) (fd : Bool) : Ptr := if fd then BitVec.ofNat 64 allocationBytes else mode c
abbrev callSpills (c : Call) (fd : Bool) := searched c fd ++ [(6,calledPC fd)]
abbrev callMem (c : Call) (fd : Bool) := save c (callSpills c fd) c.mem

structure Live (c : Call) (fd : Bool) (v : Regs) : Prop where
  stack : word v 4=slot c (6 : Slot)
  di : word v 7=arg c fd
  bx : word v 3=OpenEntry.bx c fd
  bp : word v 5=OpenEntry.bp c fd
  r12 : word v 12=(if fd then r12 c true else 2)
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

set_option maxRecDepth 8192 in
theorem calls {c} (h : Entry c) (fd : Bool) (s : List (Frame KernelData)) :
    ∃ t w u, Thread.enterFn image (name fd) c.args c.mem s=some t ∧
      Thread.enterFn image (target fd) w (callMem c fd) (calledFrame fd::s)=some u ∧
      StepsLe image 64 t u ∧ Live c fd w := by
  obtain ⟨t,v,ent,path,stack,regs⟩ := validated h fd s
  let m := save c (searched c fd) c.mem
  have wr := (save_kept c (searched c fd) c.mem).writable (h.room.write 6 (by decide))
  have saveAt : Value.get 64 v[4]-8=slot c (6 : Slot) := by
    change word v 4-8=_; rw [stack]; unfold slot; dsimp; bv_omega
  have step : ∃ w, (nextBlock fd v m s).blockStep image=.ofOption
      (Thread.enterFn image (target fd) w (callMem c fd) (calledFrame fd::s)) ∧ Live c fd w := by
    rw [callMem,callSpills,save_append]
    cases fd
    all_goals rw [Thread.blockStep_enter (lookup _)]
    all_goals simp only [Bool.false_eq_true,↓reduceIte]
    · rw [Fn.fopen.b2_eval,saveAt,image_code,ite_eq_left wr]
      exact ⟨_,rfl,⟨rfl,regs.bx,regs.bx,regs.bp,rfl,regs.r13,regs.r14,regs.r15,regs.ctrl⟩⟩
    · rw [Fn.__fdopen.b2_eval,saveAt,image_code,ite_eq_left wr]
      exact ⟨_,rfl,⟨rfl,rfl,regs.bx,regs.bp,regs.r12,regs.r13,regs.r14,regs.r15,regs.ctrl⟩⟩
  obtain ⟨w,step,live⟩ := step
  have called : ∃ u, Thread.enterFn image (target fd) w (callMem c fd) (calledFrame fd::s)=some u := by
    cases fd
    · have found : image.func "__fmodeflags"=some (Fn.__fmodeflags.ir place___fmodeflags) :=
        Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__fmodeflags.fn,place___fmodeflags⟩)
          (i:=entries.findIdx (fun e => e.fn.name=="__fmodeflags")) rfl
      unfold target; simp only [Bool.false_eq_true,↓reduceIte]
      rw [Thread.enterFn_of_func found]; exact ⟨_,rfl⟩
    · have found : image.func "malloc"=some (Fn.malloc.ir place_malloc) :=
        Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.malloc.fn,place_malloc⟩)
          (i:=entries.findIdx (fun e => e.fn.name=="malloc")) rfl
      unfold target; simp only [↓reduceIte]
      rw [Thread.enterFn_of_func found]; exact ⟨_,rfl⟩
  obtain ⟨u,callee⟩ := called
  rw [callee] at step
  have link := StepsLe.blockAt (lookup fd) step (n:=3) (by cases fd <;> decide)
  exact ⟨t,w,u,ent,callee,path.trans link,live⟩

end ProvableZdr.Llama2c.Musl.Stdio.OpenEntry

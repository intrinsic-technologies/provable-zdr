import ProvableZdr.Llama2c.Musl.Stdio.FreadTimer
import ProvableZdr.Llama2c.BuildTokenizer.CallbackReturn

namespace ProvableZdr.Llama2c.BuildTokenizer.FreadNull
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.Fread

/-- An empty window takes the direct edge to the residual-count guard.
    Fread has written its prologue, lock slot and orientation only. -/
theorem emptyStartFrame {c : Call} (e : Entry c) (ret : c.Returnable) (g : Fread.Layout c c.mem)
    (empty : first c=last c) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "fread" c.args c.mem s=some t ∧
      StepsLe image 32 t (block 10 Fn.fread.b10 w (marked c) s) ∧ Loop c w 0 ∧ Fread.Timer.LiveFrame c (marked c) := by
  obtain ⟨t,v,start,initial,regs⟩ := enter c e s
  obtain ⟨w,step,window⟩ := inspect e regs s
  rw [ite_eq_left empty] at step
  have pushes := Fgets.pushed_frame c
  have mark := markFrame c
  have flagStore : KeptBytes (Fgets.pushed c) (prepared c) (regions c [.flag]) := KeptBytes.store _ _ _
  have after : KeptBytes (Fgets.pushed c) (marked c) (regions c [.flag,.mode]) := flagStore.trans mark
  refine ⟨t,w,start,initial.trans (StepsLe.blockAt lookup step (by decide : max 1 (Fn.fread.counts 2).length≤9)),
    ⟨window.file,window.sp,by rw [window.dest]; bv_omega,by rw [window.remaining]; bv_omega,
      window.items,window.width,window.total,window.df,window.ctrl⟩,?_,(initialFrame c).readable (g.read .flag),?_⟩
  · exact (g.move pushes).exit after (pushedExit e ret) (by intro i; simp)
  · apply ((g.move (prepFrame c)).load (W:=[.mode]) mark .flag 32 rfl (by decide)).trans
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (pushes.writable e.flagWrite)
theorem emptyStart {c : Call} (e : Entry c) (ret : c.Returnable) (g : Fread.Layout c c.mem)
    (empty : first c=last c) (nt : NoArmedTimer c.mem) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "fread" c.args c.mem s=some t ∧
      StepsLe image 32 t (block 10 Fn.fread.b10 w (marked c) s) ∧ Loop c w 0 ∧ LiveFrame c (marked c) := by
  obtain ⟨t,w,en,steps,loop,frame⟩ := emptyStartFrame e ret g empty s
  exact ⟨t,w,en,steps,loop,frame.exit,frame.read,frame.unlocked,
    by obtain ⟨_,eq⟩ := (initialFrame c).eq; rw [eq]; exact nt⟩

structure EmptyInput (c : Call) : Prop where
  entry : Entry c
  ret : c.Returnable
  geometry : Fread.Layout c c.mem
  null : dst c=0
  empty : first c=last c
  quiet : NoArmedTimer c.mem
  room : ModeRoom c (marked c)
  stream : FileRep (marked c) (fp c) .tokenizer
  apart : ApartFrame c (marked c) (modeWrites c)
  callback : ∀ o, ModeResult c (marked c) o → memLoad (marked c) (fp c) 32 &&& 16=0 →
    ∀ x, Loop c x 0 → ∀ inner, DataChild c 0 x o.store inner →
      ∃ a : NullCallback.Activation, a.caller=inner ∧ NullCallback.Ready a ∧ ApartFrame c inner.mem (ReadFile.footprint inner a.buf)

theorem emptyMode {c} (stream : FileRep (marked c) (fp c) .tokenizer) :
    field (marked c) (fp c) 40 64=field (marked c) (fp c) 56 64 ∧
      (memLoad (marked c) (fp c) 32).setWidth 8 &&& 4=0 := by
  refine ⟨stream.noPendingWrite (by decide) (by decide),?_⟩
  have mask : memLoad (marked c) (fp c) 32 &&& ~~~48=8 := by simpa [field,FileKind.baseFlags] using stream.flags
  have bit := congrArg (fun x : BitVec 32 => x.getLsbD 2) mask
  rw [BitVec.getLsbD_and] at bit
  change ((memLoad (marked c) (fp c) 32).getLsbD 2 && true)=false at bit
  simp only [Bool.and_true] at bit
  change (memLoad (marked c) (fp c) 32).setWidth 8 &&& BitVec.twoPow 8 2=_
  rw [BitVec.and_twoPow]; simp only [BitVec.getLsbD_setWidth,bit]; rfl

theorem EmptyInput.mode {c} (e : EmptyInput c) :
    field (marked c) (fp c) 40 64=field (marked c) (fp c) 56 64 ∧
      (memLoad (marked c) (fp c) 32).setWidth 8 &&& 4=0 := emptyMode e.stream

theorem emptyReadPtr {c o} (room : ModeRoom c (marked c)) (stream : FileRep (marked c) (fp c) .tokenizer)
    (apart : ApartFrame c (marked c) (modeWrites c)) (r : ModeResult c (marked c) o) :
    Readable o.store (fp c+64) 8 ∧ memLoad o.store (fp c+64) 64=link "__stdio_read" ∧
    Writable code o.store (childSlot c) 8 ∧ ApartFrame c o.store [(childSlot c,8)] := by
  have state := (r.stream room stream).1
  refine ⟨r.frame.readable (room.file.readAt 64 8 (by decide) (by decide)),state.callbacks.2.2.1,
    r.frame.writable room.linkWrite,?_,?_⟩
  · intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' r.frame.space (apart.saved i hi _ List.mem_cons_self)
  · intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' r.frame.space (apart.lock _ List.mem_cons_self)

theorem EmptyInput.readPtr {c o} (e : EmptyInput c) (r : ModeResult c (marked c) o) :
    Readable o.store (fp c+64) 8 ∧ memLoad o.store (fp c+64) 64=link "__stdio_read" ∧
    Writable code o.store (childSlot c) 8 ∧ ApartFrame c o.store [(childSlot c,8)] := emptyReadPtr e.room e.stream e.apart r

end ProvableZdr.Llama2c.BuildTokenizer.FreadNull

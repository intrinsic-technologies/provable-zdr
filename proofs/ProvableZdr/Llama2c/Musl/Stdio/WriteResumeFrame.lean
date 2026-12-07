import ProvableZdr.Llama2c.Musl.Stdio.WriteVM
import ProvableZdr.Llama2c.Musl.Stdio.WriteError
import LinuxUserProofs.Musl.WrapperCompose

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords

theorem fileAccessOfSpace {a b p} (h : FileAccess a p) (hs : Memory.space b=Memory.space a) : FileAccess b p := by
  refine ⟨⟨h.read.1,Accessible.of_space' hs h.read.2⟩,
    ⟨h.write.1,Accessible.of_space' hs h.write.2.1,fun x hx => Apart.of_space' hs (h.write.2.2 x hx)⟩,?_⟩
  unfold Injective
  rw [hs]; exact h.injective

/-- In addition to the normal epilogue, an initial single-vector failure reads
the saved iov_len at RSP - 64 before subtracting it from the original count. -/
structure ResumeFrame (c : Call) (m : KernelData) : Prop extends FileRoom c m where
  lastLength : memLoad m (slot c (8 : Slot)) 64=count c
  lastApart : Apart m (slot c (8 : Slot)) 8 (file c) 232

theorem ResumeFrame.ofPrepared {c fd m} (input : Input c fd) (low : c.ret.toNat<Memory.userLimit)
    (hs : m.currentSpace?=(prepared c).currentSpace?) (hb : m.backing=(prepared c).backing) : ResumeFrame c m := by
  have factor : Memory.space m=Memory.space (prepared c) := congrArg (·.getD {}) hs
  have view := factor.trans (frame c).space
  have stack := Restore.prepared input low
  have same := Musl.memLoad_of_memory hs hb
  refine ⟨⟨fileAccessOfSpace input.access view,⟨fun i => ⟨(stack.read i).1,Accessible.of_space' factor (stack.read i).2⟩,
    fun i hi => (same _ 64).trans (stack.slots i hi),(same _ 64).trans stack.length,low⟩,
    fun i _ => Apart.of_space' view (input.apart i)⟩,(same _ 64).trans (input.load 8),Apart.of_space' view (input.apart 8)⟩

noncomputable def replyWrites (v : Regs) (m : KernelData) : List Range :=
  if Musl.ErrorResult (word v 0) then normalRanges v m else [(word v 4-8,8)]

theorem ResumeFrame.keep {c m out W} (h : ResumeFrame c m) (f : KeptBytes m out W)
    (apart : ∀ i : Slot, i.val≤6 ∨ i=8 ∨ i=12 → ∀ r∈W,Apart m (slot c i) 8 r.1 r.2) : ResumeFrame c out :=
  ⟨⟨fileAccessOfSpace h.fileAccess f.space,h.stack.keep f (fun i hi => apart i (hi.imp_right Or.inr)),
    fun i hi => Apart.of_space' f.space (h.apart i hi)⟩,
    (f.load (n:=64) (h.stack.read 8).1 (apart 8 (.inr (.inl rfl)))).trans h.lastLength,Apart.of_space' f.space h.lastApart⟩

private theorem callerSlot {c} (one : (iovCount c).setWidth 32≠2) : iovAddr c+8=slot c (8 : Slot) := by
  by_cases empty : pos c=base c
  · simp only [iovAddr,empty,↓reduceIte]; change c.rsp-72+8=c.rsp-64; bv_omega
  · simp only [iovCount,empty,↓reduceIte] at one; exact False.elim (one rfl)

theorem failedFrame {c m} (h : FileAccess m (file c)) : KeptBytes m (failed c m) [(file c,232)] := by
  have flags := h.storeField (KeptBytes.refl m [(file c,232)]) 0 32 (memLoad m (file c) 32 ||| 32) (by decide) (by decide)
  change KeptBytes m (memStore m (file c+0) (memLoad m (file c) 32 ||| 32)) [(file c,232)] at flags
  rw [show file c+0=file c by bv_omega] at flags
  have base := h.storeField flags 56 64 (0 : Ptr) (by decide) (by decide)
  exact h.storeField base 32 128 (0 : BitVec 128) (by decide) (by decide)

/-- The two-vector branch returns zero immediately. The single-vector branch reads
the original length from its iovec even after all three FILE writes. -/
theorem failedCount {c m} (h : ResumeFrame c m) :
    ((iovCount c).setWidth 32≠2 → Readable (failed c m) (iovAddr c+8) 8) ∧
    (if (iovCount c).setWidth 32=2 then 0 else count c-memLoad (failed c m) (iovAddr c+8) 64)=0 := by
  have f := failedFrame h.fileAccess
  constructor
  · intro one; rw [callerSlot one]; exact f.readable (h.stack.read 8)
  · split
    · rfl
    · rename_i one
      have hold := f.load (n:=64) (h.stack.read 8).1 (by intro r hr; rw [List.mem_singleton] at hr; subst r; exact h.lastApart)
      rw [callerSlot one,hold,h.lastLength,BitVec.sub_self]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest

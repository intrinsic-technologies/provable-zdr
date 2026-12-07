import ProvableZdr.Llama2c.BuildTokenizer.ScalarResume
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileStream

namespace ProvableZdr.Llama2c.BuildTokenizer.NullCallback
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ReadRequest Musl.Stdio.ReadFile StackWords

/-- Entry geometry shared by the scalar and vector continuations for a
    null request. Every live stack slot is separate from the FILE buffer. -/
structure Layout (c : Call) (buf : Ptr) : Prop where
  room : Room 8 c
  slots : ∀ i : EpilogueSlot, ∀ r ∈ kernelWrites c buf, Apart c.mem (slot c i) 8 r.1 r.2
  file : ∀ r ∈ kernelWrites c buf, Apart c.mem r.1 r.2 (word c.args 7) 232
  stackFile : ∀ i : EpilogueSlot, Apart c.mem (slot c i) 8 (word c.args 7) 232
  source : Readable c.mem buf 1
  hole : (Memory.space c.mem).mappingAt? 0=none

theorem frameReady {c buf fd m} (l : Layout c buf) (pre : Input c buf fd) (ret : c.Returnable)
    (a : Across c buf m) : ReadReply.FrameReady c m := by
  have old := preparedFrame pre ret.2
  have view := a.space.trans (frame c buf).space.symm
  have keep (i : EpilogueSlot) := a.load _ 64 (l.room.read i).1 (l.slots i)
  refine ⟨fun i hi => ⟨(old.read i hi).1,Accessible.of_space' view (old.read i hi).2⟩,
    fun i hi => Apart.of_space' view (old.apart i hi),(keep 3).trans old.rbx,(keep 2).trans old.rbp,
    (keep 1).trans old.r12,?_,old.low⟩
  exact (by simpa [slot] using keep 0 : memLoad m c.rsp 64 = memLoad (prepared c buf) c.rsp 64).trans old.target

private theorem fileWord {c buf fd m} (l : Layout c buf) (pre : Input c buf fd) (a : Across c buf m)
    (off : Nat) (bound : off+8≤232) : memLoad m (word c.args 7+BitVec.ofNat 64 off) 64 =
      field c.mem (word c.args 7) off 64 := by
  have low := (pre.file.readAt off 8 bound (by decide)).1
  refine (a.load _ _ low (fun r hr => (pre.file.apartFrame (l.file r hr) off 8 bound (by decide)).symm)).trans
    ((frame c buf).load low ?_)
  intro r hr
  obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hr
  exact (pre.file.apartFrame (pre.separate pair.1) off _ bound (by decide)).symm

/-- The actual post-read store, with the syscall's phase changes, meets
    every load and store precondition of the positive scalar return. -/
theorem resumeRoom {c buf fd m v} (l : Layout c buf) (pre : Input c buf fd) (a : Across c buf m)
    (reg : ReadReply.Saved c v) (one : word c.args 2=1) : ScalarFault.ResumeRoom v m buf := by
  have link := spillSlot reg.sp
  have first := lengthSlot reg.sp
  have mem : (buf,1024) ∈ kernelWrites c buf := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have short {p : Ptr} {n : Nat} (apart : Apart c.mem buf 1024 p n) : Apart c.mem buf 1 p n :=
    fun i hi j hj cell x y => apart i (by omega) j hj cell x y
  refine ⟨link ▸ a.read (l.room.read 8),link ▸ a.write (l.room.write 8 (by decide)),first ▸ a.read (l.room.read 6),?_,
    reg.file ▸ WriteRequest.fileAccessOfSpace pre.file a.space,?_,?_,a.read l.source,?_,?_,?_,?_,?_⟩
  · rw [first,a.load _ _ (l.room.read 6).1 (l.slots 6)]
    exact (iovecs pre).2.1.trans (by rw [one]; rfl)
  · rw [reg.file]; exact (fileWord l pre a 88 (by decide)).trans pre.buffer
  · rw [reg.file]; exact (fileWord l pre a 96 (by decide)).trans pre.size
  · rw [first,link]; exact Apart.of_space' a.space (l.room.apart 6 8 (by decide))
  · rw [link,reg.file]; exact Apart.of_space' a.space (l.stackFile 8)
  · rw [link]; exact Apart.of_space' a.space (short (l.slots 8 _ mem).symm)
  · rw [reg.file]; exact Apart.of_space' a.space (short (l.file _ mem))
  · rw [a.space]; exact l.hole

/-- Error and EOF returns for both kernel instructions. The callback marks
    FILE.flags, sets errno on errors and restores its original call frame. -/
theorem zero {c buf fd m s v} (l : Layout c buf) (pre : Input c buf fd) (a : Across c buf m)
    (h : Scratch c buf) (reg : ReadReply.Saved c v) (ret : c.Returnable) (raw : word v 0=0 ∨ Musl.ErrorResult (word v 0)) :
    ∃ o, ExecWithin image 32 (ReadReply.fromKernel s v m) o ∧ c.Returns o ∧ ReadFile.Zero c s v m o := by
  have fs : word v 53=word c.args 53 := congrArg Prod.fst reg.controls
  have link := spillSlot reg.sp
  have fr : KeptBytes m (ReadReply.spilled s v m) [(word v 4-8,8)] := KeptBytes.store ..
  have errno := h.errnoSlot (scalar:=s) a reg.sp fs
  have view := (fr.space.trans a.space).trans (frame c buf).space.symm
  have ready : ReadReply.NormalizerReady s v m := by
    refine ⟨link ▸ a.read (l.room.read 8),link ▸ a.write (l.room.write 8 (by decide)),?_⟩
    intro _ u sp tls
    apply WriteRequest.errnoRoom (h.normal u (sp.trans link) (tls.trans fs)) view
    rw [tls,fs] at *
    exact errno
  have write : Writable code m (word c.args 7) 4 := a.write (by simpa using pre.file.writeAt 0 4 (by decide) (by decide))
  exact ReadReply.nonpositive_reply c s v m raw ready reg (frameReady l pre ret a) write
    (fun i hi r hr => Apart.of_space' a.space (h.slots i hi r (h.activeSubset a reg.sp fs r hr)))
    (fun r hr => Apart.of_space' a.space (h.flags r (h.activeSubset a reg.sp fs r hr)))

end ProvableZdr.Llama2c.BuildTokenizer.NullCallback

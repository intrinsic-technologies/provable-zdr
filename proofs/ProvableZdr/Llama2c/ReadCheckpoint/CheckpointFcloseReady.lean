import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCloseMemory

namespace ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords Musl.Stdio Llama2c.Calls

variable {c : Call} {kind : Musl.Stdio.FileKind} {below above : Nat}

private theorem readyKeptBytes {k m : KernelData} {ws} (frame : KeptBytes k m ws)
    (ready : Musl.CallsReady k) : Musl.CallsReady m := by
  obtain ⟨_,e⟩ := frame.eq
  rw [e]
  exact ⟨ready.quiet,⟨ready.kvm.files,ready.kvm.vms⟩,ready.noHandler⟩

private theorem callback (h : FcloseFrame c kind below above) {inode : FileId} (live : DescriptorIs c.mem kind.fd (.file inode)) (ready : Musl.CallsReady c.mem)
    {f cb : Call} (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC) :
    Close.TimerReady ⟨cb, BitVec.ofNat 32 kind.fd, inode⟩ := by
  have W := h.closeWindow flush close
  have WE : Window (Fflush.emptyStore f) c.rsp below above := h.window.of_space (h.emptySpace flush)
  have rep := h.closeRep flush close
  have stores := Fclose.flushFrame flush close
  have kk := readyKeptBytes stores ready
  have live' : DescriptorIs cb.mem kind.fd (.file inode) := by
    obtain ⟨_,e⟩ := stores.eq; rw [e]
    obtain ⟨t,en,d,sel,slot,found,tgt⟩ := live
    exact ⟨t,en,d,sel,slot,found,tgt⟩
  have deep := h.deep
  have top := h.top
  have sp : cb.rsp = c.rsp - BitVec.ofNat 64 32 := close.sp
  have sp16 : cb.rsp - 16 = c.rsp - BitVec.ofNat 64 48 := by rw [sp]; bv_omega
  have wr4 : Writable code (Fflush.emptyStore f) (Fclose.childSlot c) 8 := by
    rw [show Fclose.childSlot c = c.rsp - BitVec.ofNat 64 32 from Window.slot_eq (n := 4) c rfl 4]
    exact WE.writeAt (by omega) (by omega)
  have file : word cb.args 7 = Fclose.fp c := close.file
  have fd : (BitVec.ofNat 32 kind.fd).toNat = kind.fd := by rcases h.regular with e | e <;> rw [e] <;> decide
  refine ⟨?_, ?_, ?_, by show DescriptorIs _ (BitVec.ofNat 32 kind.fd).toNat _; rw [fd]; exact live', ⟨?_, ?_⟩, ?_, ?_, ?_, kk.quiet, fun t _ => kk.noHandler t _,
    kk.kvm⟩
  · rw [file]; exact (fileAccessOf rep W.injective).readAt 120 4 (by decide) (by decide)
  · rw [file]; exact rep.descriptor
  · show BitVec.ofNat 32 kind.fd = 3 ∨ BitVec.ofNat 32 kind.fd = 4
    rcases h.regular with e | e <;> rw [e] <;> decide
  · rw [sp]; exact W.readAt (by omega) (by omega)
  · rw [close.guard wr4]; decide
  · rw [sp16]; exact W.readAt (by omega) (by omega)
  · rw [sp16]; exact W.writeAt (by omega) (by omega)
  · rw [sp16, sp]; exact W.apartAt (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Release the one linked FILE using the actual close callback and heap entry,
    including timers delivered on either side of the close reply. -/
theorem fcloseReady {a : Fclose.Context} (h : FcloseFrame a.caller a.kind below above)
    (list : FcloseList a.caller below above) (heap : FcloseHeapFacts a below above)
    (live : DescriptorIs a.caller.mem a.kind.fd (.file a.inode))
    (prev : a.previous = 0) (next : a.next = 0) (head : a.head = Fclose.fp a.caller) : Fclose.Timer.Ready a := by
  refine ⟨h.start,h.regular,heap.owned,fun _ _ flush close => callback h live heap.here.sys.ready flush close,?_,?_⟩
  · intro tid mid rs closed
    obtain ⟨f,cb,flush,close,_,post⟩ := closed.calls
    have ready := readyKeptBytes ((Fclose.flushFrame flush close).trans (Close.spillFrame cb)) heap.here.sys.ready
    rw [prev,next,head]
    exact h.releaseRoomOfAgree list flush close (closeAgree h flush close post ready)
  · intro tid mid rs closed inner w args regs _ df
    obtain ⟨f,cb,flush,close,_,post⟩ := closed.calls
    have ready := readyKeptBytes ((Fclose.flushFrame flush close).trans (Close.spillFrame cb)) heap.here.sys.ready
    exact h.heapReadyAfter list heap prev next head flush close (closeAgree h flush close post ready)
      (closeSame post) args regs df

end ProvableZdr.Llama2c.ReadCheckpoint.TimerReader

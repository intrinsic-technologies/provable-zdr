import ProvableZdr.Llama2c.ReadCheckpoint.CallbackLayout

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Llama2c.Calls ReadRequest

theorem FreadFileRoom.callbackFile {c above kind n m v o d} (h : FreadFileRoom c above kind)
    (view : Memory.space m=Memory.space c.mem) (rep : FileRep m (Fread.fp c) kind)
    (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d) :
    FileRep d.mem (Fread.fp c) kind := by
  have room := h.modeRoom view
  have f := (oriented.stream room rep).1
  have frame : KeptBytes o.store d.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  have link := Apart.of_space' oriented.frame.space room.linkFile
  have win := h.window.of_space (frame.space.trans (oriented.frame.space.trans view))
  have access := fileAccessOf f (win.injective.of_space frame.space.symm)
  have same (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤Musl.Stdio.fileBytes) :
      field d.mem (Fread.fp c) off bits=field o.store (Fread.fp c) off bits := by
    apply frame.load (access.readAt off _ hi lo).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact (access.apartFrame link off _ hi lo).symm
  apply f.ofFieldsWithFlags frame.space
  · rw [same 0 32 (by decide) (by decide)]; exact f.flags
  · intro off bits bound; exact same off bits bound.2.1 bound.2.2

theorem RegularFileRoom.callbackFile {c above kind n m v o d} (h : RegularFileRoom c above kind)
    (view : Memory.space m=Memory.space c.mem) (rep : FileRep m (Fread.fp c) kind)
    (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d) :
    FileRep d.mem (Fread.fp c) kind :=
  h.toFreadFileRoom.callbackFile view rep oriented child

/-- Instantiate __stdio_read's saved slots, FILE fields, positive count
and return information directly after the actual fread indirect call. -/
theorem FreadFileRoom.callbackEntry {c above kind n m v o d} (h : FreadFileRoom c above kind)
    (view : Memory.space m=Memory.space c.mem) (rep : FileRep m (Fread.fp c) kind)
    (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d)
    (lt : n.toNat<(Fread.size c).toNat) :
    Input d (regularBuf c) (BitVec.ofNat 32 kind.fd) ∧ d.Returnable ∧ d.ret=Fread.dataPC := by
  have room := h.modeRoom view
  have frame : KeptBytes o.store d.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  have win := h.window.of_space (frame.space.trans (oriented.frame.space.trans view))
  have repAfter := h.callbackFile view rep oriented child
  have area := (win.lower (by decide : 80≤2208)).room d child.sp rfl (by decide : 8*7≤2208-80) (by omega)
  have pos : word d.args 2≠0 := by
    rw [child.count]; intro zero
    have no := congrArg BitVec.toNat zero
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] at no
    change _=0 at no; omega
  have input := Input.of_file (child.file ▸ repAfter)
    (fileAccessOf (child.file ▸ repAfter) win.injective) area (fun i =>
      by
        change Apart d.mem (d.rsp-BitVec.ofNat 64 (8*i.val)) 8 (word d.args 7) 232
        rw [child.file,child.sp,BitVec.sub_sub]
        change Apart d.mem (c.rsp-(BitVec.ofNat 64 80+BitVec.ofNat 64 (8*i.val))) 8 (Fread.fp c) 232
        rw [←BitVec.ofNat_add]
        exact Apart.of_space' (frame.space.trans (oriented.frame.space.trans view))
          (h.stackFile (by have := i.isLt; omega) (by omega))) (.inr h.regular) pos
  have pc : d.ret=Fread.dataPC := by
    unfold Call.ret; rw [child.memory,child.sp]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (oriented.frame.writable room.linkWrite)
  rw [child.file] at input
  have buffer : kind.buffer (Fread.fp c)=regularBuf c := by rcases h.regular with rfl|rfl <;> rfl
  rw [buffer] at input
  exact ⟨input,⟨child.sp ▸ win.readAt (k:=80) (by decide) (by omega),pc ▸ (by decide)⟩,pc⟩

theorem RegularFileRoom.callbackEntry {c above kind n m v o d} (h : RegularFileRoom c above kind)
    (view : Memory.space m=Memory.space c.mem) (rep : FileRep m (Fread.fp c) kind)
    (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d)
    (lt : n.toNat<(Fread.size c).toNat) :
    Input d (regularBuf c) (BitVec.ofNat 32 kind.fd) ∧ d.Returnable ∧ d.ret=Fread.dataPC :=
  h.toFreadFileRoom.callbackEntry view rep oriented child lt

theorem HeaderRoom.callbackFile {c above n m v o d} (h : HeaderRoom c above)
    (view : Memory.space m=Memory.space c.mem) (rep : FileRep m (Fread.fp c) .checkpoint)
    (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d) :
    FileRep d.mem (Fread.fp c) .checkpoint :=
  h.regularRoom.callbackFile view rep oriented child

theorem HeaderRoom.callbackEntry {c above n m v o d} (h : HeaderRoom c above)
    (view : Memory.space m=Memory.space c.mem) (rep : FileRep m (Fread.fp c) .checkpoint)
    (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d)
    (lt : n.toNat<(Fread.size c).toNat) :
    Input d (checkpointBuf c) 3 ∧ d.Returnable ∧ d.ret=Fread.dataPC :=
  h.regularRoom.callbackEntry view rep oriented child lt

end ProvableZdr.Llama2c.ReadCheckpoint

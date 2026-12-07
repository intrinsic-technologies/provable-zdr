import ProvableZdr.Llama2c.Calls.FcloseStart
import ProvableZdr.Llama2c.Calls.OpenReply
import ProvableZdr.Llama2c.Musl.Stdio.FflushReset

/-!
# `fclose(fp)` call site: the close callback

Second layer of the generic `fclose` call-site lemma. `FcloseKernel m fd inode`: the descriptor
names the checkpoint/tokenizer file, the kernel is ready for a returning call, and no timer is
armed. These depend only on the kernel part, so every store keeps them (`FcloseKernel.kept`).

`FcloseFrame.emptyRep`: the FILE keeps its representation through `fflush`'s spills and the empty
flush's clear. `FcloseFrame.closeAgree`: the callback's memory agrees with the cleared memory
outside the window. **`FcloseFrame.closeReady`**: `Close.Ready` at the callback, whose RSP is
`c.rsp − 32` and whose return-address spill is at `c.rsp − 48`.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

/-- A FILE numerically outside the window keeps its representation across memory that agrees
outside the window. -/
theorem repAgree {m m' : KernelData} {rsp : BitVec 64} {below above : Nat} {p : Ptr} {kind : Musl.Stdio.FileKind}
    (rep : FileRep m p kind) (g : Agree m m' rsp below above) (out : Outside rsp below above p fileBytes) :
    FileRep m' p kind := by
  apply rep.words (g.readable rep.readable) (writableSpace g.space rep.writable) (g.readable rep.bufRead)
    (writableSpace g.space rep.bufWrite)
  intro off bits hm
  have fits := repWordsFit _ hm
  dsimp only at fits
  exact g.load _ bits (out.sub off (bits / 8) fits.2 (by omega))

/-- The kernel facts `close` needs at its entry. -/
structure FcloseKernel (m : KernelData) (fd : Nat) (inode : FileId) : Prop where
  live : DescriptorIs m fd (.file inode)
  ready : Musl.CallsReady m
  unarmed : NoArmedTimer m

theorem FcloseKernel.kept {m m' : KernelData} {fd inode} {W : List Range} (h : FcloseKernel m fd inode)
    (fr : KeptBytes m m' W) : FcloseKernel m' fd inode := by
  obtain ⟨b, e⟩ := fr.eq
  subst e
  obtain ⟨⟨t, en, d, sel, slot, found, tgt⟩, ⟨q, kv, nh⟩, un⟩ := h
  exact ⟨⟨t, en, d, sel, slot, found, tgt⟩, ⟨q, ⟨kv.files, kv.vms⟩, nh⟩, un⟩

namespace FcloseFrame
variable {c : Call} {kind : Musl.Stdio.FileKind} {below above : Nat}

/-- `fflush`'s spills land in the window. -/
theorem pushAgree (h : FcloseFrame c kind below above) {f : Call}
    (child : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC) :
    Agree c.mem (Fflush.pushed f) c.rsp below above := by
  have gi : Agree c.mem f.mem c.rsp below above := child.mem ▸ h.flushAgree
  have sp : f.rsp = c.rsp - BitVec.ofNat 64 32 := child.sp
  refine gi.trans (Agree.of_kept (gi.window h.window) (Fflush.pushFrame f) ?_)
  intro x hx
  simp only [ranges, Fflush.spills, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
  have deep := h.deep
  rcases hx with rfl | rfl | rfl <;>
    (rw [slotBelow sp]; exact inWindowAt _ (by first | omega | (simp; omega)) h.top)

/-- The FILE's representation after the empty flush cleared its cursors. -/
theorem emptyRep (h : FcloseFrame c kind below above) {f : Call}
    (child : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC) :
    FileRep (Fflush.emptyStore f) (Fclose.fp c) kind := by
  have g := h.pushAgree child
  have rep := repAgree h.rep g h.out
  have e : Fflush.fp f = Fclose.fp c := child.file
  unfold Fflush.emptyStore; rw [e]
  exact Fflush.resetRep (fileAccessOf rep (g.window h.window).injective) rep

theorem emptySpace (h : FcloseFrame c kind below above) {f : Call}
    (child : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC) :
    Memory.space (Fflush.emptyStore f) = Memory.space c.mem :=
  (Fflush.clearFrame _ _).space.trans (h.pushAgree child).space

/-- The callback's memory agrees with the cleared memory outside the window. -/
theorem closeAgree (h : FcloseFrame c kind below above) {f cb : Call}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC) :
    Agree (Fflush.emptyStore f) cb.mem c.rsp below above := by
  rw [close.mem]
  exact Agree.of_kept (h.window.of_space (h.emptySpace flush)) (KeptBytes.store _ _ _)
    (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact h.slotIn 4)

theorem closeWindow (h : FcloseFrame c kind below above) {f cb : Call}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC) :
    Window cb.mem c.rsp below above :=
  (h.closeAgree flush close).window (h.window.of_space (h.emptySpace flush))

theorem closeRep (h : FcloseFrame c kind below above) {f cb : Call}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC) :
    FileRep cb.mem (Fclose.fp c) kind :=
  repAgree (h.emptyRep flush) (h.closeAgree flush close) h.out

/-- **`Close.Ready` at the close callback.** -/
theorem closeReady (h : FcloseFrame c kind below above) {inode : FileId} (k : FcloseKernel c.mem kind.fd inode)
    {f cb : Call} (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC) :
    Close.Ready ⟨cb, BitVec.ofNat 32 kind.fd, inode⟩ := by
  have W := h.closeWindow flush close
  have WE : Window (Fflush.emptyStore f) c.rsp below above := h.window.of_space (h.emptySpace flush)
  have rep := h.closeRep flush close
  have kk := k.kept (Fclose.flushFrame flush close)
  have deep := h.deep
  have top := h.top
  have sp : cb.rsp = c.rsp - BitVec.ofNat 64 32 := close.sp
  have sp16 : cb.rsp - 16 = c.rsp - BitVec.ofNat 64 48 := by rw [sp]; bv_omega
  have wr4 : Writable code (Fflush.emptyStore f) (Fclose.childSlot c) 8 := by
    rw [show Fclose.childSlot c = c.rsp - BitVec.ofNat 64 32 from Window.slot_eq (n := 4) c rfl 4]
    exact WE.writeAt (by omega) (by omega)
  have file : word cb.args 7 = Fclose.fp c := close.file
  have fd : (BitVec.ofNat 32 kind.fd).toNat = kind.fd := by rcases h.regular with e | e <;> rw [e] <;> decide
  refine ⟨?_, ?_, ?_, by show DescriptorIs _ (BitVec.ofNat 32 kind.fd).toNat _; rw [fd]; exact kk.live, ⟨?_, ?_⟩, ?_, ?_, ?_, kk.ready.quiet, fun t _ => kk.ready.noHandler t _,
    kk.ready.kvm, kk.unarmed⟩
  · rw [file]; exact (fileAccessOf rep W.injective).readAt 120 4 (by decide) (by decide)
  · rw [file]; exact rep.descriptor
  · show BitVec.ofNat 32 kind.fd = 3 ∨ BitVec.ofNat 32 kind.fd = 4
    rcases h.regular with e | e <;> rw [e] <;> decide
  · rw [sp]; exact W.readAt (by omega) (by omega)
  · rw [close.guard wr4]; decide
  · rw [sp16]; exact W.readAt (by omega) (by omega)
  · rw [sp16]; exact W.writeAt (by omega) (by omega)
  · rw [sp16, sp]; exact W.apartAt (by omega) (by omega) (by omega) (by omega) (by omega)

end FcloseFrame
end ProvableZdr.Llama2c.Calls

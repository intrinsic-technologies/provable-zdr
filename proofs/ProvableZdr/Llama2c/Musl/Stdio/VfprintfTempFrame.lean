import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFlush
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Protected (c : Call) (a : WriteRequest.Activation) (m : KernelData) (p : Ptr) (n : Nat) : Prop where
  link : Apart m p n (coreSlot c) 8
  writes : ∀ w∈WriteRequest.footprint a.caller, Apart a.caller.mem p n w.1 w.2

structure FlushFrame (c : Call) (a : WriteRequest.Activation) (m : KernelData) : Prop where
  footer : Footer c m
  error : Readable m (errSlot c) 4
  old : Protected c a m (oldBuffer c) 8
  savedError : Protected c a m (errSlot c) 4
  slots : ∀ i : Slot, i.val≤6 → Protected c a m (slot c i) 8

theorem undoFrame (c : Call) {m} (f : FileAccess m (stream c)) : KeptBytes m (unbuffer c m) [(stream c,fileBytes)] := by
  apply f.storeField _ 32 128 (0 : BitVec 128) (by decide) (by decide)
  apply f.storeField _ 88 64 (memLoad m (oldBuffer c) 64) (by decide) (by decide)
  apply f.storeField _ 56 64 (0 : Ptr) (by decide) (by decide)
  exact f.storeField (KeptBytes.refl _ _) 96 64 (0 : Ptr) (by decide) (by decide)

theorem postFlush {c mid a o rs} (h : FlushAt c mid a.caller) (e : FlushEntry c mid.store)
    (ready : WriteRequest.Ready a) (post : WriteRequest.Post a o rs) (g : FlushFrame c a mid.store) :
    FileAccess o.store (stream c) ∧ Readable o.store (oldBuffer c) 8 ∧ OutputFooter c (unbuffer c o.store) ∧
    memLoad o.store (oldBuffer c) 64=memLoad mid.store (oldBuffer c) 64 ∧
    memLoad (unbuffer c o.store) (errSlot c) 32=memLoad mid.store (errSlot c) 32 := by
  have fr : KeptBytes mid.store a.caller.mem [(coreSlot c,8)] := h.memory ▸ KeptBytes.store _ _ _
  have b := post.boundary ready
  have view := b.2.1.trans fr.space
  have file := WriteRequest.fileAccessOfSpace e.file view
  have undo := undoFrame c file
  have ext := KeptBytes.store (unbuffer c o.store) (stream c)
    (memLoad (unbuffer c o.store) (stream c) 32 ||| memLoad (unbuffer c o.store) (errSlot c) 32)
  have read {p n} (rd : Readable mid.store p n) : Readable o.store p n := ⟨rd.1,Accessible.of_space' view rd.2⟩
  have kept {p n} (low : p.toNat+n/8≤Memory.userLimit) (q : Protected c a mid.store p (n/8)) :
      memLoad o.store p n=memLoad mid.store p n := by
    apply (b.2.2.2 p n low q.writes).trans (fr.load low ?_)
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact q.link
  have apart {p n} (q : Protected c a mid.store p n) : Apart o.store p n (stream c) fileBytes := by
    apply Apart.of_space' b.2.1
    have fileEq : WriteRequest.file a.caller=stream c := h.file
    rw [←fileEq]; exact q.writes _ (List.mem_append_right _ (List.mem_singleton_self _))
  have original {p n} (low : p.toNat+n/8≤Memory.userLimit) (q : Protected c a mid.store p (n/8)) :
      memLoad (unbuffer c o.store) p n=memLoad mid.store p n := by
    apply (undo.load low ?_).trans (kept low q)
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact apart q
  refine ⟨file,read e.old,⟨WriteRequest.fileAccessOfSpace file undo.space,undo.readable (read g.error),?_⟩,
    kept e.old.1 g.old,original g.error.1 g.savedError⟩
  refine ⟨fun i hi => ext.readable (undo.readable (read (g.footer.read i hi))),?_,g.footer.low⟩
  intro i hi
  have low := (g.footer.read i hi).1
  apply (ext.load (n:=64) low ?_).trans ((original low (g.slots i hi)).trans (g.footer.value i hi))
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  apply Apart.of_space' undo.space
  simpa using file.apartFrame (apart (g.slots i hi)) 0 4 (by decide) (by decide)

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf

import ProvableZdr.Llama2c.Musl.Stdio.VfprintfBufferMode
import ProvableZdr.Llama2c.Musl.Stdio.TowriteInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem flagInvariant {s H fs phase m p} (inv : StdioInv s (FileHeap.owns H) fs phase m) (f : FileAccess m p)
    (which : p=stdout ∨ p=stderr) (g : OutputRetained m p fs [(p,4)]) (val : BitVec 32)
    (mask : val &&& ~~~48=memLoad m p 32 &&& ~~~48) :
    StdioInv s (FileHeap.owns H) fs phase (memStore m p val) := by
  have fr := KeptBytes.store m p val
  have keep (off bits : Nat) (lo : 8≤off) (nz : 0<bits/8) (hi : off+bits/8≤fileBytes) :
      field (memStore m p val) p off bits=field m p off bits := by
    apply fr.load (f.readAt off _ hi nz).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    simpa using f.apartAt off _ 0 4 hi (by decide) nz (by decide) (.inr (by omega))
  apply preserveOutputBound (n:=0) inv fr g which _ _ inv.budget
  · intro k rep _
    apply rep.ofFieldsWithFlags fr.space
    · have wr : Writable code m p 4 := by simpa using f.writeAt 0 4 (by decide) (by decide)
      have eq := memLoad_memStore_kernel code m p (by decide) (by decide) val wr
      have target : memLoad m p 32 &&& ~~~48=k.baseFlags := by simpa [field] using rep.flags
      simpa [field,eq] using mask.trans target
    · intro off bits h; exact keep off bits h.1 h.2.1 h.2.2
  · simp [pending,keep 40 64 (by decide) (by decide) (by decide),keep 56 64 (by decide) (by decide) (by decide)]

theorem restoreInvariant {s H fs phase c m prior} (inv : StdioInv s (FileHeap.owns H) fs phase m) (f : FileAccess m (stream c))
    (which : stream c=stdout ∨ stream c=stderr) (g : OutputRetained m (stream c) fs [(stream c,4)])
    (saved : memLoad m (errSlot c) 32=oldError c prior) : StdioInv s (FileHeap.owns H) fs phase (restored c m) := by
  apply flagInvariant inv f which g
  rw [saved,oldError,BitVec.and_or_distrib_right,BitVec.and_assoc,show (32 : BitVec 32) &&& ~~~48=0 by decide]
  simp

structure BufferGeometry (c : Call) (fs : List OpenFileSlot) (m : KernelData) (first : Bool) : Prop where
  file : FileAccess m (stream c)
  flags : OutputRetained m (stream c) fs [(stream c,4)]
  save : StackApart m fs [(errSlot c,4)]
  link : StackApart m fs [(coreSlot c,8)]
  mode : first=true → OutputRetained m (stream c) fs (Towrite.writes (stream c))

theorem renderInvariant {c m s H fs phase first} (inv : StdioInv s (FileHeap.owns H) fs phase m)
    (which : stream c=stdout ∨ stream c=stderr) (h : BufferGeometry c fs m first) :
    StdioInv s (FileHeap.owns H) fs phase (renderMem first c m) := by
  have clear := KeptBytes.store m (stream c) (memLoad m (stream c) 32 &&& 0xffffffdf)
  have flags : StdioInv s (FileHeap.owns H) fs phase (cleared c m) :=
    flagInvariant inv h.file which h.flags _ (by rw [BitVec.and_assoc]; rfl)
  have error := KeptBytes.store (cleared c m) (errSlot c) (oldError c m)
  have saved := flags.afterStack error (h.save.restrict clear.space (fun _ hw => hw))
  have front := clear.trans error
  cases first with
  | false => exact saved.afterStack (KeptBytes.store _ _ _) (h.link.restrict front.space (fun _ hw => hw))
  | true =>
    have pushed := KeptBytes.store (flagsSaved c m) (coreSlot c) OutputSite.buffered.modePC
    have linked := saved.afterStack pushed (h.link.restrict front.space (fun _ hw => hw))
    have setup := front.trans pushed
    have mode := Towrite.preserve (n:=0) linked (WriteRequest.fileAccessOfSpace h.file setup.space) which ((h.mode rfl).ofSpace setup.space) (by simpa [OutputRoom] using linked.budget)
    have ready := setup.trans (Towrite.frame _ (stream c))
    exact mode.1.afterStack (KeptBytes.store _ _ _) (h.link.restrict ready.space (fun _ hw => hw))

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf

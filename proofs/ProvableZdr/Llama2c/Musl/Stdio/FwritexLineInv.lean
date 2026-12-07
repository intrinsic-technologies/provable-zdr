import ProvableZdr.Llama2c.Musl.Stdio.FwritexInv
import ProvableZdr.Llama2c.Musl.Stdio.FwritexLineCall
import ProvableZdr.Llama2c.Musl.Stdio.WriterCapacity

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure LinePersistent (c : Call) (first : Bool) (s : Session) (fs : List OpenFileSlot) extends SetupRoom c fs where
  writer : ∀ v a, Registers c v → LineChild c (lineLength c) v (setup c) (WriterCase.caller first a) →
    WriterCase.ready first a → WriterCase.Persistent first a s fs
  tail : ∀ v a mid rs, Registers c v → LineChild c (lineLength c) v (setup c) (WriterCase.caller first a) →
    WriterCase.post first a mid rs → word mid.values 0=lineLength c →
    OutputRetained mid.store (fp c) fs (copyTailWrites c (writePos c mid.store) (left c))

/-- The callback sends the prefix through the last LF. Its success restores
the full FILE capacity, so the unsent suffix fits. Prefix and suffix together
use only the headroom reserved for the original request. -/
theorem LinePost.preserve {c first o rs fs s H phase} (post : LinePost c first o rs) (h : LineRoom c first)
    (g : LinePersistent c first s fs) (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem (count c).toNat) :
    StdioInv s (FileHeap.owns H) fs phase o.store := by
  obtain ⟨_,_,v,a,mid,regs,idx,child,ready,body,out⟩ := post
  obtain ⟨state,cap⟩ := g.toSetupRoom.preserve h.entry inv room
  have link : KeptBytes (setup c) (WriterCase.caller first a).mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  have sep := g.stack.restrict (setupFrame c).space (fun w (mem : w∈[(childSlot c,8)]) => List.mem_append_right _ mem)
  have atWriter := state.afterStack link sep
  have all_ := sep.outputRoom link state cap
  have cost := WriterCase.cost ready body (g.writer v a regs child ready) atWriter
  have len := throughLF_le c c.mem (count c).toNat
  change lineCount c≤(count c).toNat at len
  rw [child.count,lineNat] at cost
  have after := WriterCase.preserve ready body (g.writer v a regs child ready) atWriter (by
    rw [child.count,lineNat]; change outputUsed s _+_≤_ at all_ ⊢; omega)
  cases out with
  | failed _ _ store => rw [store]; exact after
  | sent sent copy =>
    have nz : word mid.values 0≠0 := by intro eq; have val := congrArg BitVec.toNat (sent.symm.trans eq); rw [lineNat] at val; exact h.nonempty val
    have win := WriterCase.fullWindow ready body nz
    rw [child.file] at win
    have geom := h.suffix v a regs child mid rs body sent
    have view := (h.afterWriter regs child ready body).2
    have tailRoom : OutputRoom s mid.store (left c).toNat := by
      change outputUsed s _+_≤_ at all_ ⊢; rw [leftNat]; omega
    have space {kind} (old : FileRep (setup c) (fp c) kind) (new : FileRep mid.store (fp c) kind) :
        (left c).toNat≤(field mid.store (fp c) 32 64-writePos c mid.store).toNat := by
      have total := requestFits old h.fits
      change _≤(field mid.store (fp c) 32 64-field mid.store (fp c) 40 64).toNat
      rw [win,new.size,leftNat]
      have short : kind.capacity<2^64 := by cases kind <;> decide
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt short]; omega
    have fit : (left c).toNat≤(field mid.store (fp c) 32 64-writePos c mid.store).toNat := by
      rcases g.stream with eq|eq
      · exact space (eq ▸ state.staticOut) (eq ▸ after.staticOut)
      · exact space (eq ▸ state.staticErr) (eq ▸ after.staticErr)
    exact copy.preserve (WriteRequest.fileAccessOfSpace h.entry.file view) (Apart.of_space' view (h.entry.apart 6)) geom.buffer
      g.stream fit (g.tail v a mid rs regs child body sent) after tailRoom

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex

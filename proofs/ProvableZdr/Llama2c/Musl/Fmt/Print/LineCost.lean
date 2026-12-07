import ProvableZdr.Llama2c.Musl.Fmt.Print.WriterCost

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio Fwritex

/-- The concrete line-buffer callback can fail after a partial kernel write.
Only a complete callback is followed by the in-memory suffix copy. -/
theorem lineCost {c first o rs fs s H phase} (post : LinePost c first o rs) (h : LineRoom c first)
    (g : LinePersistent c first s fs) (inv : StdioInv s (FileHeap.owns H) fs phase c.mem)
    (room : OutputRoom s c.mem (count c).toNat) :
    outputUsed s o.store ≤ outputUsed s c.mem+(count c).toNat := by
  obtain ⟨_,_,v,a,mid,regs,idx,child,ready,body,out⟩ := post
  obtain ⟨state,cap⟩ := g.toSetupRoom.preserve h.entry inv room
  have setupBound := setupCost g.toSetupRoom h.entry inv
  have link : KeptBytes (setup c) (WriterCase.caller first a).mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  have sep := g.stack.restrict (setupFrame c).space (fun w (mem : w∈[(childSlot c,8)]) => List.mem_append_right _ mem)
  have atWriter := state.afterStack link sep
  have same := stackOutputUsed (s:=s) link (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h'
    · exact sep.streams _ (.inr (.inl rfl))
    · obtain rfl := List.mem_singleton.mp h'; exact sep.streams _ (.inr (.inr (.inl rfl))))
  have cost := WriterCase.cost ready body (g.writer v a regs child ready) atWriter
  have len := throughLF_le c c.mem (count c).toNat
  change lineCount c≤(count c).toNat at len
  rw [child.count,lineNat,same] at cost
  cases out with
  | failed _ _ store => rw [store]; omega
  | sent sent copy =>
    have nz : word mid.values 0≠0 := by
      intro eq; have val := congrArg BitVec.toNat (sent.symm.trans eq); rw [lineNat] at val; exact h.nonempty val
    have win := WriterCase.fullWindow ready body nz
    rw [child.file] at win
    have after := WriterCase.preserve ready body (g.writer v a regs child ready) atWriter (by
      rw [child.count,lineNat]; change outputUsed s _+_≤_; rw [same]; change outputUsed s _+_≤_ at cap; omega)
    have geom := h.suffix v a regs child mid rs body sent
    have view := (h.afterWriter regs child ready body).2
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
    have suffix := copyCost copy (WriteRequest.fileAccessOfSpace h.entry.file view) (Apart.of_space' view (h.entry.apart 6))
      geom.buffer g.stream fit (g.tail v a mid rs regs child body sent) after
    rw [leftNat] at suffix
    omega

end ProvableZdr.Llama2c.Musl.Fmt.Print

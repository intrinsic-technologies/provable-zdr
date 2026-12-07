import ProvableZdr.Llama2c.Musl.Stdio.ReadLineFrame
import ProvableZdr.Llama2c.Musl.Stdio.RefillInv

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadLine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The caller keeps retained FILE fields and global cells physically separate
from the actual line copy and musl's stores. The read pointers may change. -/
structure Retained (a : Activation) (files : List OpenFileSlot) : Prop where
  cells : ∀ r ∈ Refill.globalWords, ∀ w ∈ writes a, Apart a.caller.mem r.1 (r.2/8) w.1 w.2
  fields : ∀ p off bits, 0 < bits/8 → off+bits/8 ≤ fileBytes →
    ((p = stdin ∧ ((off = 0 ∧ bits = 32) ∨ 24 ≤ off)) ∨ p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) →
    ∀ w ∈ writes a, Apart a.caller.mem (p+BitVec.ofNat 64 off) (bits/8) w.1 w.2

theorem preserve {a o rs s H files old new} (call : Post a o rs) (ready : Ready a)
    (inv : StdioInv s (FileHeap.owns H) files old a.caller.mem) (tty : s.pty = a.id)
    (step : PromptStep s old new a.body) (retained : Retained a files) :
    StdioInv s (FileHeap.owns H) files new o.store := by
  have fr := call.frame ready
  let k := a.caller.mem
  let m := o.store
  have kept {p kind} (file : FileRep k p kind) {off bits} (size : 0 < bits/8 ∧ off+bits/8 ≤ fileBytes)
      (member : (p = stdin ∧ ((off = 0 ∧ bits = 32) ∨ 24 ≤ off)) ∨ p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) :
      field m p off bits = field k p off bits := by
    have inside : off < fileBytes := by omega
    apply fr.load
    · rw [toNat_add_ofNat file.readable.1 inside]
      have low := file.readable.1; omega
    · exact retained.fields p off bits size.1 size.2 member
  obtain ⟨_,_,_,pos,last,seen,suffix,_⟩ := call
  have flags := kept inv.staticIn (off := 0) (bits := 32) (by decide) (.inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩)
  have stdinRep : FileRep m stdin .stdin := by
    apply inv.staticIn.ofReadWindow fr.space (flags ▸ inv.staticIn.flags)
    · apply Or.inr
      change buffer.toNat ≤ (memLoad o.store (stdin+8) 64).toNat ∧ (memLoad o.store (stdin+8) 64).toNat ≤ (memLoad o.store (stdin+16) 64).toNat ∧
        (memLoad o.store (stdin+16) 64).toNat ≤ buffer.toNat+1024
      rw [pos,last]
      have fits := ready.fits
      have len : a.bytes.length ≤ 1024 := by simpa [Activation.bytes] using fits
      have pos : 0 < a.bytes.length := by simp [Activation.bytes]
      change 0x4177e8 ≤ 0x4177e9 ∧ 0x4177e9 ≤ (0x4177e8#64 + BitVec.ofNat 64 a.bytes.length).toNat ∧
        (0x4177e8#64 + BitVec.ofNat 64 a.bytes.length).toNat ≤ 0x417be8
      bv_omega
    · rintro (impossible|impossible) <;> cases impossible
    · intro off bits bounds
      exact kept inv.staticIn bounds.2 (.inl ⟨rfl,.inr bounds.1⟩)
  have cells {p bits} (where_ : (p,bits) ∈ Refill.globalWords) : memLoad m p bits = memLoad k p bits := by
    have low : ∀ w ∈ Refill.globalWords, w.1.toNat+w.2/8 ≤ Memory.userLimit := by decide +kernel
    exact fr.load p bits (low _ where_) (retained.cells _ where_)
  have eqTail : a.tail = new.queue s.systemLine s.userLine s.tail := by
    obtain ⟨terminal,look,_,q⟩ := inv.queue
    rw [tty,ready.seen] at look; cases look
    have eq := ready.queue.symm.trans (q.trans (step.nextQueue inv.phaseValid))
    exact (List.cons.inj ((List.append_right_inj _).mp eq)).2
  have phases {i j body} (h : PromptStep s i j body) : j.valid s.systemLine s.userLine ∧ i ≠ .eof ∧ j ≠ .eof := by
    cases h <;> simp [InputPhase.valid]
  obtain ⟨valid,oldLive,newLive⟩ := phases step
  apply Refill.preserve (new := new) inv fr.space fr.table fr.opened cells
    (fun {_ _} file {_ _} bounds member => kept file bounds (.inr member)) stdinRep valid
  · exact ⟨a.next,tty ▸ seen,ready.canon,suffix.trans eqTail⟩
  · rw [flags]
    exact ⟨fun eq => (newLive eq).elim,fun eof => (oldLive (inv.eofFlag.mpr eof)).elim⟩
  · exact fun eq => (newLive eq).elim
  · simp only [written,tty,seen,ready.seen,Activation.next,advance,Option.map_some,Option.getD_some]

end ProvableZdr.Llama2c.Musl.Stdio.ReadLine

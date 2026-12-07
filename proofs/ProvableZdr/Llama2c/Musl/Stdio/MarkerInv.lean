import ProvableZdr.Llama2c.Musl.Stdio.MarkerFrame
import ProvableZdr.Llama2c.Musl.Stdio.RefillInv

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

abbrev globalWords := Refill.globalWords

/-- Physical separation of the reader's stores from the process-wide stdio
cells and the retained fields of all live FILEs. The stdin flags are updated. -/
structure Layout (a : Activation) (files : List OpenFileSlot) : Prop where
  cells : ∀ pair ∈ globalWords, ∀ r ∈ writes a, Apart a.caller.mem pair.1 (pair.2/8) r.1 r.2
  fields : ∀ (p : Ptr) off bits, 0 < bits/8 → off+bits/8 ≤ fileBytes →
    ((p = stdin ∧ 8 ≤ off) ∨ p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) →
    ∀ r ∈ writes a, Apart a.caller.mem (p+BitVec.ofNat 64 off) (bits/8) r.1 r.2

private theorem keptField {a m files p kind} (frame : Frame a m) (layout : Layout a files)
    (file : FileRep a.caller.mem p kind) {off bits} (size : 0 < bits/8 ∧ off+bits/8 ≤ fileBytes)
    (object : (p = stdin ∧ 8 ≤ off) ∨ p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) :
    field m p off bits = field a.caller.mem p off bits := by
  have inside : off < fileBytes := by omega
  apply frame.load
  · rw [toNat_add_ofNat file.readable.1 inside]
    have bound := file.readable.1
    omega
  · exact layout.fields p off bits size.1 size.2 object

/-- The release caller requests a refill only once the existing input window
is drained. With disjoint stored words the complete invariant moves from
the marker phase to EOF while retaining every live allocator object. -/
theorem preserve {a o rs s H files} (call : Post a o rs) (ready : Ready a)
    (inv : StdioInv s (FileHeap.owns H) files .marker a.caller.mem)
    (tty : s.pty = a.id) (drained : field a.caller.mem stdin 8 64 = field a.caller.mem stdin 16 64)
    (layout : Layout a files) : StdioInv s (FileHeap.owns H) files .eof o.store := by
  let k := a.caller.mem
  let m := o.store
  have frame := call.frame
  obtain ⟨_,_,flags,seen,suffix,_⟩ := call
  have cell {p bits} (which : (p,bits) ∈ globalWords) : memLoad m p bits = memLoad k p bits := by
    apply frame.load _ _ _ (layout.cells _ which)
    have low : ∀ q ∈ globalWords, q.1.toNat + q.2/8 ≤ Memory.userLimit := by decide +kernel
    exact low _ which
  have input (off bits) (bounds : 8 ≤ off ∧ 0 < bits/8 ∧ off+bits/8 ≤ fileBytes) :
      field m stdin off bits = field k stdin off bits :=
    keptField frame layout inv.staticIn bounds.2 (.inl ⟨rfl,bounds.1⟩)
  have marked : field m stdin 0 32 = field k stdin 0 32 ||| 16 := by simpa [field,m,k] using flags
  have stdinRep := inv.staticIn.ofFieldsWithFlags frame.space (by
    rw [marked,BitVec.and_or_distrib_right]
    rw [show ((16 : BitVec 32) &&& ~~~48) = 0#32 by decide,BitVec.or_zero]
    exact inv.staticIn.flags) input
  have queue : a.tail = s.tail := by
    obtain ⟨terminal,look,_,contents⟩ := inv.queue
    rw [tty,ready.seen] at look; cases look
    exact (List.cons.inj (ready.queue.symm.trans contents)).2
  have budget : written s m = written s k := by
    simp only [written,tty,seen,ready.seen,m,k,advance,Option.map_some,Option.getD_some]
  apply Refill.preserve (new := .eof) inv frame.space frame.table frame.opened cell
    (fun {_ _} file {_ _} bounds member => keptField frame layout file bounds (.inr member)) stdinRep True.intro
  · exact ⟨advance a.tty,tty ▸ seen,ready.canon,suffix.trans queue⟩
  · refine ⟨fun _ => ?_,fun _ => rfl⟩
    rw [marked]
    intro eq
    have b := congrArg (fun x : BitVec 32 => x.getLsbD 4) eq
    simp at b
  · intro _
    rw [input 8 64 (by decide),input 16 64 (by decide)]
    exact drained
  · exact budget

end ProvableZdr.Llama2c.Musl.Stdio.ReadMarker

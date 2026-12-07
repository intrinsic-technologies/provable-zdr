import ProvableZdr.Llama2c.Musl.Stdio.RefillInv

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- All represented FILE objects and process-wide stdio cells are physically
separate from these caller-owned writes. -/
structure StackApart (k : KernelData) (files : List OpenFileSlot) (writes : List Range) : Prop where
  cells : ∀ r ∈ Refill.globalWords, ∀ w ∈ writes, Apart k r.1 (r.2/8) w.1 w.2
  streams : ∀ p, (p = stdin ∨ p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) →
    ∀ w ∈ writes, Apart k p fileBytes w.1 w.2

theorem StackApart.restrict {k m files W U} (away : StackApart k files W)
    (view : Memory.space m = Memory.space k) (sub : ∀ w ∈ U, w ∈ W) : StackApart m files U :=
  ⟨fun r hr w hw => Apart.of_space' view (away.cells r hr w (sub w hw)),
   fun p member w hw => Apart.of_space' view (away.streams p member w (sub w hw))⟩

/-- Scratch stores preserve the FILEs, tty phase and byte budget, including
the sticky EOF bit and the drained read window. -/
theorem StdioInv.afterStack {k m s H files phase W} (inv : StdioInv s (FileHeap.owns H) files phase k)
    (kept : KeptBytes k m W) (away : StackApart k files W) : StdioInv s (FileHeap.owns H) files phase m := by
  have fieldEq {p kind} (file : FileRep k p kind)
      (member : p = stdin ∨ p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p)
      {off bits} (b : 0 < bits/8 ∧ off+bits/8 ≤ fileBytes) : field m p off bits = field k p off bits := by
    have start := toNat_add_ofNat file.readable.1 (show off < fileBytes by omega)
    have low := file.readable.1
    apply kept.load (by rw [start]; omega)
    intro w hw
    exact ((away.streams p member w hw).symm.sub low (by rw [start]; omega) (by rw [start]; omega)).symm
  have bits := fieldEq inv.staticIn (.inl rfl) (off:=0) (bits:=32) (by decide)
  obtain ⟨back,eq⟩ := kept.eq
  apply Refill.preserve inv kept.space (by rw [eq]; rfl) (by rw [eq])
  · intro p n mem
    have low : ∀ r ∈ Refill.globalWords, r.1.toNat + r.2/8 ≤ Memory.userLimit := by decide +kernel
    exact kept.load (low (p,n) mem) (away.cells _ mem)
  · intro p kind file off n b member
    exact fieldEq file (.inr member) b
  · apply inv.staticIn.ofFieldsWithFlags kept.space ((congrArg (fun f : BitVec 32 => f &&& ~~~48) bits).trans inv.staticIn.flags)
    intro off n b; exact fieldEq inv.staticIn (.inl rfl) b.2
  · exact inv.phaseValid
  · rw [eq]; exact inv.queue
  · rw [bits]; exact inv.eofFlag
  · intro eof
    rw [fieldEq inv.staticIn (.inl rfl) (off:=8) (bits:=64) (by decide),
      fieldEq inv.staticIn (.inl rfl) (off:=16) (bits:=64) (by decide)]
    exact inv.eofDrained eof
  · rw [eq]; rfl

end ProvableZdr.Llama2c.Musl.Stdio

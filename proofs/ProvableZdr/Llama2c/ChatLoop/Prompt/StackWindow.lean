import ProvableZdr.Llama2c.Musl.Stdio.BufferedFrame
import ProvableZdr.Llama2c.Musl.Stdio.StackInv
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio Composition

private theorem stackField {s : KernelState} {m W} (frame : KeptBytes s.external m W)
    (away : StackApart s.external [] W) {p kind} (f : FileRep s.external p kind)
      (member : p = stdin ∨ p = stdout ∨ p = stderr ∨ ∃ f ∈ ([] : List OpenFileSlot), f.ptr = p)
      {off bits : Nat} (fit : 0 < bits/8 ∧ off+bits/8 ≤ fileBytes) :
      field m p off bits = field s.external p off bits := by
  have start := toNat_add_ofNat f.readable.1 (show off < fileBytes by omega)
  have low := f.readable.1
  apply frame.load (by rw [start]; omega)
  intro w hw
  exact ((away.streams p member w hw).symm.sub low (by rw [start]; omega) (by rw [start]; omega)).symm

theorem inputAfterStack {l s m remaining W} (input : PipeInputWindow l s remaining)
    (file : FileRep s.external stdin .stdin)
    (frame : KeptBytes s.external m W) (away : StackApart s.external [] W)
    (buffer : ∀ i, (field s.external stdin 8 64).toNat+i < (field s.external stdin 16 64).toNat →
      ∀ w ∈ W, Apart s.external (field s.external stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) :
    PipeInputWindow l {s with external := m} remaining :=
  input.afterWrites frame (stackField frame away file (.inl rfl) (by decide))
    (stackField frame away file (.inl rfl) (by decide)) buffer

/-- Chat has no open model or tokenizer FILEs. Ordinary stack writes keep its
    three streams, pipe descriptors, output charge and actual stdin suffix. -/
theorem stackWindow {l s owns W m} (inv : PipeStdioInv l owns [] s)
    (frame : KeptBytes s.external m W) (away : StackApart s.external [] W)
    (buffer : ∀ i, (field s.external stdin 8 64).toNat+i < (field s.external stdin 16 64).toNat →
      ∀ w ∈ W, Apart s.external (field s.external stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) :
    PipeStdioInv l owns [] {s with external := m} := by
  have cell {p bits} (h : (p,bits) ∈ Refill.globalWords) :
      memLoad m p bits = memLoad s.external p bits := by
    have low : ∀ q ∈ Refill.globalWords, q.1.toNat + q.2/8 ≤ Memory.userLimit := by decide +kernel
    exact frame.load (low _ h) (away.cells _ h)
  have stream {p kind} (f : FileRep s.external p kind) (member) : FileRep m p kind :=
    f.words (frame.readable f.readable) (frame.writable f.writable)
      (frame.readable f.bufRead) (frame.writable f.bufWrite)
      (fun _ _ h => stackField frame away f member (repWordsFit _ h))
  obtain ⟨b,eq⟩ := frame.eq
  have pipes : PipeFrame l {s with external := m} := by
    rw [eq]
    exact ⟨inv.pipes.stdin,inv.pipes.stdout,inv.pipes.stderr,inv.pipes.identities,inv.pipes.source,
      inv.pipes.closed,inv.pipes.sink,inv.pipes.reader⟩
  obtain ⟨used,input⟩ := inv.input
  have next : StdinWindow l {s with external := m} :=
    ⟨used,inputAfterStack input inv.staticIn frame away buffer⟩
  refine ⟨stream inv.staticIn (.inl rfl),stream inv.staticOut (.inr (.inl rfl)),
    stream inv.staticErr (.inr (.inr (.inl rfl))),?_,pipes,
    (stackField frame away inv.staticErr (.inr (.inr (.inl rfl))) (by decide)).trans inv.stderrLbf,
    ⟨frame.readable inv.noThreads.1,(cell (by decide)).trans inv.noThreads.2⟩,
    ⟨frame.readable inv.needLocks.1,(cell (by decide)).trans inv.needLocks.2⟩,
    ⟨frame.readable inv.listLock.1,(cell (by decide)).trans inv.listLock.2⟩,
    ⟨frame.readable inv.listHead.1,frame.writable inv.listHead.2⟩,?_,
    inv.distinct,inv.kinds,inv.two,by simp,by simp,by simp,next,?_⟩
  · intro pair hp
    obtain ⟨rd,value⟩ := inv.references pair hp
    refine ⟨frame.readable rd,(cell ?_).trans value⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · exact (cell (by decide)).trans inv.links
  · have sink : Spec.Llama2c.pipeBytes {s with external := m} l.ports.sink =
        Spec.Llama2c.pipeBytes s l.ports.sink := by rw [eq]; rfl
    unfold CutCharge
    rw [sink]
    change _ + ((field m stdout 40 64).toNat - (field m stdout 56 64).toNat) +
      ((field m stderr 40 64).toNat - (field m stderr 56 64).toNat) ≤ _
    rw [stackField frame away inv.staticOut (.inr (.inl rfl)) (by decide), stackField frame away inv.staticOut (.inr (.inl rfl)) (by decide),
      stackField frame away inv.staticErr (.inr (.inr (.inl rfl))) (by decide), stackField frame away inv.staticErr (.inr (.inr (.inl rfl))) (by decide)]
    exact inv.budget

end ProvableZdr.Llama2c.ChatLoop.Prompt

import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferValidity

namespace ProvableZdr.Gate.Proof.ReadTail
open LinuxUser

/-- Each unread slice is nonempty and lies inside its pipe page. -/
def ValidBuffers (p : Pipe) : Prop :=
  ∀ b ∈ p.buffers, b.bytes ≠ [] ∧ b.offset + b.bytes.length ≤ 4096

theorem PipeBuffersValid.insert {k : KernelData} {id : PipeId} {p : Pipe}
    (valid : PipeBuffersValid k) (buffers : ValidBuffers p) :
    PipeBuffersValid {k with pipes := k.pipes.insert id p} := by
  intro j q found
  simp only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact buffers
  · exact valid j q (by simpa only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] using found)

theorem ValidBuffers.consume {p : Pipe} (valid : ValidBuffers p) (count : Nat) :
    ValidBuffers (p.consume count) := by
  suffices ∀ (bs : List Pipe.Buffer) (n : Nat),
      (∀ b ∈ bs, b.bytes ≠ [] ∧ b.offset + b.bytes.length ≤ 4096) →
      ∀ b ∈ Pipe.consume.go bs n, b.bytes ≠ [] ∧ b.offset + b.bytes.length ≤ 4096 from
    this p.buffers count valid
  intro bs
  induction bs with
  | nil => simp [Pipe.consume.go]
  | cons b bs ih =>
    intro n all
    have head := all b List.mem_cons_self
    have tail := fun c (mem : c ∈ bs) => all c (List.mem_cons_of_mem _ mem)
    simp only [Pipe.consume.go]
    split
    · exact ih _ tail
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | ht
      · dsimp
        constructor
        · intro empty
          have len := congrArg List.length empty
          simp only [List.length_drop, List.length_nil] at len
          omega
        · rw [List.length_drop]
          omega
      · exact tail c ht

theorem ValidBuffers.push {p : Pipe} {bytes : List UInt8} (valid : ValidBuffers p)
    (nonempty : bytes ≠ []) (fits : bytes.length ≤ 4096) : ValidBuffers (p.push bytes) := by
  intro b hb
  simp only [Pipe.push, List.mem_append, List.mem_singleton] at hb
  rcases hb with old | rfl
  · exact valid b old
  · exact ⟨nonempty, by simpa using fits⟩

theorem ValidBuffers.merge {p : Pipe} {bytes : List UInt8} (valid : ValidBuffers p)
    (room : ∀ last, p.buffers.getLast? = some last →
      last.offset + last.bytes.length + bytes.length ≤ 4096) : ValidBuffers (p.merge bytes) := by
  intro b hb
  unfold Pipe.merge at hb
  cases last : p.buffers.getLast? with
  | none =>
    simp only [last] at hb
    exact valid b hb
  | some lastBuffer =>
    simp only [last, List.mem_append, List.mem_singleton] at hb
    rcases hb with old | rfl
    · exact valid b ((List.dropLast_sublist _).subset old)
    · have old := valid lastBuffer (List.mem_of_getLast? last)
      exact ⟨by simpa using (List.append_ne_nil_of_left_ne_nil old.1 (t := bytes)),
        by simpa [List.length_append, Nat.add_assoc] using room _ last⟩

end ProvableZdr.Gate.Proof.ReadTail

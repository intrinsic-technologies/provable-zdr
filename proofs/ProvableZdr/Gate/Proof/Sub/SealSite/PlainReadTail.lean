import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPremises
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReply

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser

/-- A read may have copied past its return count. Each byte after the used output is zero
or is still at the corresponding position in the pipe. -/
def OutputTail (s : KernelState) (base count : Nat) (pipe : List UInt8) : Prop :=
  ∀ k, k < count → Control.gateByte s (base + k) = some 0 ∨
    (k < pipe.length ∧ Control.gateByte s (base + k) = pipe[k]?)

/-- Appending to the pipe keeps every outstanding nonzero byte at its position. -/
theorem OutputTail.append {s u : KernelState} {base count : Nat} {p p' : List UInt8}
    (tail : OutputTail s base count p) (pre : p <+: p')
    (same : ∀ k, k < count → Control.gateByte u (base + k) = Control.gateByte s (base + k)) :
    OutputTail u base count p' := by
  obtain ⟨suffix, rfl⟩ := pre
  intro k hk
  rw [same k hk]
  rcases tail k hk with z | ⟨bound, value⟩
  · exact Or.inl z
  · exact Or.inr ⟨by simp; omega, by simpa [List.getElem?_append_left bound] using value⟩

/-- After a short read, the tail moves by the consumed count even if more bytes were copied. -/
theorem OutputTail.read {s u : KernelState} {base count copied consumed : Nat} {pipe : List UInt8}
    (tail : OutputTail s base count pipe) (avail : copied ≤ pipe.length)
    (copy : ∀ k, k < copied → Control.gateByte u (base + k) = pipe[k]?)
    (keep : ∀ k, copied ≤ k → k < count →
      Control.gateByte u (base + k) = Control.gateByte s (base + k)) :
    OutputTail u (base + consumed) (count - consumed) (pipe.drop consumed) := by
  intro k hk
  have inside : consumed + k < count := by omega
  rw [Nat.add_assoc]
  by_cases h : consumed + k < copied
  · right
    exact ⟨by simp; omega, by simpa [List.getElem?_drop, Nat.add_comm] using copy _ h⟩
  · rw [keep _ (by omega) inside]
    rcases tail _ inside with z | ⟨bound, eq⟩
    · exact Or.inl z
    · exact Or.inr ⟨by simp; omega, by simpa [List.getElem?_drop, Nat.add_comm] using eq⟩

theorem OutputTail.eof {s : KernelState} {base count : Nat} (tail : OutputTail s base count []) :
    ∀ k, k < count → Control.gateByte s (base + k) = some 0 := by
  intro k hk
  simpa using tail k hk

/-- The monitor observes exactly the consumed prefix, including an empty observation on EOF. -/
theorem sinkRead_of_pipeEdge (edge : PipeReadEdge) {h s w d u es c f id q n}
    (inv : Invariant installed h s w) (post : MachineInv u) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (count : c.args.arg3 ≠ 0) (file : (Edge.mk s d u es).callFile c = some f)
    (target : f.target = .pipe id) (waited : q.waited.isSome = true)
    (result : c.result = some n) (nonneg : 0 ≤ n) :
    ∃ bytes, Pid1OpenSites.Launch.SinkRead ⟨s, d, u, es⟩ c q n id bytes ∧
      bytes.size = n.toNat ∧ bytes.size ≤ c.args.arg3.toNat ∧
      ∀ k, k < bytes.size → bytes.data[k]? = (pipeContent s.external id)[k]? := by
  by_cases zero : n = 0
  · subst n
    obtain ⟨_, proc⟩ := post.procs
    exact ⟨.empty, ⟨⟨f, file, target⟩, nonneg, waited, count,
      HandlerWalks.empty_returned post.pid1.pid1Process proc.tasks pid result⟩, rfl, Nat.zero_le _,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨copied, used, fits, avail, leCopy, copy, _, _, ret, _⟩ :=
    edge inv step call pid nr count file target
  have usedEq := (ret n result).1 nonneg
  obtain ⟨bytes, read⟩ := memory_of_bytes (s := u) (a := c.args.arg2.toNat) (n := n.toNat)
    (fun k hk => by rw [copy k (by omega)]; simp [show k < (pipeContent s.external id).length by omega])
    (by omega)
  obtain ⟨size, seen⟩ := memory_bytes read
  refine ⟨bytes, ⟨⟨f, file, target⟩, nonneg, waited, count, ?_⟩, size, by omega, ?_⟩
  · simpa [returnedBytes, result, nonneg, pid, guard, pure, bind, Option.bind] using read
  · intro k hk
    exact (seen k (by omega)).symm.trans (copy k (by omega))

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain

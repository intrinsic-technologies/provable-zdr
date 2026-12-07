import ProvableZdr.Gate.Contracts.Launch.Inputs
import ProvableZdr.Gate.Contracts.Reply.SessionParse

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate

private theorem first_chunk_header {key body plain : ByteArray}
    (opened : openChunk key 0 body = some plain) : Llama2c.header <+: plain.data.toList := by
  unfold openChunk at opened
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at opened
  obtain ⟨_, _, p, _, _, accepted, rfl⟩ := opened
  have good : p.extract 0 Llama2c.hdrLen = octets Llama2c.header := by
    by_cases eqn : p.extract 0 Llama2c.hdrLen = octets Llama2c.header
    · exact eqn
    · simp [eqn, guard] at accepted
  have headerBytes := congrArg (fun (b : ByteArray) => b.data.toList) good
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, Nat.sub_zero,
    List.drop_zero, octets, List.toList_toArray] at headerBytes
  rw [← headerBytes]
  exact List.take_prefix ..

/-- Number of model bytes after authenticating j chunks of the published checkpoint. -/
private def sizeBefore (j : Nat) : Nat :=
  if j = chunkCount then Llama2c.ckptLen else j * 1048576

private theorem size_next {j : Nat} (lt : j < chunkCount) :
    sizeBefore j + chunkSize j = sizeBefore (j+1) := by
  have pre := Nat.ne_of_lt lt
  have total : Llama2c.ckptLen = 7160348928 := by decide
  by_cases last : j + 1 = chunkCount <;> simp [sizeBefore, chunkSize, pre, last, total] <;>
    unfold chunkCount at * <;> omega

private def ChunkPrefix (j : Nat) (w : ByteArray) : Prop :=
  w.size = sizeBefore j ∧ (j = 0 ∨ Llama2c.header <+: w.data.toList)

private theorem extend_prefix {key body w plain : ByteArray} {j : Nat}
    (lt : j < chunkCount) (old : ChunkPrefix j w) (opened : openChunk key j body = some plain) :
    ChunkPrefix (j+1) (w ++ plain) := by
  refine ⟨?_, Or.inr ?_⟩
  · rw [ByteArray.size_append, old.1, open_chunk_size opened, size_next lt]
  · rw [ByteArray.toList_data_append]
    rcases old.2 with rfl | header
    · have empty : w.data.toList = [] := List.eq_nil_of_length_eq_zero (by
        rw [Array.length_toList, ByteArray.size_data, old.1]
        rfl)
      rw [empty, List.nil_append]
      exact first_chunk_header opened
    · exact List.prefix_append_of_prefix header

private theorem finish_prefix {w : ByteArray} (assembled : ChunkPrefix chunkCount w) :
    w.data.toList = Llama2c.ckptBytes (w.data.toList.drop Llama2c.hdrLen) ∧
    Llama2c.BodyOk (w.data.toList.drop Llama2c.hdrLen) := by
  obtain ⟨size, zero | ⟨rest, eqn⟩⟩ := assembled
  · contradiction
  · have hdr : Llama2c.header.length = Llama2c.hdrLen := by decide +kernel
    constructor
    · rw [← eqn, ← hdr, List.drop_left]
      rfl
    · unfold Llama2c.BodyOk
      rw [List.length_drop, Array.length_toList, ByteArray.size_data, size]
      rfl

/-- Unroll a successful range traversal symbolically. The invariant carries only
the authenticated header and the number of model bytes consumed so far. -/
private theorem range_invariant {α : Type} {f : Nat → α → Option (ForInStep α)}
    (I : Nat → α → Prop) (n start : Nat) (bound : start+n ≤ chunkCount)
    {a out : α} (initial : I start a)
    (run : forIn (List.range' start n) a f = some out)
    (advance : ∀ j < chunkCount, ∀ a v, I j a → f j a = some v →
      ∃ b, v = .yield b ∧ I (j+1) b) : I (start+n) out := by
  induction n generalizing start a with
  | zero =>
    change some a = some out at run
    cases run
    exact initial
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons] at run
    cases value : f start a with
    | none => simp [value] at run
    | some v =>
      obtain ⟨b, rfl, after⟩ := advance start (by omega) a v initial value
      simp only [value, Option.bind_eq_bind, Option.bind_some] at run
      have tail := ih (start+1) (by omega) after run
      rwa [show start + (n + 1) = start + 1 + n by omega]

/-- A complete traversal of the request monitor's checkpoint chunks yields
the release header and body length at the fork cut. -/
theorem launch_weights_of_loop {kw keys fs rest weights}
    (loop : Contracts.Reply.chunkLoop kw keys chunkCount fs = some (rest,weights)) :
    weights.toList = Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen) ∧
    Llama2c.BodyOk (weights.toList.drop Llama2c.hdrLen) := by
  rw [packed_list]
  apply finish_prefix
  have run := (Contracts.Reply.forIn_loopFrom kw keys chunkCount 0 (fs,ByteArray.empty)).trans loop
  apply range_invariant (I := fun j (a : List Frame × ByteArray) => ChunkPrefix j a.2)
    (start := 0) (n := chunkCount) (by decide) (by exact ⟨rfl, Or.inl rfl⟩) run
  intro j lt a v initial next
  simp only [Contracts.Reply.chunkStep,Option.bind_eq_bind,Option.bind_eq_some_iff, Option.pure_def,Option.some.injEq] at next
  obtain ⟨⟨f, suffix⟩, _, plain, opened, rfl⟩ := next
  exact ⟨_, rfl, extend_prefix lt initial opened⟩

/-- The authenticated bytes reconstructed by weightsOf have the release checkpoint
header and body length. The proof covers all 6,829 iterations
without materializing or authenticating any hypothetical multi-gigabyte input. -/
theorem launch_weights {rx : Received} {weights : ByteArray} {rest : List Frame}
    (authenticated : weightsOf rx = some (weights, rest)) :
    weights.toList = Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen) ∧
    Llama2c.BodyOk (weights.toList.drop Llama2c.hdrLen) := by
  cases loaded : loadKeys rx with
  | none => simp [weightsOf, loaded] at authenticated
  | some keys =>
    obtain ⟨kw, keys, fs⟩ := keys
    simp only [weightsOf, loaded, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at authenticated
    obtain ⟨⟨tail, w⟩, run, rfl, rfl⟩ := authenticated
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
    change forIn (List.range' 0 chunkCount) (fs,ByteArray.empty) (Contracts.Reply.chunkStep kw keys) = _ at run
    rw [Contracts.Reply.forIn_loopFrom] at run
    exact launch_weights_of_loop run

end ProvableZdr.Gate.Proof

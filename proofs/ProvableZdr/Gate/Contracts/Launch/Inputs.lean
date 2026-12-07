import ProvableZdr.Spec.Gate.Statements
import LinuxUserProofs.Process.EngineProjection

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate

private theorem packed_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  next h =>
    rw [packed_loop b (i+1), List.reverse_cons, List.append_assoc, List.singleton_append]
    have h' : i < b.data.toList.length := by rw [Array.length_toList]; exact h
    have elt : b.get! i = b.data.toList[i] := by
      cases b with
      | mk a =>
        have ok : i < a.size := h
        change a[i]! = a.toList[i]
        rw [getElem!_pos a i ok, Array.getElem_toList]
    rw [elt, List.getElem_cons_drop h']
  next h =>
    have endAt : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_gt h
    rw [List.drop_eq_nil_of_le endAt, List.append_nil]
termination_by b.size - i
decreasing_by omega

theorem packed_list (b : ByteArray) : b.toList = b.data.toList :=
  (packed_loop b 0 []).trans (by simp)

/-- Each field supplied to /engine fits its input limit. Embedded NUL and LF
bytes map to a space even if the caller supplies a short or malformed request. -/
theorem launch_prompt_field (req : ByteArray) (offset : Nat) :
    Llama2c.promptOk (promptField req offset).toList := by
  let n := min Llama2c.promptCap (Hpke.fromBE (req.extract offset (offset + 2)))
  let raw := req.extract (offset + 2) (offset + 2 + n)
  let clean := fun (c : UInt8) => if c == 0 || c == 10 then 32 else c
  have listEq : (ByteArray.mk (raw.data.map clean)).toList = raw.data.toList.map clean := by
    rw [packed_list, ← Array.toList_map]
  change Llama2c.promptOk (ByteArray.mk (raw.data.map clean)).toList
  unfold Llama2c.promptOk
  rw [listEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map, Array.length_toList]
    change raw.size ≤ Llama2c.promptCap
    simp only [raw, ByteArray.size_extract]
    have cap : n ≤ Llama2c.promptCap := Nat.min_le_left ..
    omega
  all_goals
    intro h
    obtain ⟨c, _, eqn⟩ := List.mem_map.mp h
    by_cases bad : c == 0 || c == 10 <;> simp_all [clean]

/-- The session model and standalone engine specify the same stdin bytes. -/
theorem launch_stdin (req : ByteArray) : (lines req).toList =
    Llama2c.stdin (promptField req 0).toList (promptField req 512).toList := by
  simp only [lines, Llama2c.stdin, packed_list, ByteArray.toList_data_append,
    ByteArray.push, Array.toList_push, List.append_assoc]

/-- Successful detached decryption fixes the plaintext length by the index of
the bit vector returned by GCM-AD. -/
theorem gcm_open_size {key iv aad input plain : ByteArray}
    (opened : Hpke.gcmOpen key iv aad input = some plain) : plain.size = input.size - 16 := by
  unfold Hpke.gcmOpen at opened
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at opened
  obtain ⟨_, _, _, _, bits, _, rfl⟩ := opened
  change (Standards.NIST.GCM.bytesOfBits bits).toArray.size = _
  rw [Vector.size_toArray]
  change (input.extract 0 (input.size - 16)).size = input.size - 16
  rw [ByteArray.size_extract]
  omega

theorem open_chunk_size {key body plain : ByteArray} {j : Nat}
    (opened : openChunk key j body = some plain) : plain.size = chunkSize j := by
  unfold openChunk at opened
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at opened
  obtain ⟨_, bounds, p, decrypted, _, _, rfl⟩ := opened
  have len := gcm_open_size decrypted
  by_cases b : j < chunkCount && body.size == chunkSize j + 16
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at b
    omega
  · simp [b, guard] at bounds

end ProvableZdr.Gate.Proof

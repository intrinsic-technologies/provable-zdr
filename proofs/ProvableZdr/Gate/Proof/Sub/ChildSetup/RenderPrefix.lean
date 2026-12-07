import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderLoads

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser

/-- The first n rendered bytes have already been stored. -/
def Written (s : KernelState) (req : ByteArray) (n : Nat) : Prop :=
  ∀ j < n, Control.gateByte s (0x447bb0 + j) = some (lines req)[j]!

theorem Written.extend {s u req n b} (old : Written s req n) (put : PutByte s u (0x447bb0+n) b)
    (next : (lines req)[n]! = b) : Written u req (n+1) := by
  intro j lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with before | rfl
  · exact (put.2 _ (by omega)).trans (old j before)
  · rw [next]; exact put.1

theorem linesSize (req : ByteArray) :
    (lines req).size = (promptField req 0).size + 1 + (promptField req 512).size + 1 := by
  simp [lines, Nat.add_assoc]

private theorem pushBefore (b : ByteArray) {j : Nat} (lt : j < b.size) :
    (b.push 10)[j]! = b[j]! := by
  have hj : j < (b.push 10).size := by rw [ByteArray.size_push]; omega
  rw [getElem!_pos _ j hj, getElem!_pos _ j lt]
  exact Array.getElem_push_lt (by exact lt)

private theorem pushLast (b : ByteArray) : (b.push 10)[b.size]! = 10 := by
  rw [getElem!_pos (b.push 10) b.size (by rw [ByteArray.size_push]; omega)]
  exact Array.getElem_push_eq

theorem firstOutputByte {req : ByteArray} {j} (lt : j < (promptField req 0).size) :
    (lines req)[j]! = formatByte req[2+j]! := by
  have len := linesSize req
  rw [getElem!_pos (lines req) j (by omega)]
  unfold lines
  rw [ByteArray.getElem_append_left (by rw [ByteArray.size_push]; omega),
    ← getElem!_pos, pushBefore _ lt, promptFieldByte lt]

theorem firstOutputLF (req : ByteArray) : (lines req)[(promptField req 0).size]! = 10 := by
  have len := linesSize req
  rw [getElem!_pos (lines req) _ (by omega : (promptField req 0).size < (lines req).size)]
  unfold lines
  rw [ByteArray.getElem_append_left (by rw [ByteArray.size_push]; omega), ← getElem!_pos]
  exact pushLast _

theorem secondOutputByte {req : ByteArray} {j} (lt : j < (promptField req 512).size) :
    (lines req)[(promptField req 0).size+1+j]! = formatByte req[514+j]! := by
  have len := linesSize req
  rw [getElem!_pos (lines req) _ (by omega)]
  unfold lines
  rw [ByteArray.getElem_append_right (by rw [ByteArray.size_push]; omega), ← getElem!_pos]
  simpa only [ByteArray.size_push,Nat.add_sub_cancel_left,pushBefore _ lt] using promptFieldByte lt

theorem secondOutputLF (req : ByteArray) :
    (lines req)[(promptField req 0).size+1+(promptField req 512).size]! = 10 := by
  have len := linesSize req
  rw [getElem!_pos (lines req) _ (by omega)]
  unfold lines
  rw [ByteArray.getElem_append_right (by rw [ByteArray.size_push]; omega), ← getElem!_pos,
    ByteArray.size_push, Nat.add_sub_cancel_left]
  exact pushLast _

theorem Written.complete {s req} (old : Written s req (lines req).size) : bytesAt s 0x447bb0 (lines req) := by
  have byte := old 0 (by rw [linesSize]; omega)
  cases found : s.external.task? pid1 with
  | none => simp [Control.gateByte,found] at byte
  | some task =>
    cases vm : s.external.space? task.space with
    | none => simp [Control.gateByte,found,vm] at byte
    | some space =>
      apply Receive.bytesAt_of_observed_bytes found vm
      intro j
      have lt : j.val < (lines req).size := by simpa only [Array.length_toList,ByteArray.size] using j.isLt
      have h := old j.val lt
      rw [getElem!_pos (lines req) j.val lt] at h
      change Control.gateByte s (0x447bb0 + j.val) = some ((lines req).data.toList[j.val])
      simpa only [Array.getElem_toList,ByteArray.getElem_eq_getElem_data] using h

end ProvableZdr.Gate.Proof.Sub.ChildSetup

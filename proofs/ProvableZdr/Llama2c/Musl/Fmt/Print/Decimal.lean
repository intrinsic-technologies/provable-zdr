import ProvableZdr.Llama2c.Musl.Fmt.Print.DecimalWord
import ProvableZdr.Llama2c.Musl.Fmt.Print.Writes
import Init.Data.Nat.ToString

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs Stdio.Formats

private theorem byteLoop (b : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  next h =>
    have lt : i < b.data.toList.length := by rw [Array.length_toList]; exact h
    rw [byteLoop b (i+1), List.reverse_cons, List.append_assoc]
    conv => rhs; rw [List.drop_eq_getElem_cons lt]
    simp [ByteArray.get!, getElem!_pos, h]
  next h =>
    have le : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_gt h
    simp [List.drop_eq_nil_of_le le]
termination_by b.size - i

private theorem byteList (b : ByteArray) : b.toList = b.data.toList := by
  simpa [ByteArray.toList] using byteLoop b 0 []

theorem ascii_append (a b : String) : ascii (a ++ b) = ascii a ++ ascii b := by
  change ((a ++ b).toByteArray).toList = _
  change ((a ++ b).toByteArray).toList = a.toByteArray.toList ++ b.toByteArray.toList
  rw [String.toByteArray_append, byteList, byteList a.toByteArray, byteList b.toByteArray, ByteArray.toList_data_append]

theorem asciiDigit {d : Nat} (small : d < 10) : ascii (toString d) = [digit d] := by
  exact (by decide +kernel : ∀ i : Fin 10, ascii (toString i.val) = [digit i.val]) ⟨d, small⟩

theorem asciiQuotRem {n : Nat} (large : 10 ≤ n) :
    ascii (toString n) = ascii (toString (n/10)) ++ [digit (n%10)] := by
  change ascii n.repr = _
  rw [Nat.repr_eq_repr_append_repr large, ascii_append]
  exact congrArg (ascii (toString (n/10)) ++ ·) (asciiDigit (d := n%10) (by omega))

end ProvableZdr.Llama2c.Musl.Fmt.Print

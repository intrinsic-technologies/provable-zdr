import AesGcm.Spec.Program

namespace ProvableZdr.Gate.Proof.Crypto
open AesGcm.Spec.Program X86 Prelude

private def readCell (ram : Machine.Ram) (base : Nat) (acc : ByteArray) (i : Nat) :
    Except Machine.Fault ByteArray :=
  match ram[BitVec.ofNat 64 (base+i)]? with
  | some b => .ok (acc.push b)
  | none => .error (.unmappedMemory (BitVec.ofNat 64 (base+i)))

/-- A completed raw read identifies the size and each physical byte of the result. -/
theorem bytes_of_readOutput {initial final n data} (read : InPlace.readOutput initial final n = .ok data) :
    (InPlace.outputRegion initial n).HasBytes final.external data := by
  let base := (initial.regValue .r8).toNat
  let fetch := readCell final.external base
  have known (len : Nat) {bs : ByteArray}
      (read : (List.range len).foldlM fetch ByteArray.empty = .ok bs) :
      (⟨base, len⟩ : MemoryRegion).HasBytes final.external bs := by
    induction len generalizing bs with
    | zero =>
      change Except.ok ByteArray.empty = Except.ok bs at read
      cases read
      exact ⟨rfl, fun i => Fin.elim0 i⟩
    | succ len ih =>
      rw [List.range_succ, List.foldlM_append] at read
      cases prior : (List.range len).foldlM fetch ByteArray.empty with
      | error e => simp [prior, bind, Except.bind] at read
      | ok prev =>
        rw [prior] at read
        simp only [pure_bind, List.foldlM_cons, List.foldlM_nil, bind_pure] at read
        change readCell final.external base prev len = .ok bs at read
        obtain ⟨hsize, cells⟩ := ih prior
        change prev.size = len at hsize
        cases last : final.external[BitVec.ofNat 64 (base+len)]? with
        | none => simp [readCell, last] at read
        | some b =>
          obtain rfl : prev.push b = bs := by simpa [readCell, last] using read
          refine ⟨by change (prev.push b).size = len+1; simp [hsize], ?_⟩
          intro i
          by_cases lt : i.val < prev.size
          · simpa only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push,
              Array.getElem_push_lt lt] using cells ⟨i.val, lt⟩
          · have eq : i.val = prev.size := by
              have bound : i.val < prev.size + 1 := Nat.lt_of_lt_of_eq i.isLt (ByteArray.size_push ..)
              omega
            have result := last
            simpa only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push,
              eq, ← hsize, ByteArray.size, Array.getElem_push_eq] using result
  exact known n read

end ProvableZdr.Gate.Proof.Crypto

import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Llama2c

open X86 X86Proofs LinuxUser LinuxUserProofs

/-- A readable byte string, with a single final NUL in the specified span. -/
def CString (k : KernelData) (p : BitVec 64) (bs : List UInt8) : Prop :=
  0 ∉ bs ∧ Readable k p (bs.length + 1) ∧
  ∀ i (hi : i < (bs ++ [0]).length), memLoad k (p + BitVec.ofNat 64 i) 8 = (bs ++ [0])[i].toBitVec

namespace CString

theorem head {k p bs} (s : CString k p bs) :
    Readable k p 1 ∧ memLoad k p 8 = (bs.headD 0).toBitVec := by
  refine ⟨s.2.1.sub (by omega) (by omega), ?_⟩
  have first := s.2.2 0 (by simp)
  cases bs <;> simpa using first

theorem tail {k p x xs} (s : CString k p (x :: xs)) : CString k (p + 1) xs := by
  obtain ⟨nz, read, data⟩ := s
  have addr : (p + 1).toNat = p.toNat + 1 :=
    toNat_add_ofNat read.1 (show 1 < (x :: xs).length + 1 by simp)
  refine ⟨fun h => nz (List.mem_cons_of_mem _ h), read.sub (by omega) (by simp at *; omega), ?_⟩
  intro i hi
  have val := data (i+1) (by simpa using hi)
  have idx : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
    rw [BitVec.ofNat_add]
    bv_omega
  rw [idx]
  exact val

theorem head_nonzero {k p x xs} (s : CString k p (x :: xs)) : x.toBitVec ≠ 0 := by
  intro h
  have eq : x = 0 := UInt8.toBitVec_inj.mp h
  exact s.1 (eq ▸ List.mem_cons_self)

end CString
end ProvableZdr.Llama2c

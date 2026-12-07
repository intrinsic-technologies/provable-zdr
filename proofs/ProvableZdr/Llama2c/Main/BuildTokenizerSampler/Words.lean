import ProvableZdr.Llama2c.CallLegs.Shutdown
import X86Proofs.Program.ReadWrite.LE

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The physical word predicate used by the cuts. -/
abbrev Word := Composition.Word

theorem wordOfLoad {s : KernelState} {a : BitVec 64} {n : Nat} {v : BitVec (8*n)}
    (rd : Readable s.external a n) (positive : 0<n)
    (bound : a.toNat+n ≤ AddressSpace.userAddressLimit) (load : memLoad s.external a (8*n) = v) :
    Word s a n v.toNat := by
  obtain ⟨space,sel⟩ : ∃ space, s.external.currentSpace? = some space := by
    cases eq : s.external.currentSpace? with
    | some space => exact ⟨space,rfl⟩
    | none =>
      obtain ⟨mp,hit,_⟩ := rd.2 0 positive
      simp only [LinuxUserProofs.Memory.space,eq,Option.getD_none] at hit
      contradiction
  rw [←load]
  exact Composition.CallLegs.wordOfLoad sel rd bound

/-- A full frozen word uniquely determines the lifted read on the same
hardware stack. Both reads select the address space of the reached task. -/
theorem loadOfWord {s : KernelState} {a : BitVec 64} {n value : Nat}
    (rd : Readable s.external a n) (positive : 0<n)
    (bound : a.toNat+n ≤ AddressSpace.userAddressLimit)
    (word : Word s a n value) (fits : value < 2^(8*n)) :
    memLoad s.external a (8*n) = BitVec.ofNat (8*n) value := by
  let x := memLoad s.external a (8*n)
  obtain ⟨space,selected,actual⟩ := wordOfLoad rd positive bound (v:=x) rfl
  obtain ⟨other,selected',expected⟩ := word
  cases Option.some.inj (selected.symm.trans selected')
  have bytes := actual.symm.trans expected
  have recovered := leNat_congr (k:=n) (f:=fun i => UInt8.ofNat (x.toNat / 256^i))
    (g:=fun i => UInt8.ofNat (value / 256^i)) (fun i hi => by
      have atByte := congrArg (fun l : List UInt8 => l[i]?) bytes
      simpa [List.getElem?_map,List.getElem?_range,hi] using atByte)
  rw [leNat_digits n _ x.isLt,leNat_digits n value fits] at recovered
  apply BitVec.eq_of_toNat_eq
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] using recovered

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

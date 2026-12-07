import ProvableZdr.Gate.Proof.Crypto.Hkdf.InvocationRows
import ProvableZdr.Gate.Proof.Crypto.Word

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem observedWord {e : Edge} {initial a value} (v : EntryView e.after initial) (fp : Footprint v .hkdf)
    (read : wordAt e.after a value) (low : a+8 < 2^32) :
    (∀ j < 8, v.watch (BitVec.ofNat 64 (a+j))) ∧
      (⟨a,8⟩ : MemoryRegion).Word64At initial.external (BitVec.ofNat 64 value) := by
  have base : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have size := littleBytes_size value
  have watch := observedWatch (ptr := BitVec.ofNat 64 a) v fp (bytes := littleBytes 8 value)
    (by rw [base]; exact read) (by rw [base,size]; exact low)
  have all (j : Nat) (h : j < 8) : v.watch (BitVec.ofNat 64 (a+j)) := by
    rw [BitVec.ofNat_add]
    exact watch j (by rw [size]; exact h)
  exact ⟨all,word64_of_bytes (hasBytes_of_bytesAt v.pid v.vm read v.bytes (fun i => all i (by simpa only [size] using i.isLt)))⟩

/-- The observed Rust descriptor words determine the raw slice pointer. All 16 descriptor bytes and
every byte of each selected info slice remain in the entry view's watched set. -/
theorem inputWatch {e : Edge} {h ret state initial args} (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    {p : Vector (BitVec 64) 5}
    (valid : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial args.prk
      (expandInputs p args.suite args.label args.info args.length) args.length) :
    let inputs := expandInputs p args.suite args.label args.info args.length
    ∀ i : Fin inputs.size,
      (∀ j < 16, v.watch (BitVec.ofNat 64 ((initial.regValue .rdx).toNat+16*i.val+j))) ∧
      ∀ j < inputs[i].bytes.size, v.watch (inputs[i].address + BitVec.ofNat 64 j) := by
  intro inputs i
  have observed : RustSlicesAt e.after (reg e.after .rdx) (inputs.toList.map Hkdf.Spec.Program.Input.bytes) :=
    facts.observed.2.2.2.2.1
  have atIndex : (inputs.toList.map Hkdf.Spec.Program.Input.bytes)[i.val]? = some inputs[i].bytes := by
    simp [i.isLt]
  obtain ⟨ptr,ptrFits,word,len,bytes⟩ := observed i inputs[i].bytes atIndex
  have base : reg e.after .rdx = (initial.regValue .rdx).toNat := congrArg BitVec.toNat (v.registers .rdx).symm
  rw [base] at word len
  have length : args.length ∈ [12,16,32] := facts.observed.2.2.2.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at length
  obtain ⟨table,entries⟩ := valid.infoInMemoryIfWritten (Nat.le_of_eq facts.observed.2.1.symm) (by omega) (by omega)
  have bound : (initial.regValue .rdx).toNat + 16*inputs.size < 2^32 := table (by exact Nat.zero_lt_of_lt i.isLt)
  obtain ⟨raw,_,data⟩ := entries i
  have small := i.isLt
  let a := (initial.regValue .rdx).toNat + 16*i.val
  obtain ⟨lo,decoded⟩ := observedWord v facts.footprint word (by omega)
  obtain ⟨hi,_⟩ := observedWord v facts.footprint len (by omega)
  have first : tableEntry (sliceTable initial inputs.size) (2*i.val) = (⟨a,8⟩ : MemoryRegion) := by
    change (⟨(initial.regValue .rdx).toNat + 8*(2*i.val),8⟩ : MemoryRegion) = _
    simp [a,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [first] at raw
  have addr : inputs[i].address = BitVec.ofNat 64 ptr := Except.ok.inj (raw.2.symm.trans decoded.2)
  constructor
  · intro j hj
    by_cases lower : j < 8
    · exact lo j lower
    · have eq : a+j = a+8+(j-8) := by omega
      change v.watch (BitVec.ofNat 64 (a+j))
      rw [eq]
      exact hi (j-8) (by omega)
  · have same : inputs[i].address.toNat = ptr := by rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ptrFits]
    exact observedWatch (ptr := inputs[i].address) v facts.footprint (by rw [same]; exact bytes) data.1

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand

import ProvableZdr.Llama2c.Musl.Stdio.WriteBytes

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

def byteCount (c : Call) := (buffered c).toNat+(count c).toNat

theorem countOfEntries (c : Call) :
    ((iovCount c).setWidth 32).toNat=(entries c).length ∧ (entries c).length≠0 ∧ (entries c).length≤fastIovCount := by
  unfold entries iovCount
  split <;> simp only [List.length_cons,List.length_nil] <;> decide

theorem entriesSigned {c : Call} (small : byteCount c≤maxRwCount) : ∀ v∈entries c, v.length<2^63 := by
  have lim : maxRwCount<2^63 := by decide
  unfold entries
  simp only [byteCount] at small
  intro v h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    change (count c).toNat<2^63; omega
  · rcases List.mem_cons.mp h with rfl|last
    · change (buffered c).toNat<2^63; omega
    · obtain rfl := List.mem_singleton.mp last
      change (count c).toNat<2^63; omega

private theorem one (v : Iovec) (range : AddressSpace.isUserRange v.address v.length=true)
    (fits : v.length≤maxRwCount) : importIovecs [v]=.ok ⟨[v],v.length⟩ := by
  simp only [importIovecs,Nat.min_eq_left fits,range]; rfl

theorem unclamped {c : Call} (small : byteCount c≤maxRwCount)
    (source : AddressSpace.isUserRange (bytes c).toNat (count c).toNat=true)
    (pending : pos c≠base c → AddressSpace.isUserRange (base c).toNat (buffered c).toNat=true) :
    importIovecs (entries c)=.ok ⟨entries c,byteCount c⟩ := by
  by_cases empty : pos c=base c
  · simp only [entries,empty,↓reduceIte,byteCount,buffered,BitVec.sub_self,BitVec.toNat_zero,Nat.zero_add]
    exact one (callerVec c) source (by change (count c).toNat≤_; unfold byteCount at small; omega)
  · simp only [entries,empty,↓reduceIte]
    exact VectorLayout.importPair (bufferVec c) (callerVec c) (pending empty) source small

theorem contentsLength {c k sp bs} (holds : Contents k sp (entries c) bs) : byteCount c=bs.length := by
  by_cases empty : pos c=base c
  · simp only [entries,empty,↓reduceIte] at holds
    cases holds with
    | cons size _ tail =>
      cases tail
      simp only [byteCount,buffered,empty,BitVec.sub_self,BitVec.toNat_zero,Nat.zero_add,List.append_nil]
      exact size.symm
  · simp only [entries,empty,↓reduceIte] at holds
    cases holds with
    | cons left _ tail =>
      cases tail with
      | cons right _ done =>
        cases done
        simp only [List.append_nil,List.length_append,left,right]
        rfl

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest

import ProvableZdr.Gate.Proof.Successor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- PID 1 has resumed at one of the two measured RETs. Every read/write
cut is discharged by the PC or user phase. A valid document still needs
the key retained in the session's scalar slot. -/
theorem attest_live_wrapper_cut {m h s w} (live : gateUser s)
    (pc : s.RIP = 0x4000f8 ∨ s.RIP = 0x400157)
    (keyAt : ∀ key, siteAt h s ∈ [.attest,.document,.readFrame,.fail] →
      ((monAt m h).session.phase = .load key ∨ ∃ f, (monAt m h).session.phase = .sending f (.load key)) →
      AttestedKey m h s key) : WireRefinement m h s w := by
  have off : s.RIP.toNat ∉ Successor.wirePCs := by rcases pc with ip | ip <;> rw [ip] <;> decide +kernel
  simp only [Successor.wirePCs,List.mem_append,not_or] at off
  obtain ⟨⟨⟨⟨⟨loops,writes⟩,readWrapper⟩,writeWrapper⟩,readRet⟩,writeRet⟩ := off
  refine ⟨?_,fun _ _ _ _ _ called parent _ => (Successor.user_no_call live called parent).elim,
    fun _ atPC => (writes atPC).elim,fun _ _ _ _ _ called parent _ => (Successor.user_no_call live called parent).elim,
    fun _ _ atPC => (readWrapper atPC).elim,fun _ _ atPC => (writeWrapper atPC).elim,
    fun _ _ atPC => (readRet atPC).elim,fun _ _ atPC => (writeRet atPC).elim,?_,keyAt⟩
  · intro header _ atPC
    cases header <;> simp_all
  · intro _ lo _
    rcases pc with ip | ip <;> rw [ip] at lo <;> exfalso <;> revert lo <;> decide +kernel

/-- At a successful response the current edge supplies the first component
of AttestedKey, with the document decoded from the observed bytes. -/
theorem attest_key_at_response {m : Model} {h : List Edge} {e : Edge} {raw doc key : ByteArray}
    (seen : raw ∈ (m.nsm.observe e).2) (decoded : document raw = some doc)
    (selected : sk (rxAt m (h ++ [e])) = some key) (size : key.size = 32)
    (retained : bytesAt e.after 0x451040 key) : AttestedKey m (h ++ [e]) e.after key :=
  ⟨⟨h,e,[],raw,doc,rfl,seen,decoded,selected⟩,selected,size,retained⟩

end ProvableZdr.Gate.Contracts.Wire

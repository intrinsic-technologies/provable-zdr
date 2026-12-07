import ProvableZdr.Gate.Contracts.Wire.AttestCompleted
import ProvableZdr.Gate.Proof.ReplyCut

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- On a completed send, the prior attestation remains the witness for
the load phase. Only the saved scalar bytes require a memory frame. -/
theorem send_return_attested {m h e c w pre issued old ch f next b j}
    (wire : WireRefinement m h e.before w)
    (p : PendingSend m h e c w pre issued old ch f next b j)
    (owner : siteAt (h ++ [e]) e.after = siteAt h e.before)
    (phase : (monAt m (h ++ [e])).session.phase = next)
    (inputs : rxAt m (h ++ [e]) = rxAt m h)
    (kept : ∀ key, bytesAt e.before 0x451040 key → bytesAt e.after 0x451040 key)
    (key : ByteArray) (site : siteAt (h ++ [e]) e.after ∈ [.attest,.document,.readFrame,.fail])
    (loaded : (monAt m (h ++ [e])).session.phase = .load key ∨
      ∃ g, (monAt m (h ++ [e])).session.phase = .sending g (.load key)) :
    AttestedKey m (h ++ [e]) e.after key := by
  rw [phase] at loaded
  rcases loaded with rfl | ⟨g,rfl⟩
  · have oldKey := wire.attested key (owner ▸ site) (Or.inr ⟨f,p.phase⟩)
    obtain ⟨earlier,z,later,raw,doc,hist,seen,found,secret⟩ := oldKey.atResponse
    exact ⟨⟨earlier,z,later ++ [e],raw,doc,by simp [hist],seen,found,secret⟩,
      inputs ▸ oldKey.derived,oldKey.scalarSize,kept _ oldKey.scalar⟩
  · exact False.elim p.record

/-- At the live write return there is no fresh pending or blocked syscall.
Only the completed write and the attested-key history can apply. -/
theorem wire_at_write_return {m h s v e ret f next}
    (active : gateUser s) (pc : s.RIP.toNat = ReleasePC.writeRet)
    (sent : ReturnedSend m h s v e ret f next)
    (attest : ∀ key, siteAt h s ∈ [.attest,.document,.readFrame,.fail] →
      ((monAt m h).session.phase = .load key ∨ ∃ g, (monAt m h).session.phase = .sending g (.load key)) →
      AttestedKey m h s key) :
    WireRefinement m h s v := by
  constructor
  · intro header _ atPC
    cases header <;> rw [pc] at atPC <;> simp [ReleasePC.writeRet, ReleasePC.headerLoop,
      ReleasePC.headerRead, ReleasePC.bodyLoop, ReleasePC.bodyRead] at atPC
  · intro d u es c edge _ call pid _
    exact (Successor.user_no_call active call pid).elim
  · intro _ atPC
    rw [pc] at atPC
    exact ((by decide : ReleasePC.writeRet ∉ ReleasePC.frameWrites) atPC).elim
  · intro d u es c edge _ call pid _
    exact (Successor.user_no_call active call pid).elim
  · intro _ _ atPC
    rw [pc] at atPC
    exact ((by decide : ReleasePC.writeRet ∉ ReleasePC.readWrapper) atPC).elim
  · intro _ _ atPC
    rw [pc] at atPC
    exact ((by decide : ReleasePC.writeRet ∉ ReleasePC.writeWrapper) atPC).elim
  · intro _ _ atPC
    rw [pc] at atPC
    exact ((by decide : ReleasePC.writeRet ∉ ReleasePC.readRet :: ReleasePC.readChecks) atPC).elim
  · exact fun _ _ _ => ⟨e,ret,f,next,sent⟩
  · intro _ low _
    rw [pc] at low
    exact ((by decide : ¬ ReleasePC.recordScrub ≤ ReleasePC.writeRet) low).elim
  · exact attest

end ProvableZdr.Gate.Contracts.Wire

import ProvableZdr.Gate.Contracts.Receive.AttestSeedPointer
import ProvableZdr.Gate.Contracts.Receive.AttestMatchedDraw

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser CallSetup

/-- The scalar CALL sees the actual completed getrandom draw. Its saved
descriptor recovers the output pointer on the successful comparison arm. -/
theorem attest_scalar_from_wrapper (coverage : GateTransferCoverage)
    (origin : AttestReturnOrigin)
    {h callEdge after t w} (inv : Invariant installed (h ++ callEdge :: after) t w)
    (active : Control.selected callEdge.before)
    (call : CryptoCall .p256 callEdge 0x40154c) (pc : callEdge.before.RIP = 0x401547)
    (inside : ∀ e ∈ after, ¬ (ParentUser e.before ∧ e.before.RIP.toNat = 0x40154c ∧
      reg e.before .rsp = reg callEdge.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = 0x40154c ∧ reg t .rsp = reg callEdge.before .rsp)
    (cert : ImageCertificate .p256) (auth : Crypto.AtCall Crypto.secretOp) :
    ∃ seed : ByteArray, seed.size = 32 ∧ seed ∈ (rxAt installed (h ++ callEdge :: after)).draws ∧
    (match Standards.SECG.ECC.Keys.decodeSecret Hpke.domain seed with
     | none => ¬ success t
     | some _ => success t ∧ wordAt t 0x447bb0 32 ∧ bytesAt t (0x447bb0+8) seed) := by
  obtain ⟨v,snapshot⟩ := inv.prefix h.length callEdge (by simp)
  have before : Invariant installed h callEdge.before v := by simpa using snapshot
  obtain ⟨front,first,suffix,_,split,atGuard,record,slot,framed⟩ :=
    attest_draw_entry_pointer before active pc coverage
  obtain ⟨_,_,selected,ip⟩ := parentInstruction_source record
  obtain ⟨pre,draw,mid,c,seed,cut,called,parent,nr,ptr,size,read,kept⟩ :=
    attest_draw_from_matched_ret coverage origin atGuard selected ip slot
  subst front
  obtain ⟨_,found,_⟩ := atGuard.endpoint.pid1Process.task
  have seedAtGuard := returned_chunk_at atGuard.reached parent read atGuard.endpoint.refined.machine found
    (fun e mem j bound => by rw [ptr]; exact kept e mem j (size ▸ bound))
  rw [ptr] at seedAtGuard
  obtain ⟨_,present,_⟩ := before.endpoint.pid1Process.task
  have buffer := bytesAt_of_gateByte before.endpoint.refined.machine present seedAtGuard
    (fun j bound => framed ⟨j,size ▸ bound⟩)
  have seen : seed ∈ (rxAt installed (h ++ callEdge :: after)).draws := by
    apply List.mem_filterMap.mpr
    exact ⟨draw,by simp [split],by simp [called,parent,nr,read,guard]⟩
  exact ⟨seed,size,seen,attest_scalar_of_buffer inv size buffer call pc inside returned cert auth⟩

end ProvableZdr.Gate.Proof.Receive

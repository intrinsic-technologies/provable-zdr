import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmEncoderWindow

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources
open KfSigkill.SessionRbxParts

private def tailRow : Row where
  anchors := [Span.at 0x402eb8]
  live := [⟨0x402ec0,0x402ef4,[]⟩]
  bytes := [(0x447a98,0x447aa0)]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem tailClosed : tailRow.closed = true := by kept_closed tailRow

private theorem noCalls (p : Span) (member : p ∈ tailRow.live) : CallMissesP tailRow p where
  pending _ parts _ call on := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    obtain rfl := List.mem_singleton.mp member
    exact False.elim (sys_off (by decide +kernel) parts.machine found (.inl phase) on)
  blocked _ parts _ _ _ wait found phase on := by
    obtain rfl := List.mem_singleton.mp member
    exact False.elim (sys_off (by decide +kernel) parts.machine found (.inr (.inl ⟨wait,phase⟩)) on)
  crypto _ _ _ call on := by
    obtain rfl := List.mem_singleton.mp member
    exact False.elim (crypto_off (by decide +kernel) call on)

/-- From the encoder's entry to the fd reload, the encoded request and its iovecs leave the
saved NSM descriptor intact. -/
theorem nsm_spill_at_reload
    (atStart : ∀ {g t v}, Invariant installed g t v → SourceFacts g t → Control.selected t →
      t.RIP = 0x402d7e → memLoad t.external 0x447a98 64 = 0)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x402ef4) : memLoad s.external 0x447a98 64 = 0 := by
  have pos : ∃ p ∈ tailRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x402ec0,0x402ef4,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,_,_,i,cut,prior,dec,active,anch,_,bytes,_⟩ :=
    Row.holds_of_partsP _ tailClosed (by simp [tailRow]) noCalls (by simp [tailRow]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) pos
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x402eb8 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have step := anchor_step inv cut dec
    have same : e.after.external = e.before.external :=
      (WriteCensus.fastStepExactBacking F4011a0P07.row402eb8 prior.endpoint.refined.machine active ip step).2
    have post : memLoad e.after.external 0x447a98 64 = 0 := same ▸
      nsm_spill_after_encoder atStart prior (src_at src cut) active ip
    have effect := (F4011a0P07.step402eb8 prior active ip step).1
    have both : Control.selected e.after := ⟨effect.current.trans active.1,effect.task ▸ active.2⟩
    obtain ⟨_,after⟩ := after_inv inv cut
    apply Eq.trans _ post
    apply Receive.memLoad_of_gateByte_eq after.endpoint.refined.machine both inv.endpoint.refined.machine on
      (by decide) (by decide) (by decide)
    intro j hj
    exact bytes _ ⟨(0x447a98,0x447aa0),by simp [tailRow],by dsimp; omega,by change j < 8 at hj; dsimp; omega⟩
  · cases bad

end ProvableZdr.Gate.Proof.Sub.Pid1Table

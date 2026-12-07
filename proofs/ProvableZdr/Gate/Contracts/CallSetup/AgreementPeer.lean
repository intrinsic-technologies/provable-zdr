import ProvableZdr.Gate.Contracts.CallSetup.PeerCopyJoin
import ProvableZdr.Gate.Contracts.CallSetup.PeerClearRows
import ProvableZdr.Gate.Contracts.Receive.LoadAgreement

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Receive

private def skipped (j : Nat) (s : KernelState) : Prop :=
  if j ≤ 73 then (s.regValue .rbp).setWidth 8 = 1
  else if j = 74 then (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false
  else False

private theorem clearStep (j : Fin peerClearPath.steps) {h s i u es}
    (m : Control.MachineControl h s) (sel : Control.selected s) (pc : s.RIP = peerClearPath.pc j.val)
    (run : Engine.step P s (.run i) = .next u es) (hit : parentAt u (peerClearPath.pc (j.val+1))) :
    KernelTables s u ∧ (skipped j.val s → skipped (j.val+1) u) ∧
    ∀ n < 65, Control.gateByte u (0x447a50+n) = Control.gateByte s (0x447a50+n) := by
  by_cases store : j.val < 73
  · obtain ⟨tables,bp,bytes⟩ := peerClearStore ⟨j.val,store⟩ m sel pc run
    exact ⟨tables,fun bad => by simpa [skipped,show j.val ≤ 73 by omega,show j.val + 1 ≤ 73 by omega,bp] using bad,bytes⟩
  have last : j.val < 75 := j.isLt
  rcases (show j.val = 73 ∨ j.val = 74 by omega) with idx | idx
  · rw [idx] at pc ⊢
    obtain ⟨_,_,tables,hold,ext⟩ := LoadOp.step m sel 0x40217e (.testR8R8Rex 0x40 0xed)
      (by decide +kernel) pc trivial run
    have same : u.external = s.external := ext
    refine ⟨tables,fun bad => ?_,fun _ _ => by simp only [Control.gateByte,same]⟩
    change (s.regValue .rbp).setWidth 8 = 1 at bad
    have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
        (((s.regValue .rbp).setWidth 8 &&& (s.regValue .rbp).setWidth 8) == 0) := hold.flags.2.2.2.1
    rw [bad] at zf
    exact zf
  · rw [idx] at pc hit ⊢
    obtain ⟨_,act,ext,_,_,next⟩ := loadJump_step (pc := 0x402181) (jf := .jcc32 5 0x7ec)
      (by simp [loadJumps]) m sel pc run
    refine ⟨by unfold KernelTables; rw [ext],fun bad => ?_,fun _ _ => by simp only [Control.gateByte,ext]⟩
    obtain ⟨ctx,seen,arrived⟩ := hit
    obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext act.1 act.2))
    change u.RIP = 0x402187 at arrived
    change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at bad
    rw [arrived] at next
    simp [jumpNextPC,condHolds,bad,branchTarget] at next

private theorem advancePeer {h s u v} (source : CopiedPeer h s) (suffix : List Edge)
    (m : Control.MachineControl v u) (sel : Control.selected u)
    (kept : ∀ n < 65, Control.gateByte u (0x447a50+n) = Control.gateByte s (0x447a50+n)) :
    CopiedPeer (h ++ suffix) u := by
  apply CopiedPeerAt.append source suffix
  intro bs size bytes
  apply Receive.bytesAt_of_gateBytes m sel
  intro j
  rw [kept j.val (size ▸ j.isLt)]
  exact Receive.gateByte_of_bytesAt bytes j.val j.isLt

/-- The clearing loop erases the decoder's temporary output. Falling through its
final JNE rules out the earlier skip, leaving the copied ECDH peer. -/
theorem peerAfterClear (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402187) : CopiedPeer h s := by
  let F (j : Nat) (h : List Edge) (t : KernelState) := CopiedPeer h t ∨ skipped j t
  have result : Solo pid1 s ∧ F 75 h s := by
    apply historyField_of_path_steps_when (b := peerClearPath) FramesAt (fun f => f.prefix)
      (fun _ prior => peerClearIncoming cover prior) 0 F (by decide +kernel) _ _
      frames inv (k := 75) (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩
    · intro j hist e view old
      rcases old with ok | bad
      · exact Or.inl (CopiedPeerAt.quiet ok [e] view)
      · right
        by_cases low : j ≤ 73
        · simpa only [skipped,ite_eq_left low,Receive.register_view view .rbp] using bad
        · have flags : e.after.RFLAGS = e.before.RFLAGS := (congrArg (·.RFLAGS) view.cpu).trans rfl
          simpa only [skipped,ite_eq_right low,flags] using bad
    · intro j _ hist t v i u es w localFrames prior act ip prev run after hit
      obtain ⟨tables,skip,keep⟩ := clearStep j prior.endpoint.refined.machine act ip run hit
      have curr : F j.val hist t := by
        by_cases first : j.val = 0
        · rw [first] at ip ⊢
          exact peerAtClearEntry rmi cover sb handlers localFrames prior act ip
        · exact prev (by omega)
      have actU : Control.selected u := by unfold Control.selected; rw [tables]; exact act
      exact ⟨tables,curr.elim (fun ok => Or.inl (advancePeer ok [_] after.endpoint.refined.machine actU keep))
        (fun bad => Or.inr (skip bad))⟩
  exact result.2.elim id False.elim

/-- The 65 peer bytes passed to ECDH come from the successful SEC1 decoder call
in this history, including the optional memcpy, its return, and all setup stores. -/
theorem agreementPeer_at (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402288) : CopiedPeer h s := by
  refine (historyField_of_path_steps_when (b := agreementPath) FramesAt (fun f => f.prefix)
    (fun _ prior => agreement_incoming cover prior) 0 (fun _ => CopiedPeer) (by decide +kernel)
    (fun e view ok => CopiedPeerAt.quiet ok [e] view) ?_ frames inv (k := 27) (by decide) (by decide +kernel)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  intro j _ hist t v i u es w localFrames prior act ip prev run after _
  obtain ⟨tables,keep⟩ := agreement_keeps_peer j prior.endpoint.refined.machine act ip run
  have src : CopiedPeer hist t := by
    by_cases first : j.val = 0
    · rw [first] at ip
      exact peerAfterClear rmi cover sb handlers localFrames prior act ip
    · exact prev (by omega)
  have actU : Control.selected u := by unfold Control.selected; rw [tables]; exact act
  exact ⟨tables,advancePeer src [_] after.endpoint.refined.machine actU keep⟩


theorem peerAfterClear_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402187) : CopiedPeer h s := by
  let F (j : Nat) (h : List Edge) (t : KernelState) := CopiedPeer h t ∨ skipped j t
  have result : Solo pid1 s ∧ F 75 h s := by
    apply historyField_of_path_steps_when (b := peerClearPath) (fun g => Q g ∧ FramesAt g)
      (fun q => ⟨L.trunc q.1, FramesAt.prefix q.2⟩)
      (fun q prior => (L.past q.1).incoming prior peerClearChecked (by decide +kernel)) 0 F (by decide +kernel) _ _
      ⟨q, frames⟩ inv (k := 75) (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩
    · intro j hist e view old
      rcases old with ok | bad
      · exact Or.inl (CopiedPeerAt.quiet ok [e] view)
      · right
        by_cases low : j ≤ 73
        · simpa only [skipped,ite_eq_left low,Receive.register_view view .rbp] using bad
        · have flags : e.after.RFLAGS = e.before.RFLAGS := (congrArg (·.RFLAGS) view.cpu).trans rfl
          simpa only [skipped,ite_eq_right low,flags] using bad
    · intro j _ hist t v i u es w localFacts prior act ip prev run after hit
      obtain ⟨tables,skip,keep⟩ := clearStep j prior.endpoint.refined.machine act ip run hit
      have curr : F j.val hist t := by
        by_cases first : j.val = 0
        · rw [first] at ip ⊢
          exact peerAtClearEntry_when L handlers localFacts.1 localFacts.2 prior act ip
        · exact prev (by omega)
      have actU : Control.selected u := by unfold Control.selected; rw [tables]; exact act
      exact ⟨tables,curr.elim (fun ok => Or.inl (advancePeer ok [_] after.endpoint.refined.machine actU keep))
        (fun bad => Or.inr (skip bad))⟩
  exact result.2.elim id False.elim

theorem agreementPeer_at_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402288) : CopiedPeer h s := by
  refine (historyField_of_path_steps_when (b := agreementPath) (fun g => Q g ∧ FramesAt g)
    (fun q => ⟨L.trunc q.1, FramesAt.prefix q.2⟩)
    (fun q prior => agreement_incoming_on (L.past q.1).transfers prior) 0 (fun _ => CopiedPeer) (by decide +kernel)
    (fun e view ok => CopiedPeerAt.quiet ok [e] view) ?_ ⟨q, frames⟩ inv (k := 27) (by decide) (by decide +kernel)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  intro j _ hist t v i u es w localFacts prior act ip prev run after _
  obtain ⟨tables,keep⟩ := agreement_keeps_peer j prior.endpoint.refined.machine act ip run
  have src : CopiedPeer hist t := by
    by_cases first : j.val = 0
    · rw [first] at ip
      exact peerAfterClear_when L handlers localFacts.1 localFacts.2 prior act ip
    · exact prev (by omega)
  have actU : Control.selected u := by unfold Control.selected; rw [tables]; exact act
  exact ⟨tables,advancePeer src [_] after.endpoint.refined.machine actU keep⟩

end ProvableZdr.Gate.Proof.CallSetup

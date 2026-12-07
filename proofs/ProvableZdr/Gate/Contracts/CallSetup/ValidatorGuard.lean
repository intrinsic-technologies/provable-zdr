import ProvableZdr.Gate.Contracts.CallSetup.PeerContinuation
import ProvableZdr.Gate.Contracts.CallSetup.ForwardField

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 CryptoBridge Census

/-- Follow a validator's first return to the end of its guard. Each failed
return is excluded by the measured conditional branch leading to the copy. -/
theorem validatorOriginAfterGuard (k : ValidatorSite) (p : InstructionPath)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    (incoming : NoExceptionalIncoming p) (start : p.pc 0 = BitVec.ofNat 64 k.continuation)
    (nonempty : 0 < p.steps)
    (pcs : ∀ j : Fin p.steps, ¬ ChildWindow (p.pc j.val).toNat ∧ p.pc (j.val+1) ≠ 0x400000)
    (failure : Nat → KernelState → Prop)
    (failed : ∀ s, ¬ success s → failure 0 s) (finish : ∀ s, failure p.steps s → False)
    (quiet : ∀ {j s u}, SameProcessView s u → failure j s → failure j u)
    (advance : ∀ j : Fin p.steps, ∀ {h s w i u es}, Invariant installed h s w →
      Control.selected s → s.RIP = p.pc j.val → Engine.step P s (.run i) = .next u es →
      parentAt u (p.pc (j.val+1)) → u.external = s.external ∧ (failure j.val s → failure (j.val+1) u))
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = p.pc p.steps) : k.Copied h s 0x447bb8 := by
  let F (j : Nat) (hist : List Edge) (t : KernelState) := k.Copied hist t 0x447bb8 ∨ failure j t
  have result : Solo pid1 s ∧ F p.steps h s := by
    apply historyField_of_path_steps_when (b := p) FramesAt (fun f => f.prefix)
      (fun _ prior => incoming prior) 0 F (fun j _ => pcs j) _ _ frames inv nonempty (Nat.le_refl _)
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
    · intro j hist e view old
      exact old.imp (fun ok => ok.quiet [e] view) (quiet view)
    · intro j _ hist t v i u es w localFrames prior act ip prev step _ arrived
      obtain ⟨ext,transfer⟩ := advance j prior act ip step arrived
      have bytes (b : ByteArray) (old : bytesAt t 0x447bb8 b) : bytesAt u 0x447bb8 b := by
        simpa only [bytesAt,Spec.Gate.memory,ext] using old
      refine ⟨by unfold KernelTables; rw [ext],?_⟩
      by_cases first : j.val = 0
      · rw [first] at ip transfer
        by_cases ok : success t
        · have origin := validatorOriginAtContinuation k rmi cover sb handlers localFrames prior act
            (ip.trans start) ⟨t,.run i,u,es⟩ rfl ok
          exact Or.inl (by simpa using origin.append [] (fun b _ => bytes b))
        · exact Or.inr (first ▸ transfer (failed t ok))
      · rcases prev (by omega) with good | bad
        · exact Or.inl (good.append [_] (fun b _ => bytes b))
        · exact Or.inr (transfer bad)
  exact result.2.elim id (fun bad => (finish _ bad).elim)


theorem validatorOriginAfterGuard_when (k : ValidatorSite) (p : InstructionPath)
    {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h p) (start : p.pc 0 = BitVec.ofNat 64 k.continuation)
    (nonempty : 0 < p.steps)
    (pcs : ∀ j : Fin p.steps, ¬ ChildWindow (p.pc j.val).toNat ∧ p.pc (j.val+1) ≠ 0x400000)
    (failure : Nat → KernelState → Prop)
    (failed : ∀ s, ¬ success s → failure 0 s) (finish : ∀ s, failure p.steps s → False)
    (quiet : ∀ {j s u}, SameProcessView s u → failure j s → failure j u)
    (advance : ∀ j : Fin p.steps, ∀ {h s w i u es}, Invariant installed h s w →
      Control.selected s → s.RIP = p.pc j.val → Engine.step P s (.run i) = .next u es →
      parentAt u (p.pc (j.val+1)) → u.external = s.external ∧ (failure j.val s → failure (j.val+1) u))
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = p.pc p.steps) : k.Copied h s 0x447bb8 := by
  let F (j : Nat) (hist : List Edge) (t : KernelState) := k.Copied hist t 0x447bb8 ∨ failure j t
  have result : Solo pid1 s ∧ F p.steps h s := by
    apply historyField_of_path_steps_when (b := p) (fun g => Q g ∧ FramesAt g)
      (fun q => ⟨L.trunc q.1, FramesAt.prefix q.2⟩) (fun q prior => incoming q.1 prior) 0 F (fun j _ => pcs j) _ _
      ⟨q, frames⟩ inv nonempty (Nat.le_refl _)
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
    · intro j hist e view old
      exact old.imp (fun ok => ok.quiet [e] view) (quiet view)
    · intro j _ hist t v i u es w localFacts prior act ip prev step _ arrived
      obtain ⟨ext,transfer⟩ := advance j prior act ip step arrived
      have bytes (b : ByteArray) (old : bytesAt t 0x447bb8 b) : bytesAt u 0x447bb8 b := by
        simpa only [bytesAt,Spec.Gate.memory,ext] using old
      refine ⟨by unfold KernelTables; rw [ext],?_⟩
      by_cases first : j.val = 0
      · rw [first] at ip transfer
        by_cases ok : success t
        · have origin := validatorOriginAtContinuation_when k L handlers localFacts.1 localFacts.2 prior act
            (ip.trans start) ⟨t,.run i,u,es⟩ rfl ok
          exact Or.inl (by simpa using origin.append [] (fun b _ => bytes b))
        · exact Or.inr (first ▸ transfer (failed t ok))
      · rcases prev (by omega) with good | bad
        · exact Or.inl (good.append [_] (fun b _ => bytes b))
        · exact Or.inr (transfer bad)
  exact result.2.elim id (fun bad => (finish _ bad).elim)

end ProvableZdr.Gate.Proof.CallSetup

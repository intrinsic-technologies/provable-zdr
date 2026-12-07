import ProvableZdr.Gate.Proof.CryptoReturn
import ProvableZdr.Gate.Contracts.CallSetup.Census
import ProvableZdr.Gate.Contracts.CallSetup.Return
import ProvableZdr.Gate.Proof.Crypto.AtCall

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

private abbrev HistoryEdges := CryptoBridge.Edges pid1 (fun _ _ _ => True)

private theorem reachedEdges {m h s} (reach : Reached m h s) : ∃ initial, HistoryEdges initial h s := by
  induction reach with
  | boot => exact ⟨_, .nil⟩
  | snoc _ step ih =>
    obtain ⟨initial, path⟩ := ih
    exact ⟨initial, acceptedEdges_snoc path step⟩

private theorem afterCall {pre e post s t} (path : HistoryEdges s (pre ++ e :: post) t) :
    HistoryEdges e.after post t := by
  induction pre generalizing s with
  | nil => cases path with | cons _ _ tail => exact tail
  | cons _ _ ih => cases path with | cons _ _ tail => exact ih tail

private def atContinuation (pc sp : Nat) (s : KernelState) :=
  ParentUser s ∧ s.RIP.toNat = pc ∧ reg s .rsp = sp

private theorem firstReturn {pc sp s post t} (edges : HistoryEdges s post t)
    (inside : ∀ e ∈ post, ¬ atContinuation pc sp e.before)
    (returned : atContinuation pc sp t) : UntilReturn pc sp s t := by
  induction edges with
  | nil => exact .returned returned.1 returned.2.1 returned.2.2
  | cons first _ _ ih =>
    exact .more (inside _ List.mem_cons_self) first
      (ih (fun e h => inside e (List.mem_cons_of_mem _ h)) returned)

/-- Recover the first Linux return interval and the CALL's archived invariant
from one reached history. The result and the SysV frame use the same interval. -/
theorem crypto_interval_of_history {pre post : List Edge} {e : Edge} {im entry ret t w}
    (inv : Invariant installed (pre ++ e :: post) t w)
    (call : CryptoCall im e ret) (entered : e.after.RIP.toNat = entry)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = ret ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = ret ∧ reg t .rsp = reg e.before .rsp) :
    ∃ old, Invariant installed pre e.before old ∧ CallReturned entry e.after t := by
  obtain ⟨old, archived⟩ := inv.prefix pre.length e (by simp)
  have src : Invariant installed pre e.before old := by simpa using archived
  obtain ⟨initial, path⟩ := reachedEdges inv.reached
  have pathToReturn := firstReturn (afterCall path) inside returned
  have pushed := (CallSetup.call_push src.endpoint.refined.machine call).tables
  have parent : ParentUser e.after := by
    change e.after.external.current = some pid1 ∧ _
    rw [pushed]
    exact CallSetup.active call
  obtain ⟨i, dec, ordinary⟩ := call.run
  have step : Engine.step P e.before e.decision = .next e.after e.events := by
    rw [dec, call.events]; exact ordinary.step
  have bound := (CallSetup.return_pc call).2.2
  refine ⟨old,src,?_⟩
  exact ⟨⟨_, src.reached.snoc step⟩, parent, entered, ret, CallSetup.return_word call, by omega, call.stack.symm ▸ pathToReturn⟩

/-- `Crypto.AtCall.resultOfHistory` from the setup at the CALL's prefix and the contract. -/
theorem Crypto.AtCall.resultOfHistory_at (wrapper : CryptoBridge.Wrapper)
    {pre post : List Edge} (setupAt : Crypto.SetupAt (Crypto.operation wrapper).2 pre)
    (contract : Crypto.Contract (Crypto.operation wrapper).2) {e : Edge} {ret t w}
    (inv : Invariant installed (pre ++ e :: post) t w)
    (source : e.before.RIP.toNat ∈ (Crypto.operation wrapper).2.sites)
    (call : CryptoCall (Crypto.operation wrapper).2.image e ret)
    (entry : e.after.RIP.toNat = (Crypto.operation wrapper).2.entry)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = ret ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = ret ∧ reg t .rsp = reg e.before .rsp)
    (image : ImageCertificate (Crypto.operation wrapper).2.image)
    (args : (Crypto.operation wrapper).1) (seen : (Crypto.operation wrapper).2.observed e.after args) :
    (Crypto.operation wrapper).2.result e.after t args := by
  obtain ⟨_,src,interval⟩ := crypto_interval_of_history inv call entry inside returned
  exact Crypto.AtCall.result_at wrapper setupAt contract src.reached src source call interval image args seen

/-- Evaluate an earlier wrapper at its first return in the actual joint
history. The CALL's setup and reachability come from its archived cursor; the
return interval comes from the accepted decisions between the CALL and RET. -/
theorem Crypto.AtCall.resultOfHistory (wrapper : CryptoBridge.Wrapper)
    (facts : Crypto.AtCall (Crypto.operation wrapper).2)
    {pre post : List Edge} {e : Edge} {ret t w}
    (inv : Invariant installed (pre ++ e :: post) t w)
    (source : e.before.RIP.toNat ∈ (Crypto.operation wrapper).2.sites)
    (call : CryptoCall (Crypto.operation wrapper).2.image e ret)
    (entry : e.after.RIP.toNat = (Crypto.operation wrapper).2.entry)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = ret ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = ret ∧ reg t .rsp = reg e.before .rsp)
    (image : ImageCertificate (Crypto.operation wrapper).2.image)
    (args : (Crypto.operation wrapper).1) (seen : (Crypto.operation wrapper).2.observed e.after args) :
    (Crypto.operation wrapper).2.result e.after t args := by
  obtain ⟨_,src,interval⟩ := crypto_interval_of_history inv call entry inside returned
  exact Crypto.AtCall.result wrapper facts src.reached src source call interval image args seen

end ProvableZdr.Gate.Proof

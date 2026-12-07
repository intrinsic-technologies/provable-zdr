import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.ReplyOffsetRow
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssue
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdCalls
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Census.Prov.ConfigStores
import ProvableZdr.Gate.Census.Prov.WordMemory

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkDeadline
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1Stack.ClaimsJCopy
open KfSigkill KfSigkill.SessionRbxParts Sub.Pid1OpenSites.NoChild

private theorem transfers {h s w} (inv : Invariant installed h s w) (past : Past h) :
    PriorTransfers h := Sub.MTruncate.priorTransfers_of_machines inv (by
      intro e mem
      obtain ⟨pre,tail,cut⟩ := List.append_of_mem mem
      exact (past cut).machine)

private theorem issue : SavedCopies.IssueBounds replyOffsetRow.Q := by
  have range : ConfigFd.Issue.InConfig replyOffsetRow.Q := by
    rintro a ⟨p,mem,lo,hi⟩
    obtain rfl : p = (0x44e038,0x44e040) := List.mem_singleton.mp mem
    exact ⟨Nat.le_trans (by decide : 0x44e008 ≤ 0x44e038) lo,hi⟩
  intro h s w i u es inv parts past on site step
  exact ConfigFd.Issue.cfgBounds_at_issue range inv ⟨parts,past,transfers inv past⟩ on site step

private def outputClear (pc : Nat) : Bool := Id.run do
  let some obj := outputObject pc | return false
  let some start := objStart obj | return false
  return decide (start + obj.capacity ≤ 0x44e038 ∨ 0x44e040 ≤ start)

private theorem outputs : ReleasePC.cryptoCalls.all (fun c => outputClear c.1) = true := by decide +kernel

private theorem crypto {h w im e ret} (inv : Invariant installed h e.before w)
    (parts : Parts h e.before) (past : Past h) (call : CryptoCall im e ret) :
    ∀ a, replyOffsetRow.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  have place : OutputInObject h e.before e.after im := by
    by_cases scalar : e.before.RIP = 0x401547
    · obtain ⟨s,d,u,es⟩ := e
      obtain ⟨i,dec,_⟩ := call.run
      change d = .run i at dec
      subst d
      exact placement_401547 inv call scalar
    · exact placement_of_parts inv parts past (transfers inv past) call scalar
  have safe := List.all_eq_true.mp outputs _ call.call
  change outputClear e.before.RIP.toNat = true at safe
  cases objEq : outputObject e.before.RIP.toNat with
  | none => simp [outputClear,objEq] at safe
  | some obj =>
    cases startEq : objStart obj with
    | none => simp [outputClear,objEq,startEq] at safe
    | some start =>
      have apart : start + obj.capacity ≤ 0x44e038 ∨ 0x44e040 ≤ start := by
        simpa [outputClear,objEq,startEq] using safe
      obtain ⟨base,atBase,bounds⟩ := place obj objEq
      have eq := objStart_at startEq atBase
      rintro a ⟨p,mem,lo,hi⟩ inside
      obtain rfl : p = (0x44e038,0x44e040) := List.mem_singleton.mp mem
      obtain ⟨lb,ub⟩ := bounds _ inside
      change 0x44e038 ≤ a at lo
      change a < 0x44e040 at hi
      omega

private theorem calls (p : Span) : CallMissesP replyOffsetRow p where
  pending inv parts past call _ := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact (SavedCopies.qWrites issue inv parts past).pending _ _ found phase
  blocked inv parts past task entry wait found phase _ :=
    (parts.stop.pid1WaitArgs found phase).writeDisjoint
      ((SavedCopies.qWrites issue inv parts past).blocked task entry wait found phase)
  crypto inv parts past call _ := crypto inv parts past call

/-- The reply offset read before the clock call is the value PID 1 stored at boot. -/
theorem replyOffset {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4036ab) : memLoad s.external 0x44e038 64 = 500200 := by
  have site : ∃ p ∈ replyOffsetRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x40133a,0x40443f,[]⟩, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,cut,prior,dec,on,anch,_,bytes,_⟩ :=
    Row.holds_srcP replyOffsetRow replyOffsetRow_closed (by simp [replyOffsetRow]) (fun p _ => calls p)
      (by simp [replyOffsetRow]) inv src _ (here_capture sel) site
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,empty,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have anchor : e.before.RIP = 0x400b15 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have step := anchor_step inv cut dec
    have stored := configuredReply_at_store prior on anchor step
    have ext := (F400980P0.row400b15.step prior.endpoint.refined.machine on anchor step).2
    have old := WordAt.of_bss_load (addr := 0x44e038) (val := 500200)
      prior.endpoint.refined.machine on (by rw [ext]) (by decide) (by decide) stored
    apply WordAt.memLoad_eq sel
    refine ⟨old.1,old.2.1,fun j small => ?_⟩
    rw [bytes _ ⟨(0x44e038,0x44e040), by simp [replyOffsetRow], by dsimp; omega,
        by change j < 8 at small; dsimp; omega⟩,old.2.2 j small]
  · cases empty

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkDeadline

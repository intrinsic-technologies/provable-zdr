import ProvableZdr.Gate.Proof.Sub.Kept.ConfigRows
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ForkSource
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssue
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdCalls
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Prov.WordMemory

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1Stack.ClaimsJCopy
open KfSigkill KfSigkill.SessionRbxParts

private theorem config_range : ConfigFd.Issue.InConfig engineRow.Q := by
  rintro a ⟨p,mem,lo,hi⟩
  obtain rfl : p = (0x44e018,0x44e020) := List.mem_singleton.mp mem
  change a < 0x44e020 at hi
  change 0x44e018 ≤ a at lo
  exact ⟨by omega,by omega⟩

private theorem transfers {h s w} (inv : Invariant installed h s w) (past : Past h) :
    PriorTransfers h := Sub.MTruncate.priorTransfers_of_machines inv (by
      intro e mem
      obtain ⟨pre,tail,cut⟩ := List.append_of_mem mem
      exact (past cut).machine)

private theorem issue : SavedCopies.IssueBounds engineRow.Q :=
  fun inv parts past on site step =>
    ConfigFd.Issue.cfgBounds_at_issue config_range inv ⟨parts,past,transfers inv past⟩ on site step

private def outputClear (pc : Nat) : Bool := Id.run do
  let some obj := outputObject pc | return false
  let some start := objStart obj | return false
  return decide (start + obj.capacity ≤ 0x44e018 ∨ 0x44e020 ≤ start)

private theorem outputs : ReleasePC.cryptoCalls.all (fun c => outputClear c.1) = true := by decide +kernel

private theorem crypto_clear {h w im e ret}
    (inv : Invariant installed h e.before w) (parts : Parts h e.before)
    (past : Past h) (call : CryptoCall im e ret) : ∀ a, engineRow.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  have place : OutputInObject h e.before e.after im := by
    by_cases scalar : e.before.RIP = 0x401547
    · obtain ⟨s,d,u,es⟩ := e
      obtain ⟨i,dec,_⟩ := call.run
      change d = .run i at dec
      subst d
      exact placement_401547 inv call scalar
    · exact placement_of_parts inv parts past (transfers inv past) call scalar
  have checked := List.all_eq_true.mp outputs _ call.call
  change outputClear e.before.RIP.toNat = true at checked
  cases objEq : outputObject e.before.RIP.toNat with
  | none => simp [outputClear,objEq] at checked
  | some obj =>
    cases startEq : objStart obj with
    | none => simp [outputClear,objEq,startEq] at checked
    | some start =>
      have apart : start + obj.capacity ≤ 0x44e018 ∨ 0x44e020 ≤ start := by
        simpa [outputClear,objEq,startEq] using checked
      obtain ⟨base,atBase,bounds⟩ := place obj objEq
      have eq := objStart_at startEq atBase
      rintro a ⟨b,mem,lo,hi⟩ inside
      obtain rfl : b = (0x44e018,0x44e020) := List.mem_singleton.mp mem
      obtain ⟨lb,ub⟩ := bounds _ inside
      change 0x44e018 ≤ a at lo
      change a < 0x44e020 at hi
      omega

private theorem calls (p : Span) : CallMissesP engineRow p where
  pending inv parts past call _ := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact (SavedCopies.qWrites issue inv parts past).pending _ _ found phase
  blocked inv parts past task entry wait found phase _ :=
    (parts.stop.pid1WaitArgs found phase).writeDisjoint
      ((SavedCopies.qWrites issue inv parts past).blocked task entry wait found phase)
  crypto inv parts past call _ := crypto_clear inv parts past call

/-- The forked child inherits the pathname pointer stored in CONFIG at boot. -/
theorem forkEngine : Sub.ChildExecPath.ForkWordSrc 0x44e018 Sub.ChildExecPath.pathAddress := by
  intro h s w inv src sel pc
  have site : ∃ p ∈ engineRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400200, 0x400216, []⟩, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,cut,prior,dec,on,anch,_,bytes,_⟩ :=
    Row.holds_srcP engineRow engineRow_closed (by simp [engineRow]) (fun p _ => calls p) (by simp [engineRow])
      inv src _ (here_capture sel) site
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,empty,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have anchor : e.before.RIP = 0x400ae9 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    obtain ⟨effect,ext⟩ := F400980P0.row400ae9.step prior.endpoint.refined.machine on anchor
      (anchor_step inv cut dec)
    have write : memLoad e.after.external 0x44e018 64 = 0x407105 := effect.writes
    have old : WordAt e.after 0x44e018 0x407105 := WordAt.of_bss_load (addr := 0x44e018) (val := 0x407105)
      prior.endpoint.refined.machine on (by rw [ext]) (by decide) (by decide) write
    refine ⟨old.1,old.2.1,fun j small => ?_⟩
    rw [bytes _ ⟨(0x44e018,0x44e020), by simp [engineRow], by dsimp; omega,
        by change j < 8 at small; dsimp; omega⟩,old.2.2 j small]
  · cases empty

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate

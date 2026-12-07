import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssue
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdCalls
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmConfig
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1Stack.ClaimsJCopy
open KfSigkill KfSigkill.SessionRbxParts

private def row : Row where
  anchors := [Span.at 0x400adb]
  live := ⟨0x400ae2,0x400b56,[]⟩ :: activeRow.live
  bytes := [(0x44e008,0x44e010)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closed : row.closed = true := by
  apply Row.closed_of_live
  · decide +kernel
  · decide +kernel
  · simp only [row,activeRow]
    kept_spans

private theorem config_range : ConfigFd.Issue.InConfig row.Q := by
  rintro a ⟨p,mem,lo,hi⟩
  obtain rfl : p = (0x44e008,0x44e010) := List.mem_singleton.mp mem
  change a < 0x44e010 at hi
  exact ⟨lo,by omega⟩

private theorem transfers {h s w} (inv : Invariant installed h s w) (past : Past h) :
    PriorTransfers h := Sub.MTruncate.priorTransfers_of_machines inv (by
      intro e mem
      obtain ⟨pre,tail,cut⟩ := List.append_of_mem mem
      exact (past cut).machine)

private theorem issue : SavedCopies.IssueBounds row.Q :=
  fun inv parts past on site step =>
    ConfigFd.Issue.cfgBounds_at_issue config_range inv ⟨parts,past,transfers inv past⟩ on site step

private def outputClear (pc : Nat) : Bool := Id.run do
  let some obj := outputObject pc | return false
  let some start := objStart obj | return false
  return decide (start + obj.capacity ≤ 0x44e008 ∨ 0x44e010 ≤ start)

private theorem outputs : ReleasePC.cryptoCalls.all (fun c => outputClear c.1) = true := by decide +kernel

private theorem crypto_clear {h w im e ret}
    (inv : Invariant installed h e.before w) (parts : Parts h e.before)
    (past : Past h) (call : CryptoCall im e ret) : ∀ a, row.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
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
      have apart : start + obj.capacity ≤ 0x44e008 ∨ 0x44e010 ≤ start := by
        simpa [outputClear,objEq,startEq] using checked
      obtain ⟨base,atBase,bounds⟩ := place obj objEq
      have eq := objStart_at startEq atBase
      rintro a ⟨b,mem,lo,hi⟩ inside
      obtain rfl : b = (0x44e008,0x44e010) := List.mem_singleton.mp mem
      obtain ⟨lb,ub⟩ := bounds _ inside
      change 0x44e008 ≤ a at lo
      change a < 0x44e010 at hi
      omega

private theorem calls (p : Span) : CallMissesP row p where
  pending inv parts past call _ := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact (SavedCopies.qWrites issue inv parts past).pending _ _ found phase
  blocked inv parts past task entry wait found phase _ :=
    (parts.stop.pid1WaitArgs found phase).writeDisjoint
      ((SavedCopies.qWrites issue inv parts past).blocked task entry wait found phase)
  crypto inv parts past call _ := crypto_clear inv parts past call

/-- The first CONFIG word at the ATTEST load comes from the measured boot store.
The value can be specialized using the descriptor returned by the NSM open. -/
theorem at_load {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4013fd) :
    ∃ pre e tail v i, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      SourceFacts pre e.before ∧ Control.selected e.before ∧ e.before.RIP = 0x400adb ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      memLoad s.external 0x44e008 64 = memLoad e.after.external 0x44e008 64 := by
  have site : ∃ p ∈ row.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x40133a,0x40443f,[]⟩, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,cut,prior,dec,on,anch,_,bytes,_⟩ :=
    Row.holds_of_partsP row closed (by simp [row]) (fun p _ => calls p) (by simp [row])
      inv (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (Pid1FdSources.src_at src sp))
      _ (here_capture sel) site
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,never,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x400adb := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have step := anchor_step inv cut dec
    have eff := (F400980P0.row400adb.step prior.endpoint.refined.machine on ip step).1
    have selected := Receive.selected_of_tables on (CryptoBridge.kernelTables_of_effect eff)
    obtain ⟨_,after⟩ := after_inv inv cut
    refine ⟨pre,e,tail,v,i,cut,prior,Pid1FdSources.src_at src cut,on,ip,step,?_⟩
    apply Receive.memLoad_of_gateByte_eq after.endpoint.refined.machine selected
      inv.endpoint.refined.machine sel (by decide) (by decide) (by decide)
    intro j hj
    exact bytes _ ⟨(0x44e008,0x44e010),by simp [row],by dsimp; omega,by change j < 8 at hj; dsimp; omega⟩
  · cases never

end ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmConfig

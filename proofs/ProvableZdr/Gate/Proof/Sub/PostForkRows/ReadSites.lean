import ProvableZdr.Gate.Proof.Sub.PostForkRows.DrainState
import ProvableZdr.Gate.Proof.Sub.PostForkRows.KillHistory
import ProvableZdr.Gate.Proof.Sub.PostForkRows.SampledSites
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineLaunchSource
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputWalk

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine
open CallSetup Census Kept Pid1OpenSites.Launch SealSite SealSite.Plain

private theorem outputCollection {h s w t en} (inv : Invariant installed h s w)
    (saved : SavedCall h s t en 0) (output : [0x403954] <+: callSites h ∨ [0x405781] <+: callSites h) :
    MarkedCollection (fun _ => True) h := by
  obtain ⟨here,ip⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkRows.Sites
    ProvableZdr.Gate.Proof.Sub.PostForkRows.savedReadPC) inv saved
  let ctx := Pid1Prov.savedIssueContext en
  have on : ∃ p ∈ OutputWalk.live, onSpan h ctx p := by
    rcases output with a | b
    · exact ⟨sys0 0x403954,by simp [OutputWalk],by change 0x4000c0 ≤ (Pid1Prov.savedIssueContext en).RIP.toNat; rw [ip]; decide,
        by change (Pid1Prov.savedIssueContext en).RIP.toNat ≤ 0x4000d0; rw [ip]; decide,a⟩
    · exact ⟨sys0 0x405781,by simp [OutputWalk],by change 0x4000c0 ≤ (Pid1Prov.savedIssueContext en).RIP.toNat; rw [ip]; decide,
        by change (Pid1Prov.savedIssueContext en).RIP.toNat ≤ 0x4000d0; rw [ip]; decide,b⟩
  have source : ReachedSource := fun prior => prior.sourceFacts
  have silent : PostForkSilent := fun prior site step call pid active => postForkSilent prior site step call pid active
  have pipe {marked : Bool} : ReadPipeAt marked := fun prior read _ _ => launchReadPipe prior read
  have holds : RowHolds OutputWalk := fun i => Row.holds_regs_src OutputWalk outputWalk_closed (by simp [OutputWalk])
    rfl (by simp [OutputWalk]) i (source i)
  have bx : RowHolds Bx := fun i => Row.holds_regs_src Bx Bx_closed (by simp [Bx]) rfl (by simp [Bx]) i (source i)
  have r15 : RowHolds R15 := fun i => Row.holds_regs_src R15 R15_closed (by simp [R15]) rfl (by simp [R15]) i (source i)
  apply markedCollection_at_pipeRead source callReturns_holds silent pipe holds rfl (by decide +kernel)
    (by decide +kernel) _ inv here on (BitVec.eq_of_toNat_eq ip)
  rintro pre old w i u es prior sel ⟨p,mem,lo,hi,_⟩ run
  cases (List.mem_singleton.mp mem : p = Span.at 0x403902)
  obtain ⟨st,bytes,mon,_⟩ := killW_at_of_readPipe source callReturns_holds killPhase_holds silent
    ChildAssembly.waitSite pipe bx r15 prior sel (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))
  obtain ⟨keys,j,r,t,q,coll,_,marked,_⟩ := mon
  exact ⟨keys,j,r,t,q,bytes,coll.peer (by simp [Edge.call]),marked,trivial⟩

/-- Before the marker has been recorded, the only saved launch read takes one byte
from the status pipe after the child has been collected. -/
theorem markerReadSite : MarkerReadSite := by
  intro h s w t en i q inv saved active unmarked
  obtain ⟨caller,mem,stack⟩ := launchReadCallers inv saved
  have pc : caller = 0x4038d7 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · rfl
    all_goals
      obtain ⟨_,_,_,_,_,_,coll,marked,_⟩ := outputCollection inv saved (by first | exact Or.inl stack | exact Or.inr stack)
      cases Option.some.inj (active.1.symm.trans coll.active.1)
      cases Option.some.inj (active.2.symm.trans coll.active.2)
      rw [unmarked] at marked
      contradiction
  subst caller
  obtain ⟨f,id,found,target,index⟩ := savedReadChannel inv saved active mem stack
  obtain ⟨status,waited⟩ := waitedAtSavedRead inv saved active
  exact ⟨f,id,status,found,target,index,waited,savedFixedReadCount true inv saved stack⟩

/-- At the saved status-pipe read the monitor is still waiting for the marker. -/
private theorem unmarkedAtStatus {h s w task en i q} (inv : Invariant installed h s w)
    (saved : SavedCall h s task en 0) (active : Active h i q)
    (top : [0x4038d7] <+: callSites h) : q.marker = none := by
  obtain ⟨here,ip⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkRows.Sites
    ProvableZdr.Gate.Proof.Sub.PostForkRows.savedReadPC) inv saved
  let ctx := Pid1Prov.savedIssueContext en
  have on : ∃ p ∈ KillW.live, onSpan h ctx p :=
    ⟨sys0 0x4038d7,by simp [KillW],by change 0x4000c0 ≤ (Pid1Prov.savedIssueContext en).RIP.toNat; rw [ip]; decide,
      by change (Pid1Prov.savedIssueContext en).RIP.toNat ≤ 0x4000d0; rw [ip]; decide,top⟩
  have src : ReachedSource := fun i => i.sourceFacts
  have silent : PostForkSilent := fun i site step call pid active => postForkSilent i site step call pid active
  have bx : RowHolds Bx := fun i => Row.holds_regs_src Bx Bx_closed (by simp [Bx]) rfl (by simp [Bx]) i (src i)
  have r15 : RowHolds R15 := fun i => Row.holds_regs_src R15 R15_closed (by simp [R15]) rfl (by simp [R15]) i (src i)
  obtain ⟨st,mb,j,stage,_,mon⟩ := killW_state_of_readPipe src callReturns_holds killPhase_holds silent
    ChildAssembly.waitSite (fun i read _ _ => launchReadPipe i read) bx r15 inv here on (by rw [ip]; decide +kernel)
  obtain ⟨rfl,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillCalls
    ProvableZdr.Gate.Proof.Sub.SealSite.Plain.atMarker) stage (BitVec.eq_of_toNat_eq ip)
  obtain ⟨_,_,_,_,_,coll,_,noMarker,_⟩ := mon
  cases Option.some.inj (active.1.symm.trans coll.active.1)
  cases Option.some.inj (active.2.symm.trans coll.active.2)
  exact noMarker

/-- A saved read of an already marked attempt uses its output pipe and requests a positive count. -/
theorem savedOutputChannel {h s w task en i q marker} (inv : Invariant installed h s w)
    (saved : SavedCall h s task en 0) (active : Active h i q) (marked : q.marker = some marker) :
    ∃ f id status, savedFile s task en = some f ∧ f.target = .pipe id ∧ q.pipes[1]? = some id ∧
      q.waited = some status ∧ (Engine.syscallArguments en.context).arg3 ≠ 0 := by
  obtain ⟨caller,mem,top⟩ := launchReadCallers inv saved
  have output : caller ≠ 0x4038d7 := by
    rintro rfl
    rw [unmarkedAtStatus inv saved active top] at marked
    contradiction
  obtain ⟨f,id,found,kind,slot⟩ := savedReadChannel inv saved active mem top
  obtain ⟨status,waited⟩ := waitedAtSavedRead inv saved active
  exact ⟨f,id,status,found,kind,by simpa only [ite_eq_right output] using slot,waited,savedLaunchReadNonzero inv saved⟩

/-- All saved output reads use the reaped child's undrained pipe after its deadline kill. -/
theorem outputReadSite : OutputReadSite := by
  intro h s w t en i q marker inv saved active marked
  obtain ⟨f,id,status,found,kind,slot,waited,count⟩ := savedOutputChannel inv saved active marked
  obtain ⟨k,killed,code⟩ := killAtSavedRead inv saved active
  obtain ⟨caller,mem,top⟩ := launchReadCallers inv saved
  have outputs : [0x403954] <+: callSites h ∨ [0x405781] <+: callSites h := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · rw [unmarkedAtStatus inv saved active top] at marked
      contradiction
    · exact .inl top
    · exact .inr top
  obtain ⟨_,_,_,_,row,_,coll,_,_⟩ := outputCollection inv saved outputs
  have undrained := DrainState.collecting (model := installed) (tr := history h) active.1 active.2 coll.phase
  exact ⟨f,id,status,k,found,kind,slot,waited,count,undrained,killed,code⟩

end ProvableZdr.Gate.Proof.Sub.PostForkRows

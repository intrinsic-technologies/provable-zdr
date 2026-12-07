import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadCallersBoot
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept
open Pid1OpenSites.Launch

private theorem wireReadInactive {h s w task en caller i} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase en)
    (active : (monAt installed h).active = some i) (atCall : Pid1Entries.Caller h caller)
    (wire : caller = 0x400b79 ∨ caller = 0x400ceb) : False := by
  have pending := (Pid1Entries.walkGoal Pid1Entries.idleFrame Pid1Entries.readEdge_holds).2.2 inv found carries
  have inactive {h0 s0 w0} {A : ByteArray} (trail : Pid1Entries.Trail h0 s0 w0 h s)
      (buffered : Pid1Entries.Buffered h0 h A) : False := by
    have receiving : Contracts.Wire.Receiving (monAt installed h).session.phase := by
      have stored := trail.since.record
      rw [buffered.1]
      generalize (monAt installed h0).session.phase = ph at stored
      cases ph <;> first | constructor | exact False.elim stored
    have off := ReadParts.active_none_of_receiving receiving
    rw [active] at off
    contradiction
  rcases wire with rfl | rfl
  · obtain ⟨_,_,_,trail,A,buffered,_⟩ := pending.1 atCall
    exact inactive trail buffered
  · obtain ⟨_,_,_,trail,t,n,bs,buffered,_⟩ := pending.2 atCall
    exact inactive trail buffered

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A saved read in an active forked attempt can only come from one of the
three ordinary marker or output call sites. -/
theorem forkedReadCaller {h s w i q tid task en} (inv : Invariant installed h s w)
    (active : Active h i q) (child : q.child = some tid)
    (found : s.external.task? pid1 = some task) (saved : Saved task.phase en)
    (num : (Engine.syscallNumber en.context).toNat = 0) :
    ∃ caller ∈ [0x4038d7,0x403954,0x405781], [caller] <+: callSites h := by
  have ip := issuePC_of_call inv found saved num (pc := 0x4000ce) (by decide +kernel)
  have src := inv.sourceFacts
  let ctx := Pid1Prov.savedIssueContext en
  have here : Here s ctx := .inr ⟨task,en,found,saved.imp_right Or.inl,rfl⟩
  have pc : ctx.RIP.toNat = 0x4000ce := ip
  have reached : ReleasePC.reached ctx.RIP.toNat = true := by rw [pc]; decide +kernel
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before :=
    fun cut => parts_of_src (Pid1FdSources.src_at src cut)
  cases stack : callStack h with
  | nil =>
    have top := (fnTop_of_parts inv (parts_of_src src) past).top _ here reached
    rw [stack,pc] at top
    exact (by decide +kernel : fnOf 0x4000ce ∉ rootFns) top |>.elim
  | cons f rest =>
    have flow := top_frame_flow inv (parts_of_src src) past here reached stack
    rw [pc] at flow
    have callers : ∀ a ∈ successors,
        (match a.2 with | .call dst _ => dst == fnOf 0x4000ce | _ => false) = true →
        a.1 ∈ [0x4005ab,0x4009e9,0x400a4b] ∨ (a.1 = 0x400b79 ∨ a.1 = 0x400ceb) ∨
          a.1 ∈ [0x4038d7,0x403954,0x405781] := by decide +kernel
    have chain : [Pid1Stack.callPC f] <+: callSites h := by unfold callSites; rw [stack]; exact ⟨_,rfl⟩
    rcases callers _ flow (by simp) with boot | wire | output
    · exact (noBootRead inv (activatedAfterFork inv active child) here pc chain boot).elim
    · exact (wireReadInactive inv found (saved.imp_right Or.inl) active.1
        ⟨f,by rw [stack]; rfl,rfl⟩ wire).elim
    · exact ⟨_,output,chain⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts

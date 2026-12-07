import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Contracts.Reply.ForkEvents
import ProvableZdr.Gate.Contracts.Launch.ForkReply

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

private theorem recordFork {a : Monitor} {i : Nat} {q : Spec.Gate.Attempt} {keys j k r}
    (active : a.active = some i) (record : a.attempts[i]? = some q)
    (phase : a.session.phase = .forking keys j k r) (clock : q.t.isSome = true)
    (free : q.child = none) (e : Edge) (args : Syscalls.RawArguments) {tid : Tid} (positive : 0 < tid.val) :
    let b := RequestStep a q e ⟨pid1,57,args,some (Int.ofNat tid.val)⟩ (Int.ofNat tid.val)
    b.active = some i ∧ b.attempts[i]? = some {q with child := some tid,parentFailed := false} := by
  have notEarly : q.t.isNone = false := by cases h : q.t <;> simp_all
  have next : (step a.session (.forkResult true)).phase = .waitingToKill keys j k r := by
    rw [step_eq_advance] <;> rw [advance_def] <;> simp [phase] <;> rfl
  dsimp only
  rw [requestStep_def]
  simp [Id.run,pure,phase,free,notEarly,positive,Nat.ne_of_gt positive,
    feed_def,modifyAttempt_session,modifyAttempt_active,modifyAttempt_get,active,record,next]

/-- A positive fork copies the source attempt's pipe list into the same
record and fills its child slot. NSM request validation only affects validity. -/
private theorem recordObservedFork {a : Monitor} {i : Nat} {q : Spec.Gate.Attempt} {keys j k r}
    (active : a.active = some i) (record : a.attempts[i]? = some q)
    (phase : a.session.phase = .forking keys j k r) (clock : q.t.isSome = true)
    (free : q.child = none) {e : Edge} {args : Syscalls.RawArguments} {tid : Tid} (positive : 0 < tid.val)
    (seen : e.call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩) (silent : e.events = [])
    (noNsm : installed.nsm.observe e = ([],[])) :
    (observe installed a e).active = some i ∧
      (observe installed a e).attempts[i]? = some {q with child := some tid,parentFailed := false} := by
  let c : Call := ⟨pid1,57,args,some (Int.ofNat tid.val)⟩
  have actual : observe installed a e = RequestStep a q e c (Int.ofNat tid.val) := by
    unfold observe
    rw [seen,silent,noNsm]
    by_cases peer : ((e.callFile c).bind (installed.vsock.peer e.before) == some (3,5000)) = true <;>
      simp [c] at peer <;>
      simp [Id.run,pure,bind,active,record,phase,c,peer]
  rw [actual]
  exact recordFork active record phase clock free e args positive

theorem at_fork {h s w u es answers} {p : AttemptChannels} {q : Spec.Gate.Attempt} {keys j k r}
    (inv : Invariant installed h s w) (mi : MachineInv s) {call : KernelData.PendingSyscall s.external pid1}
    (ref : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    (accepted : Engine.step P s (.reply answers) = .next u es)
    (active : (monAt installed h).active = some p.attempt) (record : (monAt installed h).attempts[p.attempt]? = some q)
    (phase : (monAt installed h).session.phase = .forking keys j k r) (clock : q.t.isSome = true)
    (free : q.child = none) (input : q.pipes[0]? = some p.input) (output : q.pipes[1]? = some p.output)
    (status : q.pipes[2]? = some p.status) {tid : Tid} (pos : 0 < tid.val) {args}
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩) :
    let a := monAt installed (h ++ [⟨s,.reply answers,u,es⟩])
    ∃ row, a.active = some p.attempt ∧ a.attempts[p.attempt]? = some row ∧ row.child = some tid ∧
      row.pipes[0]? = some p.input ∧ row.pipes[1]? = some p.output ∧ row.pipes[2]? = some p.status := by
  obtain ⟨_,_,dispatch,_,_,done⟩ := fork_reply_dispatch inv ref nr accepted
  have silent := Contracts.Reply.fork_reply_events inv call.selected dispatch done
  have copy := forkCopies_of_reply inv mi ref nr accepted seen
  have noNsm : installed.nsm.observe (Edge.mk s (.reply answers) u es) = ([],[]) := by
    simp [installed,nsmAPI,copy.nsmRequests,guard,bind,Option.bind,failure,Alternative.failure]
  obtain ⟨act,hit⟩ := recordObservedFork active record phase clock free pos seen silent noNsm
  exact ⟨{q with child := some tid,parentFailed := false},by simpa [monAt,monitor,history] using act,by simpa [monAt,monitor,history] using hit,
    rfl,input,output,status⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack

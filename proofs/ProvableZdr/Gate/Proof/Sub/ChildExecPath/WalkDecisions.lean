import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentResume
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkNetwork
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkArm
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.LimitReturn
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerLifetime

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame

/-- The actual handler and completion of a reply to the tracked child's execve. -/
def ChildExecReply (s u : KernelState) (tid : Tid) (d : Decision) (es : List Event) : Prop :=
  ∃ answers, d = .reply answers ∧ ∃ (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    s.external.pendingSyscall? tid = some call ∧ Engine.syscallNumber call.entry.context = 59 ∧
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
    Engine.completeSyscall P s tid r = .next u es

/-- At every decision while the gate child is live, either its pathname state
survives or this decision is the reply to its own pending execve. -/
theorem PathState.step_or_execve {h s w u d es v tid p j} (old : PathState s tid)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after_ : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (other : tid ≠ pid1)
    (live : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (held : Holds rules tid p (.setup j) s) (step : Engine.step P s d = .next u es) :
    PathState u tid ∨ ChildExecReply s u tid d es := by
  have gate : childExecutable s tid ≠ some 4 := fun engine => inside (fun _ _ => .inl engine)
  have actor {id task} (found : s.external.task? id = some task) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some found))
    simpa only [live,Option.some.injEq] using who
  cases d with
  | run i =>
    cases current : s.external.current with
    | none => simp [Engine.step,current] at step
    | some id =>
      cases user : s.external.userExecution? id with
      | none => simp [Engine.step,current,user] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with parent | child
        · subst id
          exact .inl (old.parent_run inv src.machine after_ other held (run_selected current step) step)
        · subst id
          exact .inl (old.child_run src.machine held ref step)
  | schedule picked => exact .inl (old.schedule src.machine other held step)
  | network id event => exact .inl (old.network src.machine other step)
  | resume id answers =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor found with rfl | rfl
    · exact .inl (old.parent_resume src other held step)
    · exact (setup_no_resume src.machine held gate step).elim
  | reply answers =>
    cases KernelFrame.reply src.machine step with
    | @syscall id call r pending ran done_ =>
      rcases actor (TaskAt.lookup call.toTaskAt) with parent | child
      · subst id; exact .inl (old.parent_reply inv src other live held call.selected step)
      · subst id
        have choices := setup_call_numbers src.machine other held gate call
        rcases (by decide : ∀ n ∈ ([33,117,119,302,59] : List Nat),
          n ∈ ([33,117,119] : List Nat) ∨ n = 302 ∨ n = 59) _ choices with admin | limit | exec
        · exact .inl (old.child_admin src.machine other held call pending admin ran done_)
        · exact .inl (old.child_limit src.machine other held call pending (BitVec.eq_of_toNat_eq limit) ran done_)
        · exact .inr ⟨answers,rfl,call,r,pending,BitVec.eq_of_toNat_eq exec,ran,done_⟩
    | @exit id task work r current found phase =>
      rcases actor found with rfl | rfl
      · exact .inl (old.parent_reply inv src other live held current step)
      · apply False.elim (inside ?_)
        intro t hit
        cases Option.some.inj (found.symm.trans hit)
        exact .inr ⟨work,phase⟩
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

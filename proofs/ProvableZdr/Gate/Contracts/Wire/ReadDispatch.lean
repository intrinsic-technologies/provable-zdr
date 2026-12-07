import ProvableZdr.Gate.Contracts.Wire.ScalarRead
import ProvableZdr.Gate.Contracts.Wire.Memory
import ProvableZdr.Gate.Contracts.Wire.ClassifiedDecision
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Proof.Files.Reply

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls

private theorem grown_connected {k fd} (before : ConnectedReadFd k fd) (id start count permissions kind) :
    ConnectedReadFd (StackGrowth.grow k id start count permissions kind) fd := by
  unfold StackGrowth.grow
  split <;> exact before

private theorem ScalarReadback.of_source {args k mid last out}
    (back : ScalarReadback args mid last out) (before : Attempt.SameTables k mid) :
    ScalarReadback args k last out := by
  intro v returned positive
  obtain ⟨tables,range,pages⟩ := back v returned positive
  refine ⟨before.trans tables,range,?_⟩
  intro task found
  apply pages task
  unfold KernelData.currentTask? KernelData.task? at *
  rwa [before.current,before.tasks]

private theorem growing_read_result {ctx last : Context} {args : Syscalls.Files.Read.Arguments} {out}
    (before : ConnectedReadFd ctx.kernel args.descriptor.toNat)
    (run : (growingStacks (Syscalls.Files.Read.execute args)).run ctx = .ok (out,last)) :
    last.events = ctx.events ∧ (out = .blocked ∨ ∃ v, out = .returns v ∧ v.toInt.toNat ≤ args.count.toNat) ∧
      ReadTaskEffect (CheckedReadWait args) ctx.kernel last.kernel out ∧ ScalarReadback args ctx.kernel last.kernel out := by
  unfold growingStacks at run
  dsimp only [StateT.run] at run
  generalize fuelEq : ctx.answers.length + 1 = fuel at run
  generalize kernelEq : ctx.kernel = k at run before ⊢
  generalize answersEq : ctx.answers = answers at run
  clear fuelEq kernelEq answersEq
  induction fuel generalizing k answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at run => lhs; whnf
    split at run
    · dsimp only at run
      split at run <;> try contradiction
      obtain ⟨events,bound,effect,back⟩ := ih _ (grown_connected before ..) _ run
      exact ⟨events,bound,effect.transport (Attempt.sameTables_grow ..) rfl (fun _ h => h),
        back.of_source (Attempt.sameTables_grow ..)⟩
    · rename_i out' mid body
      cases run
      exact scalar_read_checked (last := mid) (ctx := {ctx with kernel := k, answers := answers, failedGrowths := some []}) before body
    · contradiction

/-- The actual SYS_read catalog entry, including every stack-growth retry and the
driver sweep on return, reports no events and respects the caller's byte count. -/
theorem read_dispatch_checked {k raw answers cpu r}
    (fd : ConnectedReadFd k (raw.arg1.setWidth 32).toNat)
    (run : Syscalls.execute k 0 raw answers cpu = .ok r) :
    r.events = [] ∧ (r.outcome = .blocked ∨ ∃ v, r.outcome = .returns v ∧ v.toInt.toNat ≤ raw.arg3.toNat) ∧
      ReadTaskEffect (CheckedReadWait (Syscalls.Files.Read.Arguments.decode raw)) k r.kernel r.outcome ∧
       (LinuxUserProofs.VM.NoKvm k → ScalarReadback (Syscalls.Files.Read.Arguments.decode raw) k r.kernel r.outcome) := by
  have route : catalog.lookup 0 = some (fun a => growingStacks (Syscalls.Files.Read.execute
    (Syscalls.Files.Read.Arguments.decode a))) := rfl
  obtain ⟨last,body,events,tasks,driver⟩ := Cleanup.OpenEvents.dispatch_outcome_release route run
  obtain ⟨silent,bound,effect,back⟩ := growing_read_result fd body
  refine ⟨events.trans silent,bound,effect.transport (.refl _) tasks (fun _ h => h),?_⟩
  intro noKvm v result pos
  obtain ⟨same,range,pages⟩ := back v result pos
  rw [driver (Attempt.noKvm_of_tables noKvm same.openFiles same.kvm)]
  exact ⟨same,range,pages⟩

/-- At the read site the archived descriptor identifies the connected stream of the
observed PID-1 reply. The syscall completion consumes this silent, bounded result. -/
theorem read_site_dispatch_checked {h s w answers u es c} (inv : Invariant installed h s w)
    (site : siteAt h s = .readFrame) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ∃ r, Syscalls.execute s.external 0 c.args answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s pid1 r = .next u es ∧ r.events = [] ∧
      (r.outcome = .blocked ∨ ∃ v, r.outcome = .returns v ∧ v.toInt.toNat ≤ c.args.arg3.toNat) ∧
      ReadTaskEffect (CheckedReadWait (Syscalls.Files.Read.Arguments.decode c.args)) s.external r.kernel r.outcome ∧
      ScalarReadback (Syscalls.Files.Read.Arguments.decode c.args) s.external r.kernel r.outcome := by
  have hist := nonempty_at_wire_site inv (by rw [site]; decide)
  obtain ⟨_,_,_,_,_,_,_,_,_,fd,_⟩ := (inv.endpoint.refined.wire hist).reading _ _ _ c site call pid nr
  have current : s.external.current = some pid1 := (Proof.Files.actor_of_call call).trans (congrArg some pid)
  obtain ⟨table,desc,opened,sock,peer,q,tableAt,descAt,_,fileAt,_,target,found,connected,_⟩ :=
    initial_session_socket fd pid current
  obtain ⟨r,dispatch,finish⟩ := Proof.Files.pid1_dispatch inv.endpoint.pid1Process step call pid
  rw [nr] at dispatch
  obtain ⟨events,bound,effect,back⟩ := read_dispatch_checked ⟨table,desc,opened,_,sock,peer,q,tableAt,
    descAt,fileAt,target,found,connected⟩ dispatch
  exact ⟨r,dispatch,finish,events,bound,effect,back inv.endpoint.noKvm⟩

end ProvableZdr.Gate.Contracts.Wire

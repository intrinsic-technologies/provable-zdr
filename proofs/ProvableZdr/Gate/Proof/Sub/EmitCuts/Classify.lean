import ProvableZdr.Gate.Proof.CleanupSite
import ProvableZdr.Gate.Proof.Sub.EmitCuts.InputClose
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Wire.SiteCallOrigin
import ProvableZdr.Gate.Proof.Invariant.TimerWaitSource

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls.Files

/-- The source-history call witness used by cleanup classification. -/
structure IssuedCall (h : List Edge) (e : Edge) (c : Call) : Prop where
  observed : e.call = some c
  parent : c.tid = pid1
  packet :
    (∃ answers, e.decision = .reply answers ∧ e.before.external.current = some pid1 ∧ c.nr ≠ 34) ∨
    (∃ answers task entry wait, e.decision = .resume pid1 answers ∧
      e.before.external.task? pid1 = some task ∧ task.phase = .blocked entry wait ∧
      e.before.external.current ≠ some pid1 ∧ GateWait wait ∧ wait ≠ .pause ∧
      c.nr = (Engine.syscallNumber entry.context).toNat ∧ c.args = Engine.syscallArguments entry.context)
  issue : ∃ pre first delay prior pc, h = pre ++ first :: delay ∧
    Invariant installed pre first.before prior ∧ siteAt pre first.before = .cleanup ∧
    CallSetup.parentInstruction first = some pc ∧ Control.selected first.before ∧
    first.before.RIP = pc ∧ Coverage.Pid1CallRegisters pc c.nr c.args

/-- Every emitting non-release cleanup turn observes a measured PID-1 call.

The caller supplies the earlier-state machine facts because this module is intentionally below
`Machine.Invariant` in the import graph. -/
theorem issuedCall_of_machine {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (past : ∀ e ∈ h, MachineInv e.before)
    (net : NetworkDecision d = false) (site : gateSite h s d = .cleanup)
    (cut : ¬ ReleaseTurn s d) (step : Engine.step P s d = .next u es) (emit : Emitting h s d) :
    ∃ c, IssuedCall h ⟨s,d,u,es⟩ c := by
  have owner := gateSite_parent_of_ne_launch site (by decide)
  have origin {c : Call} (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) :=
    Contracts.Wire.site_call_origin inv mi seen pid (fun {entry pre issue delay} span => by
      obtain ⟨cursor,arch⟩ := inv.prefix pre.length issue (by simp [span.split])
      exact span.issuedSaved (by simpa [span.split] using arch) (past issue (by simp [span.split])))
  simp only [owner] at origin
  rcases Launch.parent_emitting_reply_or_resume (by decide) inv mi net site step emit with
    ⟨answers,rfl,current,⟨c,seen,pid⟩ | ⟨pending,_⟩⟩ | ⟨answers,c,rfl,seen,pid⟩
  · refine ⟨c,seen,pid,.inl ⟨answers,rfl,current,?_⟩,origin seen pid⟩
    intro pause
    have info := Contracts.Attempt.call_reply (e := ⟨s,.reply answers,u,es⟩) rfl seen
    rw [pid] at info
    obtain ⟨ref,pending,number,_,_⟩ := info
    exact cut (.terminal (.reply answers ref pending (BitVec.eq_of_toNat_eq (number.symm.trans pause))))
  · rw [reply_rejected_of_settled current mi.pid1.settled pending] at step
    contradiction
  · obtain ⟨_,task,entry,wait,found,blocked,number,args,_⟩ := Contracts.Attempt.call_resume rfl seen
    have off := Timerfd.resume_not_current step
    obtain ⟨_,procs⟩ := mi.procs
    have nonpause : wait ≠ .pause := fun pause =>
      cut (.terminal (.resume answers task entry found (pause ▸ blocked) off))
    exact ⟨c,seen,pid,.inr ⟨answers,task,entry,wait,rfl,found,blocked,off,
      procs.waits pid1 task entry wait found blocked,nonpause,number,args⟩,origin seen pid⟩

/-- The source-history call witness in a form suitable for replay and the leaf wrapper. -/
theorem issuedCall_of_emitting {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (past : ∀ e ∈ h, MachineInv e.before)
    (net : NetworkDecision d = false) (site : gateSite h s d = .cleanup)
    (cut : ¬ ReleaseTurn s d) (step : Engine.step P s d = .next u es) (emit : Emitting h s d) :
    ∃ c, IssuedCall h ⟨s,d,u,es⟩ c :=
  issuedCall_of_machine inv mi past net site cut step emit


/-- Program-counter and effect evidence for cleanup classification.
The constructors deliberately expose every field consumed by `EmissionCut`. -/
inductive ClassifyCase (h : List Edge) (e : Edge) (c : Call) : Prop where
  | child (returned : ChildReturn h e) : ClassifyCase h e c
  | openModel {s answers u es}
      (edge : e = ⟨s, .reply answers, u, es⟩)
      (nr : c.nr = 2) (ptr : c.args.arg1 = 0x4070ef) (flags : c.args.arg2 = 0x80201)
      (mode : (Open.Arguments.decode c.args).toRequest.mode = 0)
      (retry : (monAt installed h).session.phase ≠ .retryTruncate)
      (paused : (monAt installed h).session.phase ≠ .paused)
      (pipes : OverflowSeen h → NoGatePipes s ∧ NoGatePipes u) : ClassifyCase h e c
  | retry {s answers u es}
      (edge : e = ⟨s, .resume pid1 answers, u, es⟩)
      (packet : RetryExpiry e)
      (phase : (monAt installed h).session.phase = .retryTruncate)
      (remaining : (monAt installed h).retryRemaining = 1000000000)
      (pipes : OverflowSeen h → NoGatePipes u) : ClassifyCase h e c

/-- The handler facts classify an issued cleanup call into an emission cut. -/
theorem classify_of_case {h s d u es c}
    (issued : IssuedCall h ⟨s,d,u,es⟩ c)
    (facts : ClassifyCase h ⟨s,d,u,es⟩ c) :
    EmissionCut h ⟨s,d,u,es⟩ := by
  cases facts with
  | child returned => exact .child returned
  | openModel edge nr ptr flags mode retry paused pipes =>
    rw [edge] at issued ⊢
    exact .openModel issued.observed issued.parent nr ptr flags mode retry paused pipes
  | retry edge packet phase remaining pipes =>
    cases edge
    exact .retry packet phase remaining pipes

namespace C1

/-- PID-1 provenance and kernel frame facts determine the cleanup handler case. -/
def C1Classify : Prop := ∀ {h s w d u es c}
    (inv : Invariant installed h s w) (source : MachineInv s) (target : MachineInv u)
    (net : NetworkDecision d = false) (engine : engineTurn s d = false)
    (site : gateSite h s d = .cleanup)
    (step : Engine.step P s d = .next u es) (emit : Emitting h s d)
    (covered : ¬ GateCase.Covered h s d)
    (issued : IssuedCall h ⟨s,d,u,es⟩ c)
    (closed : ¬ InputClose h ⟨s,d,u,es⟩),
    ClassifyCase h ⟨s,d,u,es⟩ c

/-- The source PC of an issued cleanup call is in the measured
cleanup syscall table. -/
def CleanupIssuedPc : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    NetworkDecision d = false → engineTurn s d = false →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → ¬ GateCase.Covered h s d → IssuedCall h ⟨s,d,u,es⟩ c →
    ∃ pre first delay prior pc, h = pre ++ first :: delay ∧
      Invariant installed pre first.before prior ∧ siteAt pre first.before = .cleanup ∧
      CallSetup.parentInstruction first = some pc ∧ first.before.RIP = pc ∧
      pc.toNat ∈ [0x4000ae, 0x400232, 0x400270, 0x400295, 0x400349, 0x4003e6] ∧
      Coverage.Pid1CallRegisters pc c.nr c.args

/-- An emitting model open is outside retryTruncate and
paused. -/
def OpenPhase : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 2 →
    (monAt installed h).session.phase ≠ .retryTruncate ∧
    (monAt installed h).session.phase ≠ .paused

/-- The open handler leaves both states pipe-free after
an earlier overflow. -/
def OpenNoGatePipes : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 2 →
    OverflowSeen h → NoGatePipes s ∧ NoGatePipes u

/-- An emitting retry wake is in retryTruncate. -/
def RetryPhase : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup →
    Engine.step P s d = .next u es → Emitting h s d →
    IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 230 →
    RetryExpiry ⟨s, d, u, es⟩ →
    (monAt installed h).session.phase = .retryTruncate

/-- A retry wake starts with the frozen one-second
deadline. -/
def RetryRemaining : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 230 →
    RetryExpiry ⟨s, d, u, es⟩ →
    (monAt installed h).retryRemaining = 1000000000

/-- An emitting retry wake remains pipe-free after an
earlier overflow. -/
def RetryNoGatePipes : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 230 →
    RetryExpiry ⟨s, d, u, es⟩ → OverflowSeen h → NoGatePipes u

/-- An emitting cleanup open carries the measured model
path, flags, and mode. -/
def OpenCallArgs : Prop := ∀ {h s w answers u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s (.reply answers) = .cleanup →
    Engine.step P s (.reply answers) = .next u es →
    Emitting h s (.reply answers) →
    IssuedCall h ⟨s, .reply answers, u, es⟩ c → c.nr = 2 →
    c.args.arg1 = 0x4070ef ∧ c.args.arg2 = 0x80201 ∧
      (Open.Arguments.decode c.args).toRequest.mode = 0

/-- An emitting cleanup retry edge is a RetryExpiry
resume from PID 1. -/
def RetryWake : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 230 →
    ∃ answers, d = .resume pid1 answers ∧ Nonempty (RetryExpiry ⟨s, d, u, es⟩)

/-- An emitting cleanup wait4 has the complete child-return
case, including the successful status copy. -/
def WaitChildReturn : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 61 →
    ChildReturn h ⟨s,d,u,es⟩

/-- Emitting cleanup child replies carry no socket output
and no NSM requests. -/
def ChildReturnSilence : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c →
    c.nr ∈ [61, 62] →
    es.filterMap installed.vsock.output = [] ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests

/-- An emitting cleanup kill has a completed return word. -/
def KillResult : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 62 →
    ∃ n, c.result = some n

/-- Assemble the openModel constructor once its routed handler facts are supplied. -/
theorem open_case_of_facts {h s w answers u es c}
    (inv : Invariant installed h s w) (source : MachineInv s) (target : MachineInv u)
    (site : gateSite h s (.reply answers) = .cleanup)
    (step : Engine.step P s (.reply answers) = .next u es)
    (emit : Emitting h s (.reply answers))
    (issued : IssuedCall h ⟨s,.reply answers,u,es⟩ c) (nr : c.nr = 2)
    (args : OpenCallArgs) (phase : OpenPhase) (pipes : OpenNoGatePipes) :
    ClassifyCase h ⟨s,.reply answers,u,es⟩ c := by
  obtain ⟨ptr,flags,mode⟩ := args inv source target site step emit issued nr
  exact .openModel rfl nr ptr flags mode
    (phase inv source target site step emit issued nr).1
    (phase inv source target site step emit issued nr).2
    (pipes inv source target site step emit issued nr)

/-- Assemble the retry constructor once its routed handler facts are supplied. -/
theorem retry_case_of_facts {h s w d u es c}
    (inv : Invariant installed h s w) (source : MachineInv s) (target : MachineInv u)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 230)
    (wake : RetryWake) (phase : RetryPhase) (remaining : RetryRemaining)
    (pipes : RetryNoGatePipes) : ClassifyCase h ⟨s,d,u,es⟩ c := by
  obtain ⟨answers,edge,⟨packet⟩⟩ := wake inv source target site step emit issued nr
  subst d
  exact .retry rfl packet
    (phase inv source target site step emit issued nr packet)
    (remaining inv source target site step emit issued nr packet)
    (pipes inv source target site step emit issued nr packet)

/-- Assemble the child constructor once the routed wait4 result facts are supplied. -/
theorem wait_case_of_facts {h s w d u es c}
    (inv : Invariant installed h s w) (source : MachineInv s) (target : MachineInv u)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 61)
    (wait : WaitChildReturn) : ClassifyCase h ⟨s,d,u,es⟩ c :=
  .child (wait inv source target site step emit issued nr)

/-- Turn an observed result-bearing PID-1 kill into the child-return case. -/
theorem child_kill_of_result {h e c}
    (seen : e.call = some c) (parent : c.tid = pid1) (nr : c.nr = 62)
    (returned : ∃ n, c.result = some n)
    (stream : e.events.filterMap installed.vsock.output = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    ChildReturn h e := by
  obtain ⟨n, result⟩ := returned
  cases c with
  | mk tid number args ret =>
    simp only [Call.tid, Call.nr, Call.args, Call.result] at parent nr result seen
    subst tid
    subst number
    subst ret
    exact .kill seen stream log

/-- Assemble the kill constructor once the routed return, stream, and frame-log
facts are supplied. -/
theorem kill_case_of_facts {h s w d u es c}
    (inv : Invariant installed h s w) (source : MachineInv s) (target : MachineInv u)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 62)
    (result : KillResult) (silence : ChildReturnSilence) :
    ClassifyCase h ⟨s,d,u,es⟩ c := by
  obtain ⟨n,result⟩ := result inv source target site step emit issued nr
  obtain ⟨stream,log⟩ := silence inv source target site step emit issued (by simp [nr])
  exact .child (child_kill_of_result issued.observed issued.parent nr
    ⟨n, result⟩ stream log)

end C1

end ProvableZdr.Gate.Proof.Cleanup

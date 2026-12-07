import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackRetired
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls CallSetup

/-- An accepted exiting completion allows its caller to be absent or to have
exit work. The engine checks this condition before publishing the new kernel. -/
theorem exiting_target {s u : KernelState} {tid r es} (out : r.outcome = .exits)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    u.external.task? tid = none ∨ ∃ t work, u.external.task? tid = some t ∧ t.phase = .exiting work := by
  have same := (completeSyscall_exits out done_).1
  rw [same]
  cases found : r.kernel.task? tid with
  | none => exact .inl rfl
  | some t =>
    right
    cases phase : t.phase <;> first
      | exact ⟨t,_,rfl,phase⟩
      | (simp [Engine.completeSyscall,Rseq.guardTransition,out,found,Task.exitWork,phase] at done_;
         split at done_ <;> contradiction)

/-- The group-exit handler preserves the original task domain. An accepted
reply places its caller in exit work or removes it on synchronous completion. -/
theorem exitGroup_target {s u : KernelState} {es tid answers} (mi : MachineInv s) (other : tid ≠ pid1)
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 231) (step : Engine.step P s (.reply answers) = .next u es) :
    ProcessDomain u.external (some tid) ∧
      (u.external.task? tid = none ∨ ∃ t work, u.external.task? tid = some t ∧ t.phase = .exiting work) := by
  obtain ⟨child,facts⟩ := mi.procs
  have atCall := Option.get_mem call.present
  have id := (facts.domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some atCall))).resolve_left other
  have allow : Engine.seccompVerdict s.external call = .allow := by
    simp [Engine.seccompVerdict,mi.seccomp tid call.task atCall]
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,allow] at step
  cases raw : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [raw] at step; cases err <;> contradiction
  | ok r =>
    rw [raw] at step
    have outcome := (Procs.ExitGroupCall.dispatchResult mi facts call nr raw).1
    exact ⟨id ▸ (Procs.ExitGroupCall.completed mi facts call nr raw step).domain,exiting_target outcome step⟩

theorem childSetup_of_exit {u : KernelState} {tid : Tid} (domain : ProcessDomain u.external (some tid))
    (endState : u.external.task? tid = none ∨ ∃ t work, u.external.task? tid = some t ∧ t.phase = .exiting work) :
    ChildSetup u := by
  intro t r nonInit _ saved
  obtain ⟨task,found⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
    ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) saved
  have id := (domain.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left nonInit
  cases Option.some.inj id
  rcases endState with absent | ⟨row,work,present,phase⟩
  · cases absent.symm.trans found
  · simp [taskResume?,present,phase] at saved

/-- No resumable pre-exec row remains after the sole child begins or completes
group exit, regardless of whether the child ran the gate or the engine. -/
theorem childSetup_exit_group {s u : KernelState} {es tid answers} (mi : MachineInv s) (other : tid ≠ pid1)
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 231) (step : Engine.step P s (.reply answers) = .next u es) :
    ChildSetup u := by
  obtain ⟨domain,endState⟩ := exitGroup_target mi other pending nr step
  exact childSetup_of_exit domain endState

/-- A witness of the existing child track with its phase fixed. -/
def RecordedPhase (h : List Edge) (s : KernelState) (t : Tid) (ph : Phase) : Prop :=
  ∃ pre f tail p, h = pre ++ f :: tail ∧ Birth pre f t p ∧
    (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some t) ∧
    Walk rules t p f.after tail ph s

theorem RecordedPhase.index {h s tid ph} (record : RecordedPhase h s tid ph) : outstandingChild h = some tid := by
  obtain ⟨pre,f,tail,p,rfl,_,live,_⟩ := record
  simpa only [List.take_length,List.singleton_append,List.append_assoc] using live _ (Nat.le_refl _)

theorem RecordedPhase.childTrack {h s tid ph} (record : RecordedPhase h s tid ph) (header : HeaderNoChild h s) :
    ChildTrack rules h s := by
  refine ⟨header,?_⟩
  intro t tracked
  cases Option.some.inj (record.index.symm.trans tracked)
  obtain ⟨pre,f,tail,p,cut,birth,live,walk⟩ := record
  exact ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩

/-- Append the observed edge to the same fork incarnation at this cut. -/
theorem RecordedPhase.advance {h e tid a b} (record : RecordedPhase h e.before tid a)
    (target : outstandingChild (h ++ [e]) = some tid)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (change : Changes tid a e b)
    (row : ∀ p, Holds rules tid p a e.before → Holds rules tid p b e.after) :
    RecordedPhase (h ++ [e]) e.after tid b := by
  obtain ⟨pre,f,tail,p,cut,birth,live,walk⟩ := record
  refine ⟨pre,f,tail ++ [e],p,by simp [cut],birth,?_,walk.step step change (row p walk.last)⟩
  intro j bound
  by_cases early : j ≤ tail.length
  · simpa only [List.take_append_of_le_length early] using live j early
  · have full : j = (tail ++ [e]).length := by simp at bound ⊢; omega
    rw [full,List.take_length]
    simpa [cut] using target

/-- Advance a chosen walk on the selected child's reply and retain its
precise resulting phase for the next edge. -/
theorem RecordedPhase.reply {h s tid a b u es answers} (record : RecordedPhase h s tid a)
    (other : tid ≠ pid1) (current : s.external.current = some tid)
    (step : Engine.step P s (.reply answers) = .next u es) (change : Changes tid a ⟨s,.reply answers,u,es⟩ b)
    (row : ∀ p, Holds rules tid p a s → Holds rules tid p b u) :
    RecordedPhase (h ++ [⟨s,.reply answers,u,es⟩]) u tid b := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  have target : outstandingChild (h ++ [e]) = some tid := by
    rw [outstandingChild_snoc]
    cases obs : e.call with
    | none => simpa only [childAfter,obs] using record.index
    | some c =>
      obtain ⟨call,_,_,_,_⟩ := Contracts.Attempt.call_reply (e := e) rfl obs
      have owner : c.tid = tid := Option.some.inj (call.selected.symm.trans current)
      simpa [childAfter,obs,owner,other] using record.index
  exact record.advance (e := e) target step change row

/-- The four causes recorded when the kernel begins exit. -/
def ExitPhase : Phase → Prop
  | .engineExit | .loaderDeath | .killed | .reporterExit => True
  | _ => False

/-- The stored cause persists while the exiting task exists, including
after its address space is released. Removal advances the walk to retired. -/
def afterExit (u : KernelState) (tid : Tid) (cause : Phase) : Phase :=
  if (u.external.task? tid).isSome then cause else .retired

theorem RecordedPhase.exitReply {h s tid a cause u es answers} (record : RecordedPhase h s tid a)
    (known : ExitPhase cause) (other : tid ≠ pid1) (current : s.external.current = some tid)
    (step : Engine.step P s (.reply answers) = .next u es) (change : Changes tid a ⟨s,.reply answers,u,es⟩ cause)
    (ending : u.external.task? tid = none ∨ ∃ t work, u.external.task? tid = some t ∧ t.phase = .exiting work) :
    RecordedPhase (h ++ [⟨s,.reply answers,u,es⟩]) u tid (afterExit u tid cause) := by
  rcases ending with absent | ⟨t,work,found,phase⟩
  · simp only [afterExit,absent,Option.isSome_none,Bool.false_eq_true,ite_false]
    exact record.reply other current step (by cases a <;> exact absent) (fun _ _ => retired_of_absent absent)
  simp only [afterExit,found,Option.isSome_some,ite_true]
  apply record.reply other current step change
  intro p _
  have none : taskResume? u tid = Option.none := by simp [taskResume?,found,phase]
  have neverBlocks : BlockedAt u tid p := by
    intro row e wait hit blocked
    cases Option.some.inj (found.symm.trans hit)
    cases phase.symm.trans blocked
  have atExit : ∃ t work, u.external.task? tid = some t ∧ t.phase = .exiting work := ⟨t,work,found,phase⟩
  cases cause <;> first | exact known.elim | exact ⟨⟨atExit,fun _ => neverBlocks⟩,none⟩

/-- The engine's own exit_group establishes the engine exit phase at the
reply which begins that exit. -/
theorem record_engine_exit {h s u es tid answers} (mi : MachineInv s) (other : tid ≠ pid1)
    (engine : RecordedPhase h s tid .engine) {call : KernelData.PendingSyscall s.external tid}
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 231)
    (step : Engine.step P s (.reply answers) = .next u es) :
    RecordedPhase (h ++ [⟨s,.reply answers,u,es⟩]) u tid (afterExit u tid .engineExit) :=
  engine.exitReply (cause := .engineExit) trivial other call.selected step trivial (exitGroup_target mi other pending nr step).2

/-- Before exec, the measured exit_group is the reporter's own voluntary
exit. The saved syscall distinguishes it from a fatal signal or loader death. -/
theorem record_reporter_exit {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ChildTrack rules h s) (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 231) (step : Engine.step P s (.reply answers) = .next u es) :
    RecordedPhase (h ++ [⟨s,.reply answers,u,es⟩]) u tid (afterExit u tid .reporterExit) := by
  have off := return_ne_dup (mi.childCalls.gate.pending tid other call gate) (by rw [nr]; decide)
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation old inv.endpoint.refined.lifetime.domain other (Option.get_mem call.present)
  obtain ⟨j,rfl⟩ := reporter_of_saved (n := 231) walk.last saved off nr (by decide) (by decide) gate
  have record : RecordedPhase h s tid (.reporter j) := ⟨pre,f,tail,p,cut,birth,live,walk⟩
  exact record.exitReply (cause := .reporterExit) trivial other call.selected step trivial (exitGroup_target mi other pending nr step).2

end ProvableZdr.Gate.Proof.Extra.ChildTrack

import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Machine.Cut.Start
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Machine.Fields.Procs
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDomain
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkDomain
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOverflow
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `ChildLifetime` across an idle quiet edge

The `lifetime` field of `Refinement` at the successor of a quiet edge that is not an instruction
of PID 1 (`parentInstruction e = none`):

* the child index is kept, since a quiet edge keeps the monitor and a valid monitor determines
  `outstandingChild` (`Launch.outstandingChild_eq_active`);
* the process bound is the source `Procs.Facts` at the history's child, which every decision
  preserves at the same index;
* no task appears (`ChildKept`, `KernelFrame.ResumeFrame`, and the handler rows of
  `KernelFrame.Reply`; a returning positive `fork` is not quiet, `no_positive_fork`), which gives
  the `gone` clause;
* a selected PID 1 stands at a `SYSCALL` return, which lies in the gate's wrapper block, or at
  the context its last instruction left (`Cut.carry_visible`), where the source bound applies.
 -/

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup
open ProvableZdr.Gate.Proof.Procs.Retry

/-! ## The child index -/

/-- A quiet edge keeps the history's child index. -/
theorem child_kept {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es) :
    childAfter (outstandingChild h) ⟨s,d,u,es⟩ = outstandingChild h := by
  have valid := inv.endpoint.monitor
  have mon := quiet.2.2.2.2
  have after : (monAt installed (h ++ [⟨s,d,u,es⟩])).valid = true := by rw [mon]; exact valid
  rw [← outstandingChild_snoc, Launch.outstandingChild_eq_active installed _ after,
    Launch.outstandingChild_eq_active installed h valid, mon]
  rfl

/-! ## The parent's program counter -/

/-- Every `SYSCALL` return of the gate lies in the wrapper block of the child window. -/
theorem window_return : ∀ p ∈ syscallPCs, ChildWindow (BitVec.add p 2).toNat := by
  simp only [syscallPCs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide

/-- With a child outstanding, a visible context of PID 1 that is not a `SYSCALL` return lies in
the child window: PID 1's last instruction left it selected there. -/
theorem window_visible {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (away : ∀ p ∈ syscallPCs, ctx.RIP ≠ BitVec.add p 2)
    (shown : Control.scrubContext s = some ctx) (child : outstandingChild h ≠ none) :
    ChildWindow ctx.RIP.toNat := by
  refine Cut.carry_visible (Q := fun g _ => outstandingChild g ≠ none → ChildWindow ctx.RIP.toNat)
    away ?_ ?_ inv src.prefixMachine src.machine shown child
  · intro g t w' inv' _ sc start present
    rcases start with rfl | ⟨g', x, rfl, after, pi⟩
    · exact (present rfl).elim
    · obtain ⟨step, _⟩ := Cut.reached_snoc inv'.reached
      subst after
      obtain ⟨w0, invb⟩ := inv'.prefix g'.length x (by simp)
      rw [List.take_left' rfl] at invb
      rcases x with ⟨s0, d0, u0, es0⟩
      cases d0 with
      | run i =>
        have sel : Control.selected s0 := by
          simp only [parentInstruction] at pi
          split at pi
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact ⟨hc.1, hc.2⟩
          · exact absurd rfl pi
        obtain ⟨task, found, phase⟩ := Cut.scrub_phase sc
        have user : task.phase = .user := by
          rcases Census.run_pid1_direct invb sel step task found with
            user | ⟨_, pending, _⟩ | ⟨_, trapped⟩ | ⟨_, exiting⟩
          · exact user
          · rcases phase with p | p <;> rw [p] at pending <;> cases pending
          · rcases phase with p | p <;> rw [p] at trapped <;> cases trapped
          · rcases phase with p | p <;> rw [p] at exiting <;> cases exiting
        have cur : u0.external.current = some pid1 := by
          by_cases c : u0.external.current = some pid1
          · exact c
          simp [Control.scrubContext, found, user, c, guard, bind, Option.bind, failure] at sc
        have selU : Control.selected u0 := ⟨cur, by simp [found, user, Task.Phase.isUser]⟩
        obtain ⟨tid, tracked⟩ := Option.ne_none_iff_exists'.mp present
        rw [Cut.selected_capture selU sc]
        exact inv'.endpoint.refined.lifetime.parent tid tracked cur selU.2
      | _ => simp [parentInstruction] at pi
  · intro g x w' invb mib step idle sc q present
    apply q
    intro gone
    apply present
    rw [outstandingChild_snoc, gone]
    have peer := Cut.visible_peer sc
    unfold childAfter
    cases call : x.call with
    | none => rfl
    | some c => simp [peer c call]

/-- With a child outstanding, PID 1 selected in user mode after an idle edge is in the child
window. -/
theorem window_idle {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (idle : parentInstruction ⟨s,d,u,es⟩ = none)
    (child : outstandingChild h ≠ none) (cur : u.external.current = some pid1)
    (user : (u.external.task? pid1).any (fun t => t.phase.isUser) = true) :
    ChildWindow u.RIP.toNat := by
  have shown := Control.activeContext cur user
  by_cases ret : ∃ p ∈ syscallPCs, (Machine.ThreadContext.capture u).RIP = BitVec.add p 2
  · obtain ⟨p, mem, eq⟩ := ret
    have win := window_return p mem
    rw [← eq] at win
    exact win
  · have away : ∀ p ∈ syscallPCs, (Machine.ThreadContext.capture u).RIP ≠ BitVec.add p 2 :=
      fun p mem eq => ret ⟨p, mem, eq⟩
    exact window_visible inv src away
      (Cut.idle_visible_before inv src.machine step idle away shown) child

/-! ## Assembly -/

/-- `ChildLifetime` across an edge that keeps the child index and the process bound and adds no
task. -/
theorem lifetime_of_frames {h : List Edge} {e : Edge} (life : ChildLifetime h e.before)
    (keep : childAfter (outstandingChild h) e = outstandingChild h)
    (domain : ProcessDomain e.after.external (outstandingChild h))
    (back : ∀ t task, e.after.external.task? t = some task →
      ∃ prev, e.before.external.task? t = some prev)
    (parent : ∀ tid, outstandingChild h = some tid → e.after.external.current = some pid1 →
      (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true →
      ChildWindow e.after.RIP.toNat) :
    ChildLifetime (h ++ [e]) e.after := by
  refine ⟨?_, ?_,
    (privconst% ProvableZdr.Gate.Proof.ChildLifetime ProvableZdr.Gate.Proof.gone_snoc) life.gone ?_⟩
  · rw [outstandingChild_snoc, keep]; exact domain
  · rw [outstandingChild_snoc, keep]; exact parent
  · intro tid absent _
    cases now : e.after.external.task? tid with
    | none => rfl
    | some t =>
      obtain ⟨prev, was⟩ := back tid t now
      rw [absent] at was
      cases was

/-! ## The process bound and the task table, by decision -/

/-- An instruction of a task other than PID 1 keeps the process facts at the same child index
(`Fields.Procs.trapped_facts`, with the index kept). -/
theorem run_facts {s u : KernelState} {es i child} (mi : MachineInv s)
    (old : Procs.Facts s.external child) (step : Engine.step P s (.run i) = .next u es)
    (idle : parentInstruction ⟨s,.run i,u,es⟩ = none) : Procs.Facts u.external child := by
  have other : ∀ _ : KernelData.UserExecution s.external pid1, False := by
    intro task
    have source : s.external.task? pid1 = some task.task := Option.get_mem task.present
    have sel : Control.selected s := by
      refine ⟨task.selected, ?_⟩
      rw [source]
      simp only [Option.any_some]
      exact task.user
    have hpi : parentInstruction ⟨s, .run i, u, es⟩ = some s.RIP := by
      simp [parentInstruction, sel.1, sel.2]
    rw [idle] at hpi
    cases hpi
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  rcases Procs.run_step_or_trapped platform old (fun task _ _ _ _ => (other task).elim) step with
    done | ⟨tid, task, after, trap, ref, ran, facts, selected, edge⟩
  · exact done
  · have parent : tid ≠ pid1 := by
      rintro rfl
      exact other task
    obtain ⟨_, groups, threads⟩ := Files.attempt_processes platform i task (.inr (.inr ⟨trap, ran⟩))
    obtain ⟨init, found, root, _, _⟩ := mi.pid1.pid1Process.task
    have lead := threads pid1
    rw [found] at lead
    obtain ⟨t, row, phase⟩ := Procs.attempt_trap_phase i task ran
    cases Option.some.inj ((Option.get_mem ref.present).symm.trans row)
    cases held : after.external.task? pid1 with
    | none => rw [held] at lead; exact absurd lead (by simp)
    | some top =>
      rw [held] at lead
      have group : top.process = init.process := Option.some.inj lead
      refine Procs.child_trap_facts ref trap _ facts held (group.trans root) parent phase ?_ edge
      intro p present
      exact mi.defaultActions _ p (by simpa only [KernelData.process?, groups] using present)

/-- An accepted instruction adds no task (as in `Extra.ChildTrack.TaskBound.run`). -/
theorem run_back {s u : KernelState} {es i} (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ t task, u.external.task? t = some task → ∃ prev, s.external.task? t = some prev := by
  intro tid now hit
  rcases ChildKept.run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.pid1.pid1Process
      mi.defaultActions step with keep | ⟨actor, mid, caller, entry, _, keep, called, target⟩
  · exact (keep.tasks tid now hit).imp fun _ h => h.1
  · change u.external.task? tid = some now at hit
    rw [target, task?_setTask] at hit
    split at hit
    · rename_i eq
      subst tid
      exact (keep.tasks _ _ called).imp fun _ h => h.1
    · exact (keep.tasks tid now hit).imp fun _ h => h.1

/-- A resume keeps the process facts at the same child index (`Fields.Procs.resume_retry_facts`,
with the index kept). -/
theorem resume_facts {s u : KernelState} {es tid answers child} (mi : MachineInv s)
    (old : Procs.Facts s.external child)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Procs.Facts u.external child := by
  by_cases paused : ∃ t e, s.external.task? tid = some t ∧ t.phase = .blocked e .pause
  · obtain ⟨_, _, found, blocked⟩ := paused
    exact Fields.Procs.resume_pause_facts old mi.pid1.noKvm found blocked step
  by_cases sleeping : ∃ t e timer, s.external.task? tid = some t ∧ t.phase = .blocked e (.sleep timer)
  · obtain ⟨_, _, _, found, blocked⟩ := sleeping
    exact Fields.Procs.resume_sleep_facts mi old found blocked step
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  have hs := Procs.HandlerState.of_machine mi old
  obtain ⟨t, e, wait, found, blocked, _, _⟩ :=
    Resume.resume_rows hs.ready mi.sockets (old.waits tid) ran
  have gate := old.waits tid t e wait found blocked
  cases wait <;> try exact False.elim gate
  case pause => exact (paused ⟨_, _, found, blocked⟩).elim
  case sleep => exact (sleeping ⟨_, _, _, found, blocked⟩).elim
  case child => exact resume_wait4 old hs.noKvm hs.ready hs.empty mi.sockets found blocked ran
  case pipeRead => exact resume_pipe_read hs mi.sockets found blocked ran
  case pipeReadv => exact resume_pipe_readv hs mi.sockets found blocked ran
  case pipeWrite => exact resume_pipe_write hs mi.sockets found blocked ran
  case pipeWritev => exact resume_pipe_writev hs mi.sockets found blocked ran
  case socket wait =>
    cases wait <;> try exact False.elim gate
    case vsock op =>
      cases op with
      | connect => exact resume_vsock_connect hs mi.sockets found blocked ran
      | send => exact resume_vsock_send hs mi.sockets found blocked ran
      | receive => exact resume_vsock_receive hs mi.sockets found blocked ran

/-- A resume adds no task. -/
theorem resume_back {s u : KernelState} {es tid answers} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∀ t task, u.external.task? t = some task → ∃ prev, s.external.task? t = some prev := by
  obtain ⟨_, _, mine, _, _, _, _, here, _, history, _, _⟩ := (KernelFrame.resume mi step).trace
  intro t task found
  by_cases same : t = tid
  · subst same
    exact ⟨mine, here⟩
  · obtain ⟨old, was, _⟩ := history.others t task same found
    exact ⟨old, was⟩

/-! ## Replies -/

/-- Every task of `u` is a task of `k`. -/
def Back (k u : KernelData) : Prop :=
  ∀ t task, u.task? t = some task → ∃ prev, k.task? t = some prev

theorem Back.of_tasks {k u : KernelData} (tasks : u.tasks = k.tasks) : Back k u :=
  fun _ task found => ⟨task, by simpa only [KernelData.task?, tasks] using found⟩

theorem Back.trans {a b c : KernelData} (ab : Back a b) (bc : Back b c) : Back a c :=
  fun t task found =>
    let ⟨mid, was⟩ := bc t task found
    ab t mid was

theorem Back.of_rows {k u : KernelData} (rows : HandlerTasks k u) : Back k u :=
  fun t task found => (rows t task found).imp fun _ h => h.1

/-- A task table bound follows from the old one when no task appears. -/
theorem Back.domain {k u : KernelData} {c : Option Tid} (back : Back k u)
    (old : ProcessDomain k c) (groups : ∀ p, p ∈ u.processes → p ∈ k.processes) :
    ProcessDomain u c := by
  refine old.of_domains ?_ groups
  intro t member
  obtain ⟨task, found⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp member)
  obtain ⟨prev, was⟩ := back t task found
  exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was)

/-- Copy of the private `grows_sockets` (`Sub/KfChild/Cr2Step.lean`). -/
theorem grows_sockets {k v : KernelData} (growth : KernelFrame.Grows k v)
    (old : OnlyVsockSockets k) : OnlyVsockSockets v := by
  induction growth with
  | refl => exact old
  | grow _ id start count region _ ih =>
    exact fun sid sock got => ih sid sock (KernelFrame.grow_socket _ id start count _ _ sid ▸ got)

/-- The handlers of `dup2`, `socket`, `pipe2` and `arch_prctl` add no task (as
`Sub.KfChild.device_clear`). -/
theorem device_back {nr a k u} (sockets : OnlyVsockSockets k)
    (device : KernelFrame.Device nr a k u) : Back k u := by
  obtain ⟨before, after, grows, body, quiet⟩ := device
  have socks : OnlyVsockSockets before := grows_sockets grows sockets
  refine ((Back.of_tasks grows.quiet.tasks).trans ?_).trans (.of_tasks quiet.tasks)
  cases body with
  | dup h =>
    rcases h with rfl | ⟨table, caller, d, _, _, _, rfl | ⟨released, es, rel⟩⟩
    · exact .of_tasks rfl
    · exact .of_tasks rfl
    · have q := Quiet.releaseChecked (k := before.modifyFileTable caller.fileTable _)
        (fun id s got => socks id s got) rel
      exact (Back.of_tasks (k := before) rfl).trans (.of_tasks q.tasks)
  | socket h =>
    rcases h with st | ⟨mid, caller, fd, file, sockets', st, _, rfl⟩
    · exact .of_tasks st.tasks
    · exact (Back.of_tasks st.tasks).trans (.of_tasks rfl)
  | pipe h =>
    rcases h with q | ⟨mid, caller, fd1, fd2, f1, f2, pipes, q, _, rfl⟩
    · exact .of_tasks q.tasks
    · exact (Back.of_tasks q.tasks).trans (.of_tasks rfl)
  | arch h =>
    rcases h with handled | ⟨tid, task, entry, _, found, rfl⟩
    · exact .of_rows handled.tasks
    · intro t new hit
      rw [task?_setTask] at hit
      split at hit
      · rename_i eq
        exact ⟨task, eq ▸ found⟩
      · exact ⟨new, hit⟩

/-- A reply that is not a `fork` of PID 1 adds no task. The handler rows are those of
`KernelFrame.Reply`. An `execve` is the child's, so the bound at the successor names a task of
the source. -/
theorem reply_back {s u : KernelState} {answers es} {child : Option Tid} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (old : ProcessDomain s.external child) (new : ProcessDomain u.external child)
    (plain : ¬ ∃ call : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some call ∧ Engine.syscallNumber call.entry.context = 57) :
    Back s.external u.external := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran done_ allowed kept ready noRestore init common fork openRows
      ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
    have finish : Back r.kernel u.external :=
      fun t task found => (after.child.tasks t task found).imp fun _ h => h.1
    obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
    rcases child_reply_census_split _ allowed with closed | field | rest
    · exact (Back.of_rows (common closed).tasks).trans finish
    · exact (device_back mi.sockets (devices field)).trans finish
    · simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at rest
      rcases rest with o | f | e | x
      · exact (Back.of_tasks (openRows (BitVec.eq_of_toNat_eq o)).1).trans finish
      · exfalso
        have nr : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq f
        by_cases who : tid = pid1
        · subst who
          exact plain ⟨call, pending, nr⟩
        · have listed := mi.childCalls.pending_number who call
          rw [nr] at listed
          exact absurd listed (by decide)
      · have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq e
        have other : tid ≠ pid1 := by
          rintro rfl
          obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
          have listed := registers.1.allowed
          rw [nr] at listed
          exact absurd listed (by decide)
        have mine : some tid = child :=
          (old.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
            (Option.isSome_of_eq_some found))).resolve_left other
        obtain ⟨init, initFound, _⟩ := mi.pid1.pid1Process.task
        intro t task hit
        rcases new.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)) with
          rfl | same
        · exact ⟨init, initFound⟩
        · obtain rfl : t = tid := Option.some.inj (same.trans mine.symm)
          exact ⟨call.task, found⟩
      · exact (Back.of_rows (exitGroup (BitVec.eq_of_toNat_eq x)).taskRows).trans finish
  | exit r current found phase ran done_ stage release notify stored timers outcome after =>
    exact (Back.of_rows stage.taskRows).trans
      (fun t task found => (after.child.tasks t task found).imp fun _ h => h.1)
  | @start tid task ctx addr r current found phase ran done_ stores noStore started tasks groups
      stored timers rows =>
    intro t new hit
    have row := rows.tasks t
    rw [hit, Option.map_some] at row
    obtain ⟨prev, was, _⟩ := Option.map_eq_some_iff.mp row.symm
    exact ⟨prev, was⟩

/-- The process bound and the task table across a quiet reply. -/
theorem reply_frames {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (quiet : NoEmission h s (.reply answers) u es) :
    ProcessDomain u.external (outstandingChild h) ∧ Back s.external u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  let old : Procs.Facts s.external (outstandingChild h) :=
    {facts with domain := inv.endpoint.refined.lifetime.domain}
  by_cases forked : ∃ call : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some call ∧ Engine.syscallNumber call.entry.context = 57
  · obtain ⟨call, pending, nr⟩ := forked
    obtain ⟨v, last, returned, raw, seen, bounds, post⟩ :=
      Extra.ChildTrack.fork_return_rows inv mi pending nr step
    rcases bounds with neg | ⟨lo, _⟩
    · have same := fork_nonpositive_keeps_kernel call.selected (Int.le_of_lt neg) raw
      obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
      have back : Back s.external u.external := by
        intro t task hit
        rw [post, same, task?_setTask] at hit
        split at hit
        · rename_i eq
          exact ⟨call.task, eq ▸ found⟩
        · exact ⟨task, hit⟩
      refine ⟨back.domain old.domain ?_, back⟩
      intro p member
      rw [post, same] at member
      exact member
    · exact (no_positive_fork inv quiet seen rfl rfl rfl (by omega)).elim
  · have sel : s.external.current ≠ none := by
      intro idle
      have reached : Procs.ReachedFacts s.external (outstandingChild h) := ⟨old, old.noNotification⟩
      rw [reached.idle_reply idle] at step
      contradiction
    have domain : ProcessDomain u.external (outstandingChild h) := by
      apply Fields.Procs.reply_facts_with_fork inv mi old sel step
      · exact fun kept => kept.domain
      · intro tid r call pending nr _ _
        by_cases who : tid = pid1
        · subst who
          exact (forked ⟨call, pending, nr⟩).elim
        · have listed := mi.childCalls.pending_number who call
          rw [nr] at listed
          exact absurd listed (by decide)
    exact ⟨domain, reply_back mi step old.domain domain forked⟩

/-! ## The field -/

/-- `ChildLifetime` at the successor of a quiet schedule, reply, resume, or instruction of a task
other than PID 1. -/
theorem lifetime_idle {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (idle : parentInstruction ⟨s,d,u,es⟩ = none)
    (task : TaskDecision d = true) : ChildLifetime (h ++ [⟨s,d,u,es⟩]) u := by
  have mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  let old : Procs.Facts s.external (outstandingChild h) :=
    {facts with domain := inv.endpoint.refined.lifetime.domain}
  have frames : ProcessDomain u.external (outstandingChild h) ∧
      ∀ t task, u.external.task? t = some task → ∃ prev, s.external.task? t = some prev := by
    cases d with
    | run i => exact ⟨(run_facts mi old step idle).domain, run_back mi step⟩
    | schedule tid =>
      have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      refine ⟨(old.schedule mi.childCalls.gate.noExec ready step).domain, ?_⟩
      intro t task found
      exact ((ChildKept.schedule ready step).tasks t task found).imp fun _ h => h.1
    | resume tid a => exact ⟨(resume_facts mi old step).domain, resume_back mi step⟩
    | reply a => exact reply_frames inv mi step quiet
    | network id event => cases task
    | trigger id answers => cases task
    | externalPipeEnd _ => external_pipe_end
    | reapExternal pid => cases task
  exact lifetime_of_frames (e := ⟨s,d,u,es⟩) inv.endpoint.refined.lifetime (child_kept inv quiet)
    frames.1 frames.2 (fun tid tracked cur user =>
      window_idle inv src step idle (by rw [tracked]; exact Option.some_ne_none tid) cur user)

/-- `ChildLifetime` at the successor of a quiet task decision, from the field at the successor of
an instruction of PID 1, which `lifetime_idle` does not reach. -/
theorem lifetime_of_residue {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (task : TaskDecision d = true)
    (rest : parentInstruction ⟨s,d,u,es⟩ ≠ none → ChildLifetime (h ++ [⟨s,d,u,es⟩]) u) :
    ChildLifetime (h ++ [⟨s,d,u,es⟩]) u := by
  by_cases idle : parentInstruction ⟨s,d,u,es⟩ = none
  · exact lifetime_idle inv src step quiet idle task
  · exact rest idle

end ProvableZdr.Gate.Proof.QuietRest

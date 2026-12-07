import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorHandler
import ProvableZdr.Gate.Proof.Machine.CallPolicyParentWait
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigStep

/-! # Blocked engine reads across a reply outside the closed child census

`ChildFds.BlockedReadPipe` after a reply whose caller is PID 1, or a child whose call number is
not in `closedReplyNumbers`, or an exit stage or a clone start.

A blocked engine read at a reached state reads a stdio descriptor (`engine_read_stdio`): its wait
names a pipe, and `ChildEngineFds` puts every engine pipe at 0, 1 or 2. PID 1's handlers keep
those three entries (`engine_descriptor_handler`) and, given that they keep the engine's wait
(`ParentPeerWaits`), the blocked read keeps its witness. A child caller outside the closed census
cannot leave itself blocked, and it is the only task other than PID 1. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A blocked engine read at a reached state waits on the pipe its descriptor names, and that
descriptor is 0, 1 or 2. -/
theorem engine_read_stdio {s : KernelState} (mi : MachineInv s) {tid : Tid} {t : Task} {e w}
    (child : tid ≠ pid1) (engine : childExecutable s tid = some 4)
    (row : s.external.task? tid = some t) (phase : t.phase = .blocked e w)
    (number : (Engine.syscallNumber e.context).toNat = 0 ∨ (Engine.syscallNumber e.context).toNat = 19) :
    ∃ id entry, ChildFds.PipeReadOf w id ∧ entry.openFileId = id ∧
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ∈ [0,1,2] ∧
      KernelFrame.ResolvedEntry s.external tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat entry := by
  obtain ⟨id, pipe, slot⟩ := mi.childFds.readWaits child engine row phase number
  generalize ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = fd at slot ⊢
  obtain ⟨f, -, opened, p, target⟩ := ChildFds.pipeReadFile (u := s) (ans := []) (es := [])
    (c := ⟨tid, 0, Engine.syscallArguments e.context, none⟩) mi row phase pipe
  cases tab : s.external.fileTable? t.fileTable with
  | none => simp [descriptorId, row, tab] at slot
  | some table =>
    cases ent : table.descriptors.get? fd with
    | none =>
      rw [Std.TreeMap.get?_eq_getElem?] at ent
      simp [descriptorId, row, tab, ent] at slot
    | some entry =>
      have named : entry.openFileId = id := by
        rw [Std.TreeMap.get?_eq_getElem?] at ent
        simpa [descriptorId, row, tab, ent] using slot
      have file : descriptorFile? s tid fd = some f := by
        simp only [descriptorFile?, row, tab, ent, named, opened, Option.bind_eq_bind, Option.bind_some]
      have small : fd ∈ [0,1,2] := by
        rcases mi.childFds.engine tid fd f child engine file with stdio | ⟨_, files, _⟩
        · rcases stdio with ⟨rfl, _⟩ | ⟨h, _⟩
          · simp
          · rcases h with rfl | rfl <;> simp
        · rcases files with h | h <;> rw [h] at target <;> cases target
      exact ⟨id, entry, pipe, named, small, t, table, f, row, tab, ent, named ▸ opened⟩

/-- PID 1's handler and its completion keep the wait of every task other than PID 1, up to
`wait4`'s rewrite of an exact-PID child wait into a stale one (`KfSigkill.WaitBefore`). -/
def ParentPeerWaits (s u : KernelState) : Prop :=
  ∀ q e w, q ≠ pid1 → Coverage.WaitingAt u.external q e w → KfSigkill.WaitBefore s.external q e w

/-- A reply to PID 1 keeps every blocked engine read, given that it keeps the engine's wait. -/
theorem readWaits_parent {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1} {r : Syscalls.Result}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (after : KernelFrame.Completion r.kernel u.external) (peer : ParentPeerWaits s u) :
    ChildFds.BlockedReadPipe u := by
  intro tid t e w child engine row phase number
  obtain ⟨m, mid, keeps⟩ := after.child.tasks tid t row
  obtain ⟨m', mid', blockedR⟩ := after.rows.waits tid e w ⟨t, row, phase⟩
  cases Option.some.inj (mid.symm.trans mid')
  have exeR : childExecutable {s with external := r.kernel} tid = some 4 :=
    (childExecutable_of_task (s := {s with external := r.kernel}) (u := u) after.child.exe row mid
      keeps.1).symm.trans engine
  have live : ∀ w', m.phase ≠ .exiting w' := by
    intro w' h
    rw [blockedR] at h
    cases h
  rcases KernelFrame.engine_descriptor_handler inv mi step call rfl pending ran tid m child mid live exeR with
    ⟨⟨b, was, _, exeS⟩, entries⟩ | ⟨⟨same, _⟩, _⟩
  · rcases peer tid e w child ⟨t, row, phase⟩ with ⟨b', was', blockedS⟩ |
      ⟨c, status, usage, rfl, b', was', blockedS⟩
    rotate_left
    · cases Option.some.inj (was.symm.trans was')
      obtain ⟨_, _, pipe, _⟩ := engine_read_stdio mi child exeS was blockedS number
      rcases pipe with ⟨_, _, wrong⟩ | ⟨_, _, wrong⟩ <;> cases wrong
    cases Option.some.inj (was.symm.trans was')
    obtain ⟨id, entry, pipe, named, small, resolved⟩ := engine_read_stdio mi child exeS was blockedS number
    refine ⟨id, pipe, ?_⟩
    obtain ⟨m2, table, f, hit, tab, slot, _⟩ := entries _ small entry resolved
    cases Option.some.inj (mid.symm.trans hit)
    have tab' : u.external.fileTable? t.fileTable = some table := by
      simpa only [KernelData.fileTable?, keeps.2.1, after.rows.tables] using tab
    simp only [descriptorId, row, tab', slot, named, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · exact absurd same child

/-- `completeSyscall` returns a value only to a caller whose call is still pending. -/
private theorem pending_of_returns {s u : KernelState} {tid es v} {r : Syscalls.Result}
    (out : r.outcome = .returns v) (step : Engine.completeSyscall P s tid r = .next u es) :
    ∃ call, r.kernel.pendingSyscall? tid = some call := by
  -- lean-x86: the caller lookup sits inside `resume`, under the restart-code split;
  -- with no pending call every branch is a gap.
  cases pending : r.kernel.pendingSyscall? tid with
  | some call => exact ⟨call, rfl⟩
  | none =>
    exfalso
    simp only [Engine.completeSyscall, out, Rseq.guardTransition, pending] at step
    have gapIte : ∀ (c : Prop) {_ : Decidable c} (a b),
        (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
      intro c _ a b
      by_cases hc : c <;> simp [hc]
    repeat' (first | contradiction | exact gapIte _ _ _ step | split at step)

/-- `completeSyscall` stages an exit only for a caller that has exit work. -/
private theorem exiting_of_exits {s u : KernelState} {tid es} {r : Syscalls.Result} {t : Task}
    (out : r.outcome = .exits) (step : Engine.completeSyscall P s tid r = .next u es)
    (row : r.kernel.task? tid = some t) : t.exitWork.isSome = true := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i allowed
  cases work : t.exitWork <;> simp_all

/-- `completeSyscall` installs an image only when the selected task is in user mode in the
caller's group. -/
private theorem user_of_executes {s u : KernelState} {tid es ip sp} {r : Syscalls.Result}
    (out : r.outcome = .executes ip sp) (step : Engine.completeSyscall P s tid r = .next u es) :
    ∃ q caller before, r.kernel.current = some q ∧ r.kernel.task? q = some caller ∧
      s.external.task? tid = some before ∧ caller.process = before.process ∧
      caller.phase.isUser = true := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i q caller before current selected found
  split at step
  · contradiction
  · rename_i same
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false] at same
    refine ⟨q, caller, before, current, ?_, found, same.1, same.2⟩
    simpa only [KernelData.currentTask?, current, Option.bind_some] using selected

private theorem not_blocked_of_syscall {t : Task} {e w entry} (blocked : t.phase = .blocked e w)
    (pending : t.phase = .syscall entry) : False := by
  rw [blocked] at pending
  cases pending

/-- A child caller outside the closed census is the only task besides PID 1, and the reply does
not leave it blocked on a read. -/
theorem readWaits_child_open {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {tid : Tid} {call : KernelData.PendingSyscall s.external tid} {r : Syscalls.Result}
    (child : tid ≠ pid1) (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es)
    (outside : (Engine.syscallNumber call.entry.context).toNat ∉ closedReplyNumbers)
    (openRows : Engine.syscallNumber call.entry.context = 2 → r.kernel.tasks = s.external.tasks ∧
      r.kernel.processes = s.external.processes)
    (exitGroup : Engine.syscallNumber call.entry.context = 231 → Departs s.external r.kernel)
    (after : KernelFrame.Completion r.kernel u.external) :
    ChildFds.BlockedReadPipe u := by
  intro id t e w other engine row phase number
  obtain ⟨m, mid, blockedR⟩ := after.rows.waits id e w ⟨t, row, phase⟩
  obtain ⟨_, caller, callPhase⟩ := pendingSyscall_lookup call
  obtain ⟨notInit, lone, _⟩ := ChildCases.childApart mi caller child
  have only {q b} (hit : s.external.task? q = some b) (off : q ≠ pid1) : q = tid :=
    (lone q b hit).resolve_right off
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers, n ∉ closedReplyNumbers →
      n ∈ [2, 33, 59, 158, 231] := by decide
  have split := census _ (mi.childCalls.pending_number child call) outside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at split
  rcases split with n | n | n | n | n
  · -- open (2): the handler keeps every task row.
    have tasks := (openRows (BitVec.eq_of_toNat_eq n)).1
    have hs : s.external.task? id = some m := by simpa only [KernelData.task?, tasks] using mid
    obtain rfl := only hs other
    cases Option.some.inj (caller.symm.trans hs)
    exact (not_blocked_of_syscall blockedR callPhase).elim
  · -- dup2 (33): only the forked gate copy issues it, and an engine row is an engine row before.
    have nr : Engine.syscallNumber call.entry.context = 33 := BitVec.eq_of_toNat_eq n
    obtain ⟨m', mid', keeps⟩ := after.child.tasks id t row
    cases Option.some.inj (mid.symm.trans mid')
    have exeR : childExecutable {s with external := r.kernel} id = some 4 :=
      (childExecutable_of_task (s := {s with external := r.kernel}) (u := u) after.child.exe row mid
        keeps.1).symm.trans engine
    have live : ∀ w', m.phase ≠ .exiting w' := by
      intro w' h
      rw [blockedR] at h
      cases h
    rcases KernelFrame.engine_descriptor_handler inv mi step call rfl pending ran id m other mid live exeR with
      ⟨⟨b, was, _, exeS⟩, _⟩ | ⟨⟨_, nr59⟩, _⟩
    · obtain rfl := only was other
      have listed := (mi.childCalls.engine.pending id child call exeS).1.allowed
      rw [nr] at listed
      exact absurd listed (by decide)
    · rw [nr] at nr59
      exact absurd nr59 (by decide)
  · -- execve (59): the outcome is an error return, a staged exit or an installed image.
    have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq n
    obtain ⟨index, facts⟩ := mi.procs
    obtain ⟨result, _⟩ := Procs.ExecCall.dispatch_descriptors mi facts call nr ran
    have member {v : KernelData} {i x} (hit : v.task? i = some x) : i ∈ v.tasks :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)
    have domain : ProcessDomain r.kernel index := by
      generalize r.outcome = out at result
      cases result with
      | returns v h | executes _ _ h => exact h.facts.domain
      | exits h => exact h.domain
    have childId : some tid = index := (facts.domain.task tid (member caller)).resolve_left child
    have inR {q x} (hit : r.kernel.task? q = some x) (off : q ≠ pid1) : q = tid :=
      Option.some.inj (((domain.task q (member hit)).resolve_left off).trans childId.symm)
    obtain rfl := inR mid other
    generalize out : r.outcome = o at result
    cases result with
    | returns v _ =>
      obtain ⟨c, pend⟩ := pending_of_returns out done_
      obtain ⟨_, found, ph⟩ := pendingSyscall_lookup c
      cases Option.some.inj (mid.symm.trans found)
      exact (not_blocked_of_syscall blockedR ph).elim
    | exits _ =>
      have work := exiting_of_exits out done_ mid
      simp [Task.exitWork, blockedR] at work
    | executes ip sp h =>
      obtain ⟨q, sel, before, current, found, was, same, user⟩ := user_of_executes out done_
      cases Option.some.inj (caller.symm.trans was)
      by_cases init : q = pid1
      · subst q
        have identity := h.ready.init
        rw [found, Option.map_some, Option.some.injEq] at identity
        exact (notInit (same.symm.trans identity)).elim
      · obtain rfl := inR found init
        cases Option.some.inj (mid.symm.trans found)
        rw [blockedR] at user
        cases user
  · -- arch_prctl (158): the kernel is unchanged or the caller's entry is rewritten.
    have nr : Engine.syscallNumber call.entry.context = 158 := BitVec.eq_of_toNat_eq n
    rcases (Procs.arch_result mi call nr ran).2 with eq | eq
    · subst eq
      obtain rfl := only mid other
      cases Option.some.inj (caller.symm.trans mid)
      exact (not_blocked_of_syscall blockedR callPhase).elim
    · subst eq
      change (s.external.setTask tid _).task? id = some m at mid
      rw [task?_setTask] at mid
      split at mid
      · cases mid
        cases blockedR
      · rename_i differs
        exact (differs (only mid other).symm).elim
  · -- exit_group (231): every surviving row keeps its waits from a waiting row.
    obtain ⟨b, was, dep⟩ := (exitGroup (BitVec.eq_of_toNat_eq n)).tasks id m mid
    obtain rfl := only was other
    cases Option.some.inj (caller.symm.trans was)
    rcases dep.2.2.2.2.1 e (.inl ⟨w, blockedR⟩) with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [callPhase] at eq <;> cases eq

/-- An exit stage runs for a child (PID 1 is settled): every surviving row comes from a row of
the exiting child, which stays exiting. -/
theorem readWaits_exit {s u : KernelState} {tid : Tid} {task : Task} {work} {r : Syscalls.Result}
    (mi : MachineInv s) (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : Departs s.external r.kernel) (after : KernelFrame.Completion r.kernel u.external) :
    ChildFds.BlockedReadPipe u := by
  have child : tid ≠ pid1 := by
    rintro rfl
    have idle := (mi.pid1.settled _ found).idle
    simp [Task.exitWork, phase] at idle
  obtain ⟨_, lone, _⟩ := ChildCases.childApart mi found child
  intro id t e w other engine row blocked number
  obtain ⟨m, mid, blockedR⟩ := after.rows.waits id e w ⟨t, row, blocked⟩
  obtain ⟨b, was, dep⟩ := stage.tasks id m mid
  obtain rfl := (lone id b was).resolve_right other
  cases Option.some.inj (found.symm.trans was)
  obtain ⟨next, exiting⟩ := dep.2.2.2.2.2.2.1 work phase
  rw [blockedR] at exiting
  cases exiting

/-- A clone start runs for a child (PID 1 is settled): the only other row is the starting one. -/
theorem readWaits_start {s u : KernelState} {tid : Tid} {task : Task} {ctx addr}
    (mi : MachineInv s) (found : s.external.task? tid = some task) (phase : task.phase = .starting ctx addr)
    (rows : ScheduleRows.Kept s.external u.external) : ChildFds.BlockedReadPipe u := by
  have child : tid ≠ pid1 := by
    rintro rfl
    have good := (mi.pid1.settled _ found).phase
    rw [phase] at good
    exact good
  obtain ⟨_, lone, _⟩ := ChildCases.childApart mi found child
  intro id t e w other engine row blocked number
  obtain ⟨b, was, blockedS⟩ := rows.waits id e w ⟨t, row, blocked⟩
  obtain rfl := (lone id b was).resolve_right other
  cases Option.some.inj (found.symm.trans was)
  rw [phase] at blockedS
  cases blockedS

/-- PID 1's replies for the numbers `parentReplyWait` covers keep every other task's wait. -/
theorem parent_peer_waits {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,16,34,41,57,62,228,230,293,318]) :
    ParentPeerWaits s u := by
  obtain ⟨cur, _, _⟩ := pendingSyscall_lookup call
  cases hc : (Edge.mk s (.reply answers) u es).call with
  | none => simp [Edge.call, cur, pending] at hc
  | some c =>
    obtain ⟨tid', nr', args', res'⟩ := c
    obtain ⟨ref, refPending, nrEq, _, _⟩ := Contracts.Attempt.call_reply rfl hc
    obtain ⟨cur', _, _⟩ := pendingSyscall_lookup ref
    have parent : tid' = pid1 := Option.some.inj (cur'.symm.trans cur)
    subst parent
    cases Option.some.inj (pending.symm.trans refPending)
    intro q e w child held
    have listed : nr' ∈ [2,3,16,34,41,57,62,228,230,293,318] := by
      have eq : nr' = (Engine.syscallNumber call.entry.context).toNat := nrEq
      rw [eq]
      exact number
    exact .inl (CallPolicy.parentReplyWait inv mi step hc rfl child listed held)

/-- The reply cases outside the closed child census keep every blocked engine read, given that
PID 1's handlers for 0, 1, 9, 42 and 61 keep the other tasks' waits. -/
theorem readWaits_reply_full {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (outside : ∀ tid (call : KernelData.PendingSyscall s.external tid), tid ≠ pid1 →
      s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat ∉ closedReplyNumbers)
    (parentWaits : ∀ call : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some call →
      (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,9,42,61] → ParentPeerWaits s u) :
    ChildFds.BlockedReadPipe u := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran done_ _ _ _ _ _ _ _ openRows _ _ _ _ _ _ _ exitGroup after =>
    by_cases parent : tid = pid1
    · subst parent
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
      have listed := registers.1.allowed
      have peers : ParentPeerWaits s u := by
        have split : ∀ n ∈ [0, 1, 2, 3, 9, 16, 34, 41, 42, 57, 61, 62, 228, 230, 293, 318],
            n ∈ [0,1,9,42,61] ∨ n ∈ [2,3,16,34,41,57,62,228,230,293,318] := by decide
        rcases split _ listed with five | covered
        · exact parentWaits call pending five
        · exact parent_peer_waits inv mi step pending covered
      exact readWaits_parent inv mi step pending ran after peers
    · exact readWaits_child_open inv mi step parent pending ran done_ (outside tid call parent pending)
        openRows exitGroup after
  | exit r current found phase ran done_ stage _ _ _ _ _ after =>
    exact readWaits_exit mi found phase stage after
  | start current found phase ran done_ _ _ _ _ _ _ _ rows =>
    exact readWaits_start mi found phase rows

end ProvableZdr.Gate.Proof.Sub.KfChild

import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigKill
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
set_option quotPrecheck false
local notation "DoWait" => privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait

private theorem memory_tables {k u : KernelData} (frame : Procs.MemoryFrame k u) :
    u.tasks = k.tasks ∧ u.processes = k.processes := by
  cases frame
  exact ⟨rfl, rfl⟩

/-- Site fact for reaping: a group with a waitable status has no task left. -/
def ZombiesGone (k : KernelData) : Prop :=
  ∀ pid p, k.process? pid = some p → p.exitStatus.isSome = true →
    ∀ q t, k.task? q = some t → t.process ≠ pid

/-- `ZombiesGone` from the main proof's process facts: every task leads its own group (`TaskLeaders`),
and a group with a waitable status has no leader task (`ProcessDomain.departed`). -/
theorem zombiesGone_of_facts {k : KernelData} {child : Option Tid} (facts : Procs.Facts k child) :
    ZombiesGone k := by
  intro pid p found zombie q t got same
  have lead := facts.leaders q t got
  rw [lead] at same
  subst same
  exact ProcessDomain.departed facts.tasks facts.groups found zombie
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got))

/-- Reaping a group none of whose tasks is left. Exact-PID waits for its leader become waits for a
stale PID (`WaitBefore`'s right disjunct). -/
theorem reap_sig {owner : Tid} {k : KernelData} {pid : ProcessId}
    (noTask : ∀ q t, k.task? q = some t → t.process ≠ pid) :
    SigStep owner k (k.reapProcess pid) := by
  have task_back {q t} (found : (k.reapProcess pid).task? q = some t) :
      ∃ old, k.task? q = some old ∧
        t.process = old.process ∧ t.exitWork = old.exitWork ∧
        t.pendingSignals = old.pendingSignals ∧ t.sharedSignalWake = old.sharedSignalWake ∧
        t.blockedSignals = old.blockedSignals := by
    have eq := reap_task_signalView k pid q
    rw [found] at eq
    obtain ⟨old, was, eq⟩ := Option.map_eq_some_iff.mp eq.symm
    simp only [taskSignalView, Prod.mk.injEq] at eq
    exact ⟨old, was, eq.1.symm, eq.2.1.symm, eq.2.2.1.symm, eq.2.2.2.1.symm, eq.2.2.2.2.symm⟩
  have proc_back {q p} (found : (k.reapProcess pid).process? q = some p) :
      ∃ old, k.process? q = some old ∧
        p.sharedPending = old.sharedPending ∧ p.groupExit = old.groupExit ∧
        p.leaderExitStatus = old.leaderExitStatus := by
    simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase] at found
    split at found
    · contradiction
    · exact ⟨p, found, rfl, rfl, rfl⟩
  have wait_back {q : Tid} {e : SyscallEntry} {w : Wait} {t : Task}
      (found : (k.reapProcess pid).task? q = some t)
      (ph : t.phase = .blocked e w) : WaitBefore k q e w := by
    change (k.reapProcess pid).tasks[q]? = some t at found
    simp only [KernelData.reapProcess, Std.TreeMap.getElem?_map] at found
    obtain ⟨old, was, eq⟩ := Option.map_eq_some_iff.mp found
    cases hphase : old.phase with
    | user =>
      simp [hphase] at eq
      rw [← eq] at ph
      exact .inl ⟨old, was, by simpa [hphase] using ph⟩
    | parked ctx =>
      simp [hphase] at eq
      rw [← eq] at ph
      exact .inl ⟨old, was, by simpa [hphase] using ph⟩
    | syscall entry =>
      simp [hphase] at eq
      rw [← eq] at ph
      exact .inl ⟨old, was, by simpa [hphase] using ph⟩
    | blocked entry wait =>
      cases wait with
      | child target address usage =>
        cases target with
        | any =>
          simp [hphase] at eq
          rw [← eq] at ph
          exact .inl ⟨old, was, by simpa [hphase] using ph⟩
        | stalePid =>
          simp [hphase] at eq
          rw [← eq] at ph
          exact .inl ⟨old, was, by simpa [hphase] using ph⟩
        | pid wanted =>
          simp [hphase] at eq
          split at eq
          · rw [← eq] at ph
            have shape := Task.Phase.blocked.inj ph
            obtain ⟨entryEq, waitEq⟩ := shape
            cases entryEq
            cases waitEq
            exact .inr ⟨wanted, _, _, rfl, ⟨old, was, by simpa [hphase]⟩⟩
          · rw [← eq] at ph
            exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | futex wait =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | eventfdRead fd bits =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | eventfdWrite fd bits =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | timerfdRead fd bits =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | pipeRead fd bits n =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | pipeWrite fd bits n m =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | pipeReadv fd bufs n =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | pipeWritev fd bufs n m =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | socket wait =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | poll wait =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | epoll wait =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | driver wait =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | pause =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | sleep wait =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
      | mremap a b c d e =>
        simp [hphase] at eq
        rw [← eq] at ph
        exact .inl ⟨old, was, by simpa [hphase] using ph⟩
    | interrupted entry errno =>
      simp [hphase] at eq
      rw [← eq] at ph
      exact .inl ⟨old, was, by simpa [hphase] using ph⟩
    | trapped trap =>
      simp [hphase] at eq
      rw [← eq] at ph
      exact .inl ⟨old, was, by simpa [hphase] using ph⟩
    | starting ctx bits =>
      simp [hphase] at eq
      rw [← eq] at ph
      exact .inl ⟨old, was, by simpa [hphase] using ph⟩
    | exiting work =>
      simp [hphase] at eq
      rw [← eq] at ph
      exact .inl ⟨old, was, by simpa [hphase] using ph⟩
    | exec =>
      simp [hphase] at eq
      rw [← eq] at ph
      exact .inl ⟨old, was, by simpa [hphase] using ph⟩
  have proc_present {q : Tid} {t old : Task} (found : (k.reapProcess pid).task? q = some t)
      (proc : t.process = old.process) (ne : t.process ≠ pid) :
      ((k.reapProcess pid).process? t.process).isSome = (k.process? old.process).isSome := by
    rw [proc]
    simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase]
    split <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q t ne found i mem
    obtain ⟨old, was, _, _, pend, _, _⟩ := task_back found
    exact .inl ⟨old, was, pend ▸ mem⟩
  · intro q p ne found i mem
    obtain ⟨old, was, sh, _, _⟩ := proc_back found
    exact .inl ⟨old, was, sh ▸ mem⟩
  · intro q t ne found wk
    obtain ⟨old, was, _, _, _, wake, _⟩ := task_back found
    exact .inl ⟨old, was, wake ▸ wk⟩
  · intro q t old ne found was
    obtain ⟨old', was', proc, exit, pend, wake, blocked⟩ := task_back found
    rw [was] at was'; cases was'; exact blocked
  · rintro q e w ne ⟨t, found, ph⟩
    exact wait_back found ph
  · intro q st h present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase] at hp
    split at hp
    · contradiction
    · simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_erase]
      split
      · contradiction
      · simpa only [KernelData.process?, KernelData.reapProcess,
          Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, hp] using h
  · intro q t old found was
    obtain ⟨_, was', proc, _, _, _, _⟩ := task_back found
    rw [was] at was'; cases was'; exact proc
  · intro q t old found was h
    obtain ⟨old', was', proc, _, _, _, _⟩ := task_back found
    rw [was] at was'; cases was'
    exact proc_present found proc (by rw [proc]; exact noTask q old was) ▸ h
  · intro q t old found was h
    obtain ⟨old', was', _, exit, _, _, _⟩ := task_back found
    rw [was] at was'; cases was'
    rw [exit]
    exact h
  · intro r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q t found i mem
      obtain ⟨old, was, _, _, pend, _, _⟩ := task_back found
      exact r.pending q old was i (pend ▸ mem)
    · intro q t w found hw
      obtain ⟨old, was, _, exit, _, _, _⟩ := task_back found
      exact r.work q old w was (exit ▸ hw)
    · intro q p found i mem
      obtain ⟨old, was, sh, _, _⟩ := proc_back found
      exact r.shared q old was i (sh ▸ mem)
    · intro q p st found g
      obtain ⟨old, was, _, group, _⟩ := proc_back found
      exact r.group q old st was (group ▸ g)
    · intro q p st found g
      obtain ⟨old, was, _, _, leader⟩ := proc_back found
      exact r.leader q old st was (leader ▸ g)
  · intro q h
    obtain ⟨t, found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨old, was, _, _, _, _, _⟩ := task_back found
    simpa [was] using Option.isSome_of_eq_some found
  · intro q h
    obtain ⟨p, found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨old, was, _, _, _⟩ := proc_back found
    simpa [was] using Option.isSome_of_eq_some found


/-- `wait4`'s scan preserves the signal-step relation. -/
theorem doWait_sig {owner : Tid} {ctx last : Context} {target : WaitTarget}
    {status usage : BitVec 64} {nohang : Bool} {out : Outcome}
    (selected : ctx.kernel.current = some owner)
    (zombies : ZombiesGone ctx.kernel)
    (ran : (DoWait
      target status usage nohang).run ctx = .ok (out, last)) :
    SigStep owner ctx.kernel last.kernel := by
  cases Procs.WaitCall.scan ran with
  | unchanged value same =>
    rw [same]
    exact .refl _ _
  | parked parked =>
    obtain ⟨_, tid, task, entry, current, found, phase, kernel⟩ := Contracts.Attempt.block_run_frame parked
    have ownerEq : tid = owner := Option.some.inj (current.symm.trans selected)
    subst tid
    rw [kernel]
    exact SigStep.setOwner found _ rfl (fun _ mem => .inl mem)
      (fun _ _ h => by simp [Task.exitWork] at h) (fun h => by simp [Task.exitWork, phase] at h)
  | reaped value caller id group account current found parent zombie memory =>
    have first := reap_sig (owner := owner) (zombies id group found zombie)
    have second := SigStep.modifyProcess_view (owner := owner) (ctx.kernel.reapProcess id)
      caller.process (fun p => {p with reapedUsage := p.reapedUsage.add account})
      (fun p => by rfl)
    have tables : SigStep owner
        ((ctx.kernel.reapProcess id).modifyProcess caller.process
          (fun p => {p with reapedUsage := p.reapedUsage.add account})) last.kernel := by
      obtain ⟨tasks, processes⟩ := memory_tables memory
      exact .of_tables tasks processes
    exact first.trans (second.trans tables)

/-- Reaping and usage accounting preserve the range component independently of site facts. -/
theorem doWait_ranged
    (target : WaitTarget) (address usage : BitVec 64)
    {c mid : Context} {out : Outcome}
    (ready : Files.DeliveryReady c.kernel)
    (sockets : OnlyVsockSockets c.kernel)
    (ran : (DoWait
      target address usage false).run c = .ok (out, mid)) :
    Ranged c.kernel → Ranged mid.kernel := by
  intro ranged
  cases Procs.WaitCall.scan ran with
  | unchanged value same =>
    rw [same]
    exact ranged
  | parked parked =>
    obtain ⟨_, tid, task, entry, current, found, phase, kernel⟩ := Contracts.Attempt.block_run_frame parked
    rw [kernel]
    exact (SigStep.setOwner (owner := tid) found
      {task with phase := .blocked entry (.child target address usage)} rfl (fun _ mem => .inl mem)
      (fun _ _ h => by simp [Task.exitWork] at h)
      (fun h => by simp [Task.exitWork, phase] at h)).ranged ranged
  | reaped value caller id group account current found parent zombie memory =>
    have before : Ranged (c.kernel.reapProcess id) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q t got i mem
        have eq := reap_task_signalView c.kernel id q
        rw [got] at eq
        obtain ⟨old, was, view⟩ := Option.map_eq_some_iff.mp eq.symm
        simp only [taskSignalView, Prod.mk.injEq] at view
        exact ranged.pending q old was i (view.2.2.1.symm ▸ mem)
      · intro q t w got work
        have eq := reap_task_signalView c.kernel id q
        rw [got] at eq
        obtain ⟨old, was, view⟩ := Option.map_eq_some_iff.mp eq.symm
        simp only [taskSignalView, Prod.mk.injEq] at view
        exact ranged.work q old w was (view.2.1.symm ▸ work)
      · intro q p got i mem
        simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_erase] at got
        split at got
        · contradiction
        · exact ranged.shared q p got i mem
      · intro q p st got mem
        simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_erase] at got
        split at got
        · contradiction
        · exact ranged.group q p st got mem
      · intro q p st got mem
        simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_erase] at got
        split at got
        · contradiction
        · exact ranged.leader q p st got mem
    have after : Ranged ((c.kernel.reapProcess id).modifyProcess caller.process
        (fun p => {p with reapedUsage := p.reapedUsage.add account})) :=
      SigStep.modifyProcess_ranged _ _ _
        (fun p hp i mem => .inl mem)
        (fun p hp st g => .inl g)
        (fun p hp st g => .inl g) before
    obtain ⟨tasks, processes⟩ := memory_tables memory
    exact (SigStep.of_tables (owner := pid1) tasks processes).ranged after

/-- An operation that is a `SigStep` from every start kernel satisfying `G`. -/
def Guarded (owner : Tid) (G : KernelData → Prop) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next v}, G ctx.kernel → op.run ctx = .ok (v, next) → SigStep owner ctx.kernel next.kernel

namespace Guarded

theorem ret {owner : Tid} {G : KernelData → Prop} {α} (x : α) : Guarded owner G (pure x) := by
  rintro _ _ _ _ ⟨⟩; exact .refl _ _

theorem stop {owner : Tid} {G : KernelData → Prop} {α} (err : Stop) : Guarded owner G (throw err : SysM α) := by
  rintro _ _ _ _ ⟨⟩

/-- A prefix that keeps the context, then a guarded rest. -/
theorem bind_keep {owner : Tid} {G : KernelData → Prop} {α β : Type} {a : SysM α} {f : α → SysM β}
    (keeps : ∀ {ctx next v}, a.run ctx = .ok (v, next) → next = ctx)
    (rest : ∀ x, Guarded owner G (f x)) : Guarded owner G (a >>= f) := by
  intro ctx last value g ran
  obtain ⟨x, mid, left, right⟩ := Contracts.Attempt.run_bind_ok ran
  cases keeps left
  exact rest x g right

end Guarded

theorem throw_run {α : Type} {e : Stop} {ctx : Context} {x : α × Context}
    (ran : (throw e : SysM α).run ctx = .ok x) : False := by
  cases ran

/-- A prefix that fails or returns without changing the context. -/
macro "keeps_ctx" : tactic => `(tactic| (intro _ _ _ ran; repeat' first
  | exact (Contracts.Attempt.pure_run ran).2
  | exact (throw_run ran).elim
  | split at ran))

/-- `wait4`'s body from a kernel whose caller is `owner`. -/
theorem wait4_sig {owner : Tid} (raw : RawArguments) :
    Guarded owner (fun k => k.current = some owner ∧ ZombiesGone k) (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> first
    | with_reducible apply Guarded.ret
    | with_reducible apply Guarded.stop
    | exact fun g ran => doWait_sig g.1 g.2 ran
    | with_reducible refine Guarded.bind_keep (by keeps_ctx) (fun _ => ?_)
    | split

/-- `wait4` (61) by `owner`. -/
theorem handler_61_sig {owner : Tid} {k : KernelData} {raw : RawArguments} {answers cpu r}
    (selected : k.current = some owner) (zombies : ZombiesGone k)
    (ran : Syscalls.execute k 61 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  sig_dispatch (handler := fun a => growingStacks (Wait4.execute a)) rfl (fun body =>
    Contracts.Sink.growing_stacks_preserves (Wait4.execute raw)
      (fun s => s.tasks = k.tasks ∧ s.processes = k.processes ∧ s.current = k.current)
      (fun s => SigStep owner k s)
      (fun source _ next same run =>
        (SigStep.of_tables same.1 same.2.1).trans
          (wait4_sig raw ⟨same.2.2.trans selected, fun pid p found z q t got => by
            have f' : k.process? pid = some p := by
              simpa only [KernelData.process?, same.2.1] using found
            have g' : k.task? q = some t := by
              simpa only [KernelData.task?, same.1] using got
            exact zombies pid p f' z q t g'⟩ run))
      (fun k' _ _ _ _ _ old => by unfold StackGrowth.grow; split <;> exact old)
      ⟨rfl, rfl, rfl⟩ body) ran

end ProvableZdr.Gate.Proof.KfSigkill

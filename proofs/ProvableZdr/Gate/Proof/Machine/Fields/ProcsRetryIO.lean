import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryRelease
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorUpdates

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

/-- During a pipe or socket operation the resumed TID may borrow the CPU or
exit. Validate its tables with the original scheduler selection. -/
structure IOState (origin : KernelData) (tid : Tid) (child : Option Tid) (k : KernelData) : Prop where
  handler : HandlerState child {k with current := origin.current}
  current : ∀ id, k.current = some id → id = tid
  off : origin.current ≠ some tid
  sockets : OnlyVsockSockets k
  descriptors : KernelFrame.DescriptorOps origin k
  pipeKinds : ∀ fd, pipeAt k.openFiles fd = pipeAt origin.openFiles fd

abbrev Keeps (origin : KernelData) (tid : Tid) (child : Option Tid) {α : Type} (act : SysM α) :=
  Files.WriteActions.KernelKeeps (IOState origin tid child) act

theorem io_started {k : KernelData} {tid t e w child} (h : HandlerState child k)
    (sockets : OnlyVsockSockets k) (row : k.task? tid = some t) (blocked : t.phase = .blocked e w)
    (off : k.current ≠ some tid) : IOState k tid child (Resume.started k tid t e) := by
  refine ⟨⟨started_facts h.facts row blocked off, ⟨h.noKvm.files, h.noKvm.vms⟩,
    ⟨h.ready.root, ?_, h.ready.actions⟩, h.empty⟩, fun id sel => Option.some.inj sel.symm, off, sockets, ?_, fun _ => rfl⟩
  · change ((Resume.started k tid t e).task? pid1).map Task.process = _
    simp only [Resume.started, task?_setTask]
    split
    · subst tid; have init := h.ready.init; rw [row] at init; exact init
    · exact h.ready.init
  · let selected := {k with current := some tid}
    have same : KernelFrame.DescriptorOps k selected := .same h.noKvm
    exact same.setTask _ row (fun _ => by simp [Task.exitWork, blocked])

theorem io_record {origin k committed u : KernelData} {tid child wait entry out es}
    (h : IOState origin tid child k) (rec : Resume.Recorded wait entry k out committed)
    (live : ∀ value, out = .returns value → ∀ t, k.currentTask? = some t → t.exitWork = none)
    (released : (let final := {committed with current := Resume.restoredSelection origin committed out}
      final.releaseOpenFilesChecked (wait.releaseOrder final.openFileHeld)) = .ok (u, es)) :
    Facts u child ∧ VM.NoKvm u := by
  apply release_many (ran := released)
  · cases rec with
    | returns id t value cur row =>
      exact record_return h.handler.facts h.off (h.current id cur ▸ cur) (.returns id t value cur row)
        (live value rfl) (fun _ found => h.handler.facts.noExec_of_empty h.handler.empty found)
    | blocked => exact h.handler.facts
    | exits =>
      change Facts {k with current := origin.current.filter _} child
      cases sel : origin.current with
      | none => exact h.handler.facts.idle
      | some id =>
        simp only [Option.filter_some]
        split <;> first | exact h.handler.facts.idle | exact sel ▸ h.handler.facts
  · cases rec <;> exact ⟨h.handler.noKvm.files, h.handler.noKvm.vms⟩
  · cases rec <;> exact h.sockets

namespace IOState
variable {origin k : KernelData} {tid child}

theorem memory {u : KernelData} (h : IOState origin tid child k) (m : MemoryFrame k u) :
    IOState origin tid child u := by
  cases m with
  | update spaces backing time keys =>
    exact ⟨h.handler.memory (.update _ _ _ keys), h.current, h.off, h.sockets, h.descriptors.trans (.same h.descriptors.free), h.pipeKinds⟩

theorem socketPipes (h : IOState origin tid child k) (sockets : SocketTable) (pipes : Std.TreeMap PipeId LinuxUser.Pipe)
    (protocols : OnlyVsockSockets {k with sockets}) : IOState origin tid child {k with sockets, pipes} := by
  have old := h.handler.facts
  exact ⟨⟨⟨old.domain.of_domains (fun _ m => m) (fun _ m => m), old.tasks, old.groups,
    old.fork.of_tables rfl rfl rfl, old.parents.of_processes rfl, old.leaders.of_tables rfl,
    old.noNotification, old.initParent.of_processes rfl, old.waits.of_tasks rfl⟩,
    ⟨h.handler.noKvm.files, h.handler.noKvm.vms⟩, ⟨h.handler.ready.root, h.handler.ready.init,
      h.handler.ready.actions⟩, h.handler.empty⟩, h.current, h.off, protocols, h.descriptors.trans (.same h.descriptors.free), h.pipeKinds⟩

theorem epolls (h : IOState origin tid child k) (f : Epoll.State → Epoll.State) :
    IOState origin tid child {k with openFiles := k.openFiles.mapEpolls f} :=
  ⟨⟨epoll_facts h.handler.facts f, VM.noKvm_mapEpolls h.handler.noKvm f,
    ⟨h.handler.ready.root, h.handler.ready.init, h.handler.ready.actions⟩, h.handler.empty⟩,
    h.current, h.off, h.sockets, h.descriptors.epolls f, fun fd => (pipeAt_epolls _ _ fd).trans (h.pipeKinds fd)⟩

theorem block {ctx last : Context} {out reason} (h : IOState origin tid child ctx.kernel)
    (valid : ctx.kernel.taskWaitValid reason = true) (gate : GateWait reason)
    (ran : (Syscalls.block reason).run ctx = .ok (out, last)) : IOState origin tid child last.kernel := by
  obtain ⟨_, id, t, e, selected, hit, phase, kernel⟩ := Contracts.Attempt.block_run_frame ran
  obtain rfl := h.current id selected
  obtain ⟨_, facts, _⟩ := reblock h.handler.facts h.off selected valid gate ran
  rw [kernel] at facts ⊢
  refine ⟨⟨facts, ⟨h.handler.noKvm.files, h.handler.noKvm.vms⟩,
    ⟨h.handler.ready.root, ?_, h.handler.ready.actions⟩, h.handler.empty⟩,
    h.current, h.off, h.sockets, h.descriptors.setTask _ hit (fun _ => by simp [Task.exitWork, phase]), h.pipeKinds⟩
  change ((ctx.kernel.setTask id _).task? pid1).map Task.process = _
  rw [task?_setTask]
  split
  · subst id
    have init : (ctx.kernel.task? pid1).map Task.process = some .namespaceInit := h.handler.ready.init
    rw [hit] at init
    exact init
  · exact h.handler.ready.init
end IOState

namespace Keeps
variable {origin : KernelData} {tid child} {α β : Type}

theorem read {op : SysM α} (r : Reads op) : Keeps origin tid child op :=
  fun h ran => r ran ▸ h

theorem loop (items : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ a b, Keeps origin tid child (f a b)) : Keeps origin tid child (forIn items init f) := by
  induction items generalizing init with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x init)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range (r : Std.Legacy.Range) (init : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i b, Keeps origin tid child (f i b)) : Keeps origin tid child (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ init f each

theorem socketBlock (w : VsockWait) : Keeps origin tid child (block (.socket (.vsock w))) :=
  fun h ran => h.block (reason := .socket (.vsock w)) rfl trivial ran

end Keeps

macro "retry_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Keeps.read Walk.Reads.getState
  | with_reducible exact Keeps.read Walk.Reads.task
  | with_reducible exact Keeps.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine Keeps.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine Keeps.range _ _ _ (fun _ _ => ?_)
  | split)

theorem io_of_body {k : KernelData} {tid task entry wait answers cpu r child}
    (h : HandlerState child k) (sockets : OnlyVsockSockets k) (found : k.task? tid = some task)
    (blocked : task.phase = .blocked entry wait)
    (check : ∀ (g : KernelData) (body : SysM Outcome), g.taskWaitValid wait = true →
      Resume.ChosenBody tid task entry wait body → Keeps g tid child body)
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply of_trace h.facts h.noKvm h.ready sockets found blocked _ ran
  rintro g u prior free safe vsock row off execs trace
  cases trace with
  | @intro _ c mid out _ _ chosen source acted rec released =>
    have rows := (Bool.and_eq_true_iff.mp prior.tasks).2
    have validRow := List.all_eq_true.mp rows (tid,task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row)
    have valid : g.taskWaitValid wait = true := by
      simpa only [blocked] using (Bool.and_eq_true_iff.mp validRow).2
    have start := io_started ⟨prior, free, safe, execs ▸ h.empty⟩ vsock row blocked off
    have live : ∀ value, out = .returns value → ∀ t, mid.kernel.currentTask? = some t → t.exitWork = none := by
      rintro value rfl
      refine LinuxLemmas.ResumeCurrent.returns_live (prior.waits tid task entry wait row blocked) chosen.chosen ?_ acted
      intro t sel
      rw [source] at sel
      have : (Resume.started g tid task entry).currentTask? = some {task with phase := .syscall entry} := by
        unfold KernelData.currentTask?
        simp [Resume.started, task?_setTask]
      cases this.symm.trans sel
      rfl
    exact io_record (check g _ valid chosen (source ▸ start) acted) rec live released

end ProvableZdr.Gate.Proof.Procs.Retry

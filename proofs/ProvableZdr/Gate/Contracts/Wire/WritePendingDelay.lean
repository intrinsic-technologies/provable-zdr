import ProvableZdr.Gate.Contracts.Wire.WriteFirstInterval
import ProvableZdr.Gate.Contracts.Wire.WriteFirstReply
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup Contracts.Reply LinuxUser LinuxUserProofs

private theorem selected_of_saved {s : KernelState} {entry} (mi : MachineInv s)
    (held : SavedEntry s entry) (current : s.external.current = some pid1) :
    SelectedPending s.external pid1 entry := by
  obtain ⟨t,found,pending | ⟨wait,blocked⟩⟩ := held
  · exact ⟨current,t,found,pending⟩
  · obtain ⟨_,facts⟩ := mi.procs
    have valid := facts.tasks
    simp [KernelData.tasksValid,KernelData.currentTask?,current,found,blocked] at valid

private theorem run_excludes_selected {s u : KernelState} {i es entry}
    (inv : MachineInv s) (held : SavedEntry s entry) (run : Engine.step P s (.run i) = .next u es)
    (after : SelectedPending u.external pid1 entry) : False := by
  have stopped (prior : SelectedPending s.external pid1 entry) : False := by
    obtain ⟨cur,t,found,ph⟩ := prior
    rw [VM.engine_run_pending i cur found ph] at run
    contradiction
  rcases ChildKept.run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame inv.pid1.pid1Process inv.defaultActions run
    with kept | ⟨tid,mid,task,saved,cur,kept,_,update⟩
  · exact stopped (pending_before_frame kept after)
  by_cases same : tid = pid1
  · exact stopped (selected_of_saved inv held (same ▸ cur))
  rw [update] at after
  obtain ⟨cpu,new,found,pending⟩ := after
  rw [task?_setTask,ite_eq_right same] at found
  exact stopped (pending_before_frame kept ⟨cpu,new,found,pending⟩)

/-- Backwards through a still-saved interval, a selected pending endpoint
has received no earlier reply. Run, schedule, timer, reap, and network
decisions are discharged by the kernel and machine facts at the archived edge. -/
theorem pending_interval_first_reply_at {X : List Edge → KernelState → Prop} {h s w entry before issue delay}
    (inv : Invariant installed h s w) (span : EntryInterval h entry before issue delay)
    (selected : SelectedPending s.external pid1 entry)
    (archived : ∀ {pre : List Edge} {e : Edge} {tail}, h = pre ++ e :: tail → X pre e.before)
    (machine : ∀ {h s w}, Invariant installed h s w → X h s → MachineInv s)
    (reply : ∀ {h s w a u es}, Invariant installed h s w → X h s → MachineInv s →
      Engine.step P s (.reply a) = .next u es → ¬SelectedPending u.external pid1 entry)
    (resume : ∀ {h s w tid a u es}, Invariant installed h s w → X h s → MachineInv s →
      Engine.step P s (.resume tid a) = .next u es → SelectedPending u.external pid1 entry →
      s.external.current = some pid1) : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a := by
  have back {v mid z w} (path : DispatcherPath v mid z) {pre : List Edge}
      (whole : Invariant installed (pre ++ mid) z w) (pending : SelectedPending z.external pid1 entry)
      (saved : ∀ e ∈ mid, SavedEntry e.before entry) (history : h = pre ++ mid) :
      SelectedPending v.external pid1 entry ∧ ∀ e ∈ mid, ∀ a, e.decision ≠ .reply a := by
    induction path generalizing pre with
    | nil => exact ⟨pending,by simp⟩
    | @cons v d u es rest z run _ _ ih =>
      let e : Edge := ⟨v,d,u,es⟩
      obtain ⟨start,arch⟩ := whole.prefix pre.length e (by simp [e])
      have src : Invariant installed pre v start := by simpa [e] using arch
      have next : Invariant installed ((pre ++ [e]) ++ rest) z w := by simpa [e] using whole
      obtain ⟨after,later⟩ := ih next pending (fun x mem => saved x (List.mem_cons_of_mem _ mem)) (by simpa [e] using history)
      have facts := archived (e := e) (tail := rest) history
      have mi := machine src facts
      have held := saved e List.mem_cons_self
      have one : SelectedPending v.external pid1 entry ∧ ∀ a, d ≠ .reply a := by
        cases d with
        | reply a => exact (reply src facts mi run after).elim
        | run i => exact (run_excludes_selected mi held run after).elim
        | resume tid a =>
          have prior := selected_of_saved mi held (resume src facts mi run after)
          obtain ⟨cur,t,found,ph⟩ := prior
          rw [VM.engine_resume_pending tid a cur found ph] at run
          contradiction
        | schedule tid =>
          exact ⟨pending_before_frame (ChildKept.schedule (Files.DeliveryReady.of_process
            mi.pid1.pid1Process mi.defaultActions) run) after,fun _ => nofun⟩
        | network id event =>
          have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view run)
          have same := congrArg (fun x : KernelState => x.external.current) view
          exact ⟨selected_of_saved mi held (same.symm.trans after.1),fun _ => nofun⟩
        | trigger id a => rw [VM.engine_trigger_unarmed id a mi.timers.unarmed] at run; contradiction
        | externalPipeEnd _ => external_pipe_end
        | reapExternal pid =>
          have cur : u.external.current = v.external.current := by
            simp only [Engine.step] at run
            split at run <;> try contradiction
            split at run <;> try contradiction
            rename_i next got
            unfold KernelData.reapExternal at got
            simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
            obtain ⟨_,_,_,_,rfl⟩ := got
            cases run
            rfl
          exact ⟨selected_of_saved mi held (cur.symm.trans after.1),fun _ => nofun⟩
      refine ⟨one.1,fun x mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | rest
      · exact one.2
      · exact later _ rest
  have whole : Invariant installed (before ++ issue :: delay) s w := span.split ▸ inv
  exact (back (pre := before ++ [issue]) (last_segment (e := issue) whole.reached).2 (by simpa using whole)
    selected (fun e mem => (span.continuous e mem).1) (by simpa using span.split)).2

/-- Backwards through a still-saved interval, a selected pending endpoint
has received no earlier reply. Run, schedule, timer, reap, and network
decisions are discharged by the kernel and machine facts at the archived edge. -/
theorem pending_interval_first_reply {h s w entry before issue delay}
    (inv : Invariant installed h s w) (span : EntryInterval h entry before issue delay)
    (selected : SelectedPending s.external pid1 entry)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (reply : ∀ {h s w a u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s (.reply a) = .next u es → ¬SelectedPending u.external pid1 entry)
    (resume : ∀ {h s w tid a u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s (.resume tid a) = .next u es → SelectedPending u.external pid1 entry →
      s.external.current = some pid1) : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a := by
  exact pending_interval_first_reply_at (X := fun _ _ => True) inv span selected (fun _ => trivial)
    (fun inv _ => machine inv) (fun inv _ mi => reply inv mi) (fun inv _ mi => resume inv mi)

end ProvableZdr.Gate.Contracts.Wire

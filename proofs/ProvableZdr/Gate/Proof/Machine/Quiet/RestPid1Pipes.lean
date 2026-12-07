import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Clock
import ProvableZdr.Gate.Proof.Machine.Cut.Interval
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Kpc
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.LedgerCalls
import ProvableZdr.Gate.Proof.Files.SignalDequeue
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # PID 1 reaches the cleanup PCs with no pipe

`cleanup_arrival_noPipes`: after a deadline overflow, an edge that brings PID 1 (current) to
`gate_stop` (`0x400083`) or to a truncating open's call (`0x4008c9`, `0x400900`) from elsewhere
ends with PID 1 holding no pipe end. This is the last conjunct of `quietSessionRest_uncovered`.

* PID 1 current at a gate PC is selected (`CurrentKernelPc`, census form `kernelPc_step_of`).
* An instruction of PID 1 into those PCs: `CleanupEntryNoPipes` (the overflow
  cleanup closed the six pipe slots before the request returned). An instruction keeps PID 1's
  descriptor table.
* Any other edge: PID 1's visible context at the PC was already there (`idle_visible_before`). It
  was left by PID 1's last instruction (`Cut.carry_visible`). There PID 1 had no pipe: the source's
  `OverflowCleanup` (at the PCs, or after a truncation attempt) or `CleanupEntryNoPipes`. No later
  edge completes a call of PID 1, so none is the overflow (`visible_peer`), and every later edge
  keeps PID 1's table: a run, a schedule and a network event always do; a reply or a resume that
  completes no call of PID 1 does by `Pid1FdsFrame`.

The truncation premise of the residue's conjunct is used only on the instruction case. The PID-1
run census is a premise (`census`), never `Pid1Phase.run_census`. -/

namespace ProvableZdr.Gate.Proof.QuietPid1
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup

/-- The cleanup PCs of `OverflowCleanup`. -/
abbrev CleanupPCs : List Nat := ReleasePC.cleanup :: ReleasePC.truncateOpens

/-- After a deadline overflow, with no truncation attempted yet, an
instruction of PID 1 from outside the cleanup PCs to `gate_stop` (`0x400083`) or to a truncating
open's call (`0x4008c9`, `0x400900`) starts from a state with no pipe end: the overflow cleanup
(`Request::cleanup`, again in `gate_cleanup`) closed the six pipe slots before the request
returned. -/
def CleanupEntryNoPipes : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → OverflowSeen h →
    (monAt installed h).truncateAttempted = false → s.RIP.toNat ∉ CleanupPCs →
    Control.selected u → u.RIP.toNat ∈ CleanupPCs → NoGatePipes s

/-! ## PID 1's descriptor table across one edge -/

/-- PID 1 stays free of pipes across a step that keeps its descriptor table (a copy of 1b's
`QuietRest.noGatePipes_of_fdsEq`). -/
theorem noGatePipes_of_fdsEq {s u : KernelState} (mi : MachineInv s)
    (eq : ForkHistory.Pid1FdsEq s.external u.external) (empty : NoGatePipes s) : NoGatePipes u := by
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨init, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨_, _, ⟨tbl, tableOf⟩, _⟩ :=
    KernelFrame.task_resources facts.tasks initFound (by simp [Task.holdsResources, initAlive])
  intro fd f' held pipe target
  obtain ⟨f, old, _, kept⟩ := eq.descriptor_back initFound tableOf held
  rcases kept with same | ⟨a, b, late, _⟩ | ⟨a, b, late, _⟩ | ⟨a, b, late, _⟩
  · exact empty fd f old pipe (same.symm.trans target)
  all_goals
    rw [target] at late
    cases late

/-- A run keeps PID 1 free of pipes. -/
theorem noGatePipes_run {s u es i} (mi : MachineInv s) (step : Engine.step P s (.run i) = .next u es)
    (empty : NoGatePipes s) : NoGatePipes u :=
  noGatePipes_of_fdsEq mi (ForkHistory.Pid1FdsEq.TablesOpenEq.run mi step).toPid1FdsEq empty

/-- An edge from a visible PID-1 context keeps PID 1 free of pipes. PID 1 has neither a pending nor
a blocked call, so a reply or a resume completes none of its calls (`Pid1FdsFrame`). -/
private theorem noGatePipes_visible_at {s d u es ctx}
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (keep : ((∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a) →
      Sub.Pid1OpenSites.NoPid1FdCompletion d s → ForkHistory.Pid1FdsEq s.external u.external)
    (shown : Control.scrubContext s = some ctx) (empty : NoGatePipes s) : NoGatePipes u := by
  obtain ⟨_, facts⟩ := mi.procs
  have none : Sub.Pid1OpenSites.NoPid1FdCompletion d s := by
    intro answers call _ pending
    exfalso
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    simp [Control.scrubContext, found, phase, bind, Option.bind] at shown
  cases d with
  | run inputs => exact noGatePipes_run mi step empty
  | schedule tid =>
    exact noGatePipes_of_fdsEq mi (ForkHistory.Pid1FdsEq.TablesOpenEq.schedule
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).toPid1FdsEq empty
  | network id event =>
    exact noGatePipes_of_fdsEq mi (ForkHistory.Pid1FdsEq.pid1FdsEq_network step) empty
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction
  | reply answers =>
    exact noGatePipes_of_fdsEq mi (keep (.inl ⟨answers, rfl⟩) none) empty
  | resume tid answers =>
    exact noGatePipes_of_fdsEq mi (keep (.inr ⟨tid, answers, rfl⟩) none) empty

theorem noGatePipes_visible_of_history {h s w d u es ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (shown : Control.scrubContext s = some ctx) (empty : NoGatePipes s) : NoGatePipes u :=
  noGatePipes_visible_at src.machine step (KernelFrame.pid1Fds_frame_at inv src.machine
    (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv src.prefixMachine) step) shown empty

/-! ## The overflow history -/

theorem overflowSeen_nil : ¬ OverflowSeen [] := fun ⟨_, mem, _⟩ => List.not_mem_nil mem

/-- An overflow seen after one more edge that is no overflow was seen before it. -/
theorem overflowSeen_init {g : List Edge} {x : Edge} (seen : OverflowSeen (g ++ [x]))
    (not : ¬ DeadlineOverflow x) : OverflowSeen g := by
  obtain ⟨e, mem, over⟩ := seen
  rcases List.mem_append.mp mem with old | last
  · exact ⟨e, old, over⟩
  · rw [List.mem_singleton.mp last] at over
    exact (not over).elim

/-- An edge from a visible PID-1 context is no overflow: it completes no call of PID 1. -/
theorem not_overflow_visible {x : Edge} {ctx} (shown : Control.scrubContext x.before = some ctx) :
    ¬ DeadlineOverflow x := fun ⟨c, _, call, who, _⟩ => Cut.visible_peer shown c call who

/-- A run is no overflow: it completes no call. -/
theorem not_overflow_run {x : Edge} {i} (run : x.decision = .run i) : ¬ DeadlineOverflow x := by
  rintro ⟨c, _, call, _⟩
  rcases Contracts.Attempt.call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
  · rw [run] at dec; cases dec
  · rw [run] at dec; cases dec

/-! ## The arrival -/

/-- No PC in `CleanupPCs` is a `SYSCALL` return. -/
theorem cleanupPCs_away : syscallPCs.all (fun p => !CleanupPCs.contains (BitVec.add p 2).toNat) = true := by
  decide +kernel

theorem away_of_cleanup {ctx : ThreadContext} (pc : ctx.RIP.toNat ∈ CleanupPCs) :
    ∀ p ∈ syscallPCs, ctx.RIP ≠ BitVec.add p 2 := by
  intro p mem eq
  have row := List.all_eq_true.mp cleanupPCs_away p mem
  rw [← eq] at row
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at row
  exact row pc

/-- The kernel's `SYSCALL` entry is no cleanup PC. -/
theorem syscallEntry_not_cleanup : Machine.syscallEntry.toNat ∉ CleanupPCs := by decide

/-- PID 1 had no pipe at its last instruction into a visible context at a cleanup PC. -/
theorem noPipes_at_last (census : Pid1Phase.Pid1RunCensus) (entry : CleanupEntryNoPipes)
    {g' : List Edge} {x : Edge} {w' ctx}
    (inv : Invariant installed (g' ++ [x]) x.after w') (src : SourceFacts (g' ++ [x]) x.after)
    (shown : Control.scrubContext x.after = some ctx) (pc : ctx.RIP.toNat ∈ CleanupPCs)
    (ran : parentInstruction x ≠ none) (seen : OverflowSeen (g' ++ [x])) : NoGatePipes x.after := by
  obtain ⟨p, record⟩ := Option.ne_none_iff_exists'.mp ran
  obtain ⟨i, run, sel, _⟩ := parentInstruction_source record
  obtain ⟨v, arch⟩ := inv.prefix g'.length x (by simp)
  have inv0 : Invariant installed g' x.before v := by simpa using arch
  have src0 : SourceFacts g' x.before := source_split src (tail := []) rfl
  have step : Engine.step P x.before (.run i) = .next x.after x.events := by
    have got := (last_segment (pre := g') (post := []) (e := x) (by simpa using inv.reached)).1
    rwa [run] at got
  have seen0 := overflowSeen_init seen (not_overflow_run run)
  refine noGatePipes_run src0.machine step ?_
  have cleanup := (inv0.endpoint.overflow seen0).2.2
  by_cases at0 : x.before.RIP.toNat ∈ CleanupPCs
  · exact cleanup (.inl ⟨sel.1, at0⟩)
  · cases tried : (monAt installed g').truncateAttempted with
    | true => exact cleanup (.inr tried)
    | false =>
      cases census inv0 src0.machine sel step with
      | ordinary row _ =>
        have selT : Control.selected x.after := ⟨row.current.trans sel.1, row.task ▸ sel.2⟩
        obtain rfl := Option.some.inj ((Control.activeContext selT.1 selT.2).symm.trans shown)
        exact entry inv0 src0 sel step seen0 tried at0 selT pc
      | syscall task entry' found phase _ =>
        simp [Control.scrubContext, found, phase, bind, Option.bind] at shown

/-- Conjunct 4 of `quietSessionRest_uncovered`: after an overflow, PID 1 brought (current) to a
cleanup PC from elsewhere holds no pipe end. `kpc` is `current_kernel_pc_of census (fun inv' =>
reached_machineInv inv') invariant`. -/
theorem cleanup_arrival_noPipes_of_history (census : Pid1Phase.Pid1RunCensus)
    (entry : CleanupEntryNoPipes) {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (kpc : CurrentKernelPc s) (step : Engine.step P s d = .next u es) :
    OverflowSeen h → (monAt installed h).truncateAttempted = false →
      u.external.current = some pid1 →
      u.RIP.toNat ∈ ReleasePC.cleanup :: ReleasePC.truncateOpens →
      ¬(s.external.current = some pid1 ∧
        s.RIP.toNat ∈ ReleasePC.cleanup :: ReleasePC.truncateOpens) → NoGatePipes u := by
  intro seen tried cur pc away
  have mi := src.machine
  have sel : Control.selected u := by
    rcases kernelPc_step_of census inv mi kpc step cur with sel | ⟨_, _, _, _, rip⟩
    · exact sel
    · rw [rip] at pc
      exact (syscallEntry_not_cleanup pc).elim
  have shownU : Control.scrubContext u = some (ThreadContext.capture u) :=
    Control.activeContext sel.1 sel.2
  cases pi : parentInstruction ⟨s, d, u, es⟩ with
  | some p =>
    obtain ⟨i, run, selS, _⟩ := parentInstruction_source pi
    change d = .run i at run
    subst run
    have off : s.RIP.toNat ∉ CleanupPCs := fun at0 => away ⟨selS.1, at0⟩
    exact noGatePipes_run mi step (entry inv src selS step seen tried off sel pc)
  | none =>
    have far := away_of_cleanup (ctx := ThreadContext.capture u) pc
    have shownS := Cut.idle_visible_before inv mi step pi far shownU
    have machines : ∀ e ∈ h, MachineInv e.before := by
      intro e mem
      obtain ⟨pre, post, split⟩ := List.append_of_mem mem
      exact (src.past split).1.1
    have carried := Cut.carry_visible (ctx := ThreadContext.capture u)
      (Q := fun g t => SourceFacts g t → OverflowSeen g → NoGatePipes t) far
      (fun {g t w'} inv' _ sc last src' seen' => by
        rcases last with rfl | ⟨g', x, rfl, rfl, ran⟩
        · exact (overflowSeen_nil seen').elim
        · exact noPipes_at_last census entry inv' src' sc pc ran seen')
      (fun {g x w'} inv' _ step' _ sc old src' seen' => by
        have before := source_split src' (tail := []) rfl
        exact noGatePipes_visible_of_history inv' before step' sc
          (old before (overflowSeen_init seen' (not_overflow_visible sc))))
      inv machines mi shownS
    exact noGatePipes_visible_of_history inv src step shownS (carried src seen)

end ProvableZdr.Gate.Proof.QuietPid1

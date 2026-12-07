import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Census.Rows.F400083
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The terminal pause is absorbing

Once PID 1 has been at the pause loop (`Control.AtPause`), it runs nothing else:
`Absorbed s` says PID 1's live and parked contexts are in the loop
`0x4000a9: mov eax,34; 0x4000ae: syscall; 0x4000b0: jmp 0x4000a9`, and every call entry it
holds returns to `0x4000b0`, so it is the loop's `pause` (34).

* `Absorbed.of_atPause`: an `AtPause` state is absorbed.
* `Absorbed.step`: one accepted decision keeps it. A decision that is not a PID-1 instruction is a
  `Coverage.CtxFrame` (`Pid1Phase.schedule/reply/resume/run_other`, and the network frame), whose
  resumed contexts are the live, a parked, or a carried entry's completion. A PID-1 instruction is
  one of the census rows `Census.F400083.step4000a9/ae/b0`.
* `pause_absorbed`: the history form, from `MachineInv` on the archive's sources.
* `read_site_unpaused_at` / `read_site_unpaused_of`: a completed PID-1 `read` (0) has a saved entry
  returning to a wrapper row with number 0, so no earlier source was at the pause. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- After the terminal pause: PID 1's live and parked contexts are in the pause loop and every
call entry it holds returns to `0x4000b0`. -/
structure Absorbed (s : KernelState) : Prop where
  live : Control.selected s → s.RIP.toNat ∈ ReleasePC.pauseLoop
  parked : ∀ task ctx, s.external.task? pid1 = some task → task.phase = .parked ctx →
    ctx.RIP.toNat ∈ ReleasePC.pauseLoop
  entry : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    entry.returnPoint.rip = 0x4000b0

/-- From the first pause onwards, PID 1 is absorbed. -/
def PauseAbsorbed (h : List Edge) (s : KernelState) : Prop :=
  (∃ e ∈ h, Control.AtPause e.before) → Absorbed s

/-- The fact consumed by `readSuccessor_machine` and `MachineControl.scrub.terminal`. -/
def ReadSiteUnpaused : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
    ∀ e ∈ h, ¬ Control.AtPause e.before

namespace PauseAbsorbed

private theorem not_carries_parked {ctx : Machine.ThreadContext} {entry : SyscallEntry} :
    ¬ Coverage.Carries (.parked ctx) entry := by
  rintro (h | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h

private theorem not_carries_user {entry : SyscallEntry} : ¬ Coverage.Carries .user entry := by
  rintro (h | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h

private theorem user_phase {s : KernelState} (sel : Control.selected s) {task : Task}
    (found : s.external.task? pid1 = some task) : task.phase = .user := by
  have user := sel.2
  rw [found] at user
  have isUser : task.phase.isUser = true := by simpa using user
  cases phase : task.phase <;> first | rfl | (rw [phase] at isUser; simp [Task.Phase.isUser] at isUser)

private theorem ret_in_loop : (0x4000b0 : BitVec 64).toNat ∈ ReleasePC.pauseLoop := by decide

private theorem pc_cases {pc : BitVec 64} (mem : pc.toNat ∈ ReleasePC.pauseLoop) :
    pc = 0x4000a9 ∨ pc = 0x4000ae ∨ pc = 0x4000b0 := by
  simp only [ReleasePC.pauseLoop, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h))
  · exact .inr (.inl (BitVec.eq_of_toNat_eq (by simpa using h)))
  · exact .inr (.inr (BitVec.eq_of_toNat_eq (by simpa using h)))

end PauseAbsorbed

open PauseAbsorbed in
/-- An `AtPause` state is absorbed: its one saved context is in the loop and it holds no entry. -/
theorem Absorbed.of_atPause {s : KernelState} (paused : Control.AtPause s) : Absorbed s := by
  obtain ⟨ctx, found, loop⟩ := paused
  unfold Control.scrubContext at found
  cases ht : s.external.task? pid1 with
  | none => simp [ht, bind, Option.bind] at found
  | some t =>
    cases hp : t.phase with
    | user =>
      have cur : s.external.current = some pid1 := by
        cases hc : s.external.current == some pid1 <;>
          simp_all [bind, Option.bind, guard, failure, Alternative.failure, pure]
      have eq : Machine.ThreadContext.capture s = ctx := by
        simp_all [bind, Option.bind, guard, pure]
      refine ⟨fun _ => ?_, fun task c' found' phase => ?_, fun task e found' carries => ?_⟩
      · rw [← eq] at loop; exact loop
      · rw [ht] at found'; cases Option.some.inj found'; rw [hp] at phase; cases phase
      · rw [ht] at found'; cases Option.some.inj found'; rw [hp] at carries
        exact (not_carries_user carries).elim
    | parked c =>
      have eq : c = ctx := by simpa [ht, hp, bind, Option.bind, pure] using found
      subst eq
      refine ⟨fun sel => ?_, fun task c' found' phase => ?_, fun task e found' carries => ?_⟩
      · have := user_phase sel ht; rw [hp] at this; cases this
      · rw [ht] at found'; cases Option.some.inj found'; rw [hp] at phase; cases phase; exact loop
      · rw [ht] at found'; cases Option.some.inj found'; rw [hp] at carries
        exact (not_carries_parked carries).elim
    | _ => simp [ht, hp, bind, Option.bind] at found

open PauseAbsorbed in
/-- A decision that is not a PID-1 instruction keeps `Absorbed`. -/
theorem Absorbed.of_frame {s u : KernelState} (old : Absorbed s) (frame : Coverage.CtxFrame s u) :
    Absorbed u := by
  refine ⟨fun sel => ?_, fun task ctx found phase => ?_, fun task entry found carries => ?_⟩
  · obtain ⟨ctx, src, rip, _⟩ := frame.live sel
    rw [rip]
    rcases src with ⟨sels, rfl⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩
    · exact old.live sels
    · exact old.parked task ctx found phase
    · change entry.returnPoint.rip.toNat ∈ _
      rw [old.entry task entry found carries]
      exact ret_in_loop
  · obtain ⟨prev, was, kept | ⟨sels, parked⟩⟩ := frame.task task found
    · rw [phase] at kept
      rcases kept with same | ⟨entry, v, carries, rfl⟩
      · exact old.parked prev ctx was same
      · change entry.returnPoint.rip.toNat ∈ _
        rw [old.entry prev entry was carries]
        exact ret_in_loop
    · rw [phase] at parked
      cases parked
      exact old.live sels
  · obtain ⟨prev, was, kept | ⟨_, parked⟩⟩ := frame.task task found
    · exact old.entry prev entry was (carries.of_kept kept)
    · rw [parked] at carries
      exact (not_carries_parked carries).elim

/-- Copy of `Census.scrubContext_network`'s view facts, with the processor. -/
private theorem network_frame {s u : KernelState} {id ev es}
    (step : Engine.step P s (.network id ev) = .next u es) : Coverage.CtxFrame s u := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
  have tasks : u.external.task? pid1 = s.external.task? pid1 := by
    have h := congrArg (fun z : KernelState => z.external.tasks.get? pid1) view
    simpa [EngineProjection.withoutNetworkObjects, KernelData.task?] using h
  have cur : u.external.current = s.external.current := by
    have h := congrArg (fun z : KernelState => z.external.current) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have cap : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
    have h := congrArg Machine.ThreadContext.capture view
    simpa [EngineProjection.withoutNetworkObjects] using h
  exact Coverage.CtxFrame.of_same tasks cur cap

open PauseAbsorbed in
/-- PID 1's instruction in the loop stays in the loop, or saves the `pause` entry at `0x4000ae`. -/
private theorem run_selected {h s w u es i} (inv : Invariant installed h s w) (old : Absorbed s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es) : Absorbed u := by
  have stays : ∀ {next : BitVec 64}, Pid1Phase.RunRow s u → u.RIP = next →
      next.toNat ∈ ReleasePC.pauseLoop → Absorbed u := by
    intro next row rip mem
    obtain ⟨task, found⟩ : ∃ task, s.external.task? pid1 = some task := by
      have user := sel.2
      cases ht : s.external.task? pid1 with
      | none => rw [ht] at user; simp at user
      | some t => exact ⟨t, rfl⟩
    have user := user_phase sel found
    refine ⟨fun _ => rip ▸ mem, fun task' ctx found' phase => ?_, fun task' e found' carries => ?_⟩
    · rw [row.task, found] at found'; cases Option.some.inj found'; rw [user] at phase; cases phase
    · rw [row.task, found] at found'; cases Option.some.inj found'; rw [user] at carries
      exact (not_carries_user carries).elim
  rcases pc_cases (old.live sel) with pc | pc | pc
  · obtain ⟨row, _, rip, _⟩ := Census.F400083.step4000a9 inv sel pc step
    exact stays row rip (by decide)
  · obtain ⟨task, entry, found, phase, issued, _⟩ := Census.F400083.step4000ae inv sel pc step
    refine ⟨fun selu => ?_, fun task' ctx found' phase' => ?_, fun task' e found' carries => ?_⟩
    · have := user_phase selu found; rw [phase] at this; cases this
    · rw [found] at found'; cases Option.some.inj found'; rw [phase] at phase'; cases phase'
    · rw [found] at found'; cases Option.some.inj found'; rw [phase] at carries
      rcases carries with same | ⟨_, h⟩ | ⟨_, h⟩
      · cases same; rw [issued.ret, pc]; decide
      · cases h
      · cases h
  · obtain ⟨row, _, _, _, _, _, rip⟩ := Census.F400083.step4000b0 inv sel pc step
    rcases rip with rip | ⟨f, none, _⟩
    · exact stays row rip (by decide)
    · cases none

private theorem reapExternal_rejected' {s u es pid} (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) : False := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

/-- One accepted decision keeps `Absorbed`. -/
theorem Absorbed.step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : Absorbed s) (step : Engine.step P s d = .next u es) : Absorbed u := by
  cases d with
  | run i =>
    by_cases sel : Control.selected s
    · exact run_selected inv old sel step
    · exact old.of_frame (Pid1Phase.run_other inv mi sel step)
  | schedule tid => exact old.of_frame (Pid1Phase.schedule inv mi step)
  | reply answers => exact old.of_frame (Pid1Phase.reply inv mi step)
  | resume tid answers => exact old.of_frame (Pid1Phase.resume inv mi step)
  | network id ev => exact old.of_frame (network_frame step)
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (reapExternal_rejected' mi step).elim

/-- Copy of `KernelPc.reached_snoc` (private there). -/
private theorem reached_snoc {g : List Edge} {x : Edge} {t : KernelState}
    (r : Reached installed (g ++ [x]) t) :
    Engine.step P x.before x.decision = .next x.after x.events ∧ x.after = t := by
  generalize hg : g ++ [x] = g2 at r
  cases r with
  | boot _ _ => simp at hg
  | snoc _ step =>
    obtain ⟨_, he⟩ := List.append_inj' hg rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    exact ⟨step, rfl⟩

/-- From the first pause onwards PID 1 is absorbed, given `MachineInv` on the archive's sources
(`SourceFacts.prefixMachine`). -/
theorem pause_absorbed {h s w} (pmi : ∀ e ∈ h, MachineInv e.before)
    (inv : Invariant installed h s w) : PauseAbsorbed h s := by
  suffices all : ∀ n {h s w}, h.length = n → (∀ e ∈ h, MachineInv e.before) →
      Invariant installed h s w → PauseAbsorbed h s from all _ rfl pmi inv
  intro n
  induction n with
  | zero =>
    intro h s w len _ _ ⟨e, mem, _⟩
    obtain rfl := List.eq_nil_of_length_eq_zero len
    simp at mem
  | succ n ih =>
    intro h s w len pmi inv paused
    have ne : h ≠ [] := by rintro rfl; simp at len
    obtain ⟨g, x, rfl⟩ : ∃ g x, h = g ++ [x] :=
      ⟨h.dropLast, h.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    obtain ⟨w0, i0⟩ := inv.prefix g.length x (by simp)
    rw [List.take_left' rfl] at i0
    obtain ⟨step, rfl⟩ := reached_snoc inv.reached
    have before : Absorbed x.before := by
      obtain ⟨e, mem, at_⟩ := paused
      rcases List.mem_append.mp mem with was | last
      · exact ih (by simpa using len) (fun e m => pmi e (List.mem_append_left _ m)) i0 ⟨e, was, at_⟩
      · obtain rfl := List.mem_singleton.mp last
        exact .of_atPause at_
    exact before.step i0 (pmi x (List.mem_append_right _ (List.mem_singleton_self x))) step

namespace PauseAbsorbed

/-- No wrapper row other than `pause`'s returns to `0x4000b0`, and none of them has number 0. -/
private theorem pause_row :
    syscallPCs.all (fun pc => BitVec.add pc 2 != 0x4000b0 ||
      !(Coverage.syscallRows.contains (pc.toNat, 0))) = true := by decide +kernel

/-- A saved entry returning to `0x4000b0` is not a `read`. -/
theorem entry_not_read {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (ret : entry.returnPoint.rip = 0x4000b0) :
    (Engine.syscallNumber entry.context).toNat ≠ 0 := by
  intro zero
  obtain ⟨pc, ret', regs, _⟩ := measured
  have row := regs.row
  rw [zero] at row
  have check := List.all_eq_true.mp pause_row pc regs.site
  rw [← ret', ret] at check
  simp only [bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at check
  have : Coverage.syscallRows.contains (pc.toNat, 0) = true := List.elem_eq_true_of_mem row
  rw [this] at check
  contradiction

/-- Copy of `pid1_call_entry` (`Contracts/Launch/WaitCallRegisters.lean`, not in the build). -/
private theorem call_entry {e : Edge} {c : Call} (observed : e.call = some c) (who : c.tid = pid1) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧
      (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) ∧
      c.nr = (Engine.syscallNumber entry.context).toNat := by
  obtain ⟨s, d, u, es⟩ := e
  cases d <;> try contradiction
  case reply answers =>
    cases cur : s.external.current with
    | none => simp [Edge.call, cur] at observed
    | some tid =>
      cases found : s.external.pendingSyscall? tid with
      | none => simp [Edge.call, cur, found] at observed
      | some ref =>
        simp [Edge.call, cur, found] at observed
        subst c
        change tid = pid1 at who
        subst tid
        obtain ⟨_, task, phase⟩ := pendingSyscall_lookup ref
        exact ⟨ref.task, ref.entry, task, .inl phase, rfl⟩
  case resume tid answers =>
    cases found : s.external.task? tid with
    | none => simp [Edge.call, found] at observed
    | some t =>
      cases ph : t.phase <;> simp [Edge.call, found, ph] at observed
      subst c
      change tid = pid1 at who
      subst tid
      exact ⟨t, _, found, .inr ⟨_, ph⟩, rfl⟩

end PauseAbsorbed

/-- A completed PID-1 `read` follows no pause, given `MachineInv` on the archive's sources. -/
theorem read_site_unpaused_at {h s w d u es c} (pmi : ∀ e ∈ h, MachineInv e.before)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 0) :
    ∀ e ∈ h, ¬ Control.AtPause e.before := by
  intro e mem paused
  have absorbed := pause_absorbed pmi inv ⟨e, mem, paused⟩
  obtain ⟨task, entry, found, phase, number⟩ := PauseAbsorbed.call_entry call who
  have measured : Coverage.MeasuredEntry entry := by
    rcases phase with pending | ⟨wait, blocked⟩
    · exact mi.pid1Ctx.pending found pending
    · exact mi.pid1Ctx.blocked found blocked
  have carries : Coverage.Carries task.phase entry := by
    rcases phase with pending | ⟨wait, blocked⟩
    · exact .inl pending
    · exact .inr (.inl ⟨wait, blocked⟩)
  exact PauseAbsorbed.entry_not_read measured (absorbed.entry task entry found carries)
    (number ▸ nr)

/-- `ReadSiteUnpaused`, from the archive's `MachineInv` (`fun inv => inv.sourceFacts.prefixMachine`
in `Machine/Invariant.lean`, or the joint induction's `SourceFacts`). -/
theorem read_site_unpaused_of
    (pmi : ∀ {h s w}, Invariant installed h s w → ∀ e ∈ h, MachineInv e.before) :
    ReadSiteUnpaused :=
  fun inv mi _ _ call who nr => read_site_unpaused_at (pmi inv) inv mi call who nr

end ProvableZdr.Gate.Proof

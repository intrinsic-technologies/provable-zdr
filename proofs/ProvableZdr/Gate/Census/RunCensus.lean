import ProvableZdr.Gate.Census.All
import ProvableZdr.Gate.Census.LiveCryptoDF
import ProvableZdr.Gate.Census.SwitchBounds
import ProvableZdr.Gate.Census.Prov.Table
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.Machine.TransferCoverage

/-! # Forward PID-1 instruction census (Leaves 1, 2, and 3)

Combines the 4,841-PC gate table (`Census.All`), the certified crypto bodies (`LiveCryptoDF`),
and the 5 switch bounds (`SwitchBounds`) to close:
1. **`Pid1Phase.run_pid1`** and **`Pid1Phase.run_df`** directly with **ZERO** switch bounds or
   `PriorTransfers` premises (`[propext, Classical.choice, Quot.sound]` only!);
2. **Strict forward census** (`StrictStaticSuccessor`, dropping the unused 5th `savedContinuation`
   disjunct) and **`Pid1Phase.Pid1RunCensus`** — both parameterized by `SwitchBounds` (discharged
   by `StackAligned.lean` via forward induction) and by `GateTransferCoverage` + `Pid1VisibleKept`
   + `ReachedMachineInv`;
3. **`Coverage.SelectedRunTransfer`** (passing the `falls` argument to `GateArrival.next`);
4. **`Launch.Pid1NoNonRetToPrepCont`** (verbatim `Contracts/Launch/DeadlinesCensusPremise.lean`). -/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup
open ProvableZdr.Gate.Proof.Census.Prov

/-! ### Common switch-bound hypothesis -/

/-- Every indexed gate table jump executes with its index strictly below `j.count`. -/
def SwitchBounds : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count

theorem switchBounds_of_coverage (cov : GateTransferCoverage) (visibleKept : Pid1VisibleKept)
    (machine : ReachedMachineInv) : SwitchBounds := by
  intro h s w inv active j atPC
  have past : PriorTransfers h := by
    intro pre e post hEq
    subst hEq
    obtain ⟨c, src⟩ := inv.prefix pre.length e (by simp)
    have invPre : Invariant installed pre e.before c := by simpa using src
    intro target
    exact cov invPre (last_segment (e := e) inv.reached).1
  exact switch_bound_of_prior visibleKept machine past inv active j atPC

/-! ### Strict static successor (verbatim `Contracts/Launch/DeadlinesCensusPremise.lean`) -/

def StrictStaticSuccessor (s u : KernelState) : Prop :=
  CallSetup.previousStart u.RIP.toNat = some s.RIP.toNat ∨
  (0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 ∧
    CallSetup.relativeBranchAt s.RIP.toNat = some u.RIP) ∨
  u.RIP.toNat ∈ ReleasePC.repeatString ∨ u.RIP.toNat ∈ CallSetup.indirectTargets

theorem StrictStaticSuccessor.toStatic {s u : KernelState} (h : StrictStaticSuccessor s u) :
    Pid1Phase.StaticSuccessor s u := by
  rcases h with a | b | c | d
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl c))
  · exact .inr (.inr (.inr (.inl d)))

/-- Strict one-step classification of a PID-1 instruction (no 5th `savedContinuation` disjunct). -/
inductive StrictPid1Run (h : List Edge) (s u : KernelState) : Prop where
  | ordinary (row : Pid1Phase.RunRow s u)
      (next : Control.LiveCrypto h s ∨ StrictStaticSuccessor s u ∨ Pid1Phase.RetSuccessor s)
  | syscall (task : Task) (entry : SyscallEntry) (found : u.external.task? pid1 = some task)
      (phase : task.phase = .syscall entry) (issued : Pid1Phase.Issued s entry)

theorem StrictPid1Run.toPid1Run {h s u} (r : StrictPid1Run h s u) : Pid1Phase.Pid1Run h s u := by
  cases r with
  | ordinary row next =>
    refine .ordinary row ?_
    rcases next with c | st | ret
    · exact .inl c
    · exact .inr (.inl st.toStatic)
    · exact .inr (.inr ret)
  | syscall task entry found phase issued =>
    exact .syscall task entry found phase issued

/-! ### Helper: `ReleasePC.reached` from `Control.GateInstruction` -/

theorem gate_reached_of_gateInstruction {s : KernelState} (gate : Control.GateInstruction s) :
    ReleasePC.reached s.RIP.toNat = true := by
  obtain ⟨loc, hloc, _⟩ := gate.location
  unfold Control.locate at hloc
  cases hr : ReleasePC.reached s.RIP.toNat with
  | true => rfl
  | false => simp [hr, guard, Option.bind, bind] at hloc

/-! ### Direct unconditional `run_pid1` and `run_df` (ZERO switch bounds, ZERO `PriorTransfers`!) -/

/-- Every accepted PID-1 instruction either produces an ordinary `RunRow` or enters a measured
`SYSCALL` with `Issued`. Needs ZERO switch bounds and ZERO `PriorTransfers`! -/
theorem pid1_run_row_or_syscall {h s w u es inputs}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Pid1Phase.RunRow s u ∨
      ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
        Pid1Phase.Issued s entry := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have hreached := gate_reached_of_gateInstruction gate
    obtain ⟨kind, _, hspecFn⟩ := All.stepSpec_of_reached hreached
    have hspec := hspecFn inv active rfl step
    cases kind with
    | ord se np => exact .inl hspec.1
    | sys =>
      obtain ⟨task, entry, hfound, hph, hiss, _, _⟩ := hspec
      exact .inr ⟨task, entry, hfound, hph, hiss⟩
  · exact .inl (LiveCryptoDF.liveCrypto_runRow inv live active step)

theorem run_pid1_direct {h s w u es inputs} (inv : Invariant installed h s w)
    (selected : Control.selected s) (step : Engine.step P s (.run inputs) = .next u es) :
    ∀ new, u.external.task? pid1 = some new →
      new.phase = .user ∨ (∃ entry, new.phase = .syscall entry ∧ Pid1Phase.Issued s entry) ∨
      (∃ trap, new.phase = .trapped trap) ∨ ∃ work, new.phase = .exiting work := by
  intro new found
  rcases pid1_run_row_or_syscall inv selected step with row | ⟨task, entry, lookup, phase, issued⟩
  · left
    have user := selected.2
    rw [← row.task, found] at user
    have isUser : new.phase.isUser = true := by simpa using user
    cases phase : new.phase <;>
      first | rfl | (rw [phase] at isUser; simp [Task.Phase.isUser] at isUser)
  · cases Option.some.inj (lookup.symm.trans found)
    exact .inr (.inl ⟨entry, phase, issued⟩)

theorem run_df_direct {h s w u es inputs} (inv : Invariant installed h s w)
    (selected : Control.selected s) (df : s.RFLAGS.DF = 0)
    (step : Engine.step P s (.run inputs) = .next u es) (after : Control.selected u) :
    u.RFLAGS.DF = 0 := by
  rcases pid1_run_row_or_syscall inv selected step with row | ⟨task, entry, lookup, phase, _⟩
  · exact row.df df
  · have user := after.2
    rw [lookup] at user
    simp [phase, Task.Phase.isUser] at user

/-! ### Converting `NextPC.Holds` + switch bound into `StrictStaticSuccessor` or `RetSuccessor` -/

theorem nextPC_to_strict {s u : KernelState} {np : NextPC} (hnp : np.Holds s u)
    (hsw : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count) :
    StrictStaticSuccessor s u ∨ Pid1Phase.RetSuccessor s := by
  cases np with
  | fall next =>
    obtain ⟨hrip, hadj, _⟩ := hnp
    exact .inl (.inl (hrip ▸ hadj))
  | branch target fallOpt =>
    obtain ⟨hlo, hhi, hrel, _, hdest⟩ := hnp
    rcases hdest with ht | ⟨f, _, hf, hadj⟩
    · exact .inl (.inr (.inl ⟨hlo, hhi, ht ▸ hrel⟩))
    · exact .inl (.inl (hf ▸ hadj))
  | callDirect target =>
    obtain ⟨hrip, hlo, hhi, hrel⟩ := hnp
    exact .inl (.inr (.inl ⟨hlo, hhi, hrip ▸ hrel⟩))
  | callIndirect target =>
    obtain ⟨hrip, hind⟩ := hnp
    exact .inl (.inr (.inr (.inr (hrip ▸ hind))))
  | rep fallNext =>
    obtain ⟨hrep, hadj, _, hdest⟩ := hnp
    rcases hdest with hsame | hf
    · exact .inl (.inr (.inr (.inl (hsame ▸ hrep))))
    · exact .inl (.inl (hf ▸ hadj))
  | switch j =>
    obtain ⟨hrip, hbound⟩ := hnp
    exact .inl (.inr (.inr (.inr (hbound (hsw j hrip)).2)))
  | ret =>
    exact .inr hnp.1

/-! ### Strict forward census & `Pid1Phase.Pid1RunCensus` (Leaf 1) -/

/-- Strict forward census parameterized by a per-state switch bound. -/
theorem strict_run_census_at {h s u w es inputs}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run inputs) = .next u es)
    (hsw : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count) :
    StrictPid1Run h s u := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have hreached := gate_reached_of_gateInstruction gate
    obtain ⟨kind, _, hspecFn⟩ := All.stepSpec_of_reached hreached
    have hspec := hspecFn inv active rfl step
    cases kind with
    | ord se np =>
      exact .ordinary hspec.1 (.inr (nextPC_to_strict hspec.2.2 hsw))
    | sys =>
      obtain ⟨task, entry, hfound, hph, hiss, _, _⟩ := hspec
      exact .syscall task entry hfound hph hiss
  · exact .ordinary (LiveCryptoDF.liveCrypto_runRow inv live active step) (.inl live)

/-- Strict forward census from `SwitchBounds` (zero `PriorTransfers`). -/
theorem strict_run_census_of_switch (sb : SwitchBounds)
    {h s u w es inputs} (inv : Invariant installed h s w) (_mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run inputs) = .next u es) :
    StrictPid1Run h s u :=
  strict_run_census_at inv active step (sb inv active)

/-- `Pid1Phase.Pid1RunCensus` from `SwitchBounds`. -/
theorem run_census_of_switch (sb : SwitchBounds) : Pid1Phase.Pid1RunCensus := by
  intro h s u w es inputs inv mi active step
  exact (strict_run_census_of_switch sb inv mi active step).toPid1Run

/-- `Pid1Phase.Pid1RunCensus` from `GateTransferCoverage`, `Pid1VisibleKept`, `ReachedMachineInv`. -/
theorem run_census_of_coverage (cov : GateTransferCoverage) (visibleKept : Pid1VisibleKept)
    (machine : ReachedMachineInv) : Pid1Phase.Pid1RunCensus :=
  run_census_of_switch (switchBounds_of_coverage cov visibleKept machine)

/-! ### `Coverage.SelectedRunTransfer` (Leaf 2, with `falls` directly from `NextPC.Holds`!) -/

/-- The selected-run case of the transfer census at one edge, given the machine invariant at the
source of each earlier edge. The history induction supplies that from its archive
(`SourceFacts.prefixMachine`), so the step needs neither `Pid1Phase.run_census` nor a global
machine supplier. -/
theorem selectedRunTransfer_local (ret : Coverage.RetTransfer) (visibleKept : Pid1VisibleKept)
    {h : List Edge} {w : Cursor} {e : Edge} {target : BitVec 64} {i : StepInputs}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (machine : ∀ x ∈ h, MachineInv x.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (past : PriorTransfers h) (decision : e.decision = .run i) (selected : Control.selected e.before)
    (live : ¬ Control.LiveCrypto h e.before) (lo : 0x400000 < target.toNat)
    (hi : target.toNat < 0x407000) (arrived : parentAt e.after target) : GateArrival e target := by
  have ran := step
  rw [decision] at ran
  have instruction : parentInstruction e = some e.before.RIP := by
    have current := selected.1
    have user := selected.2
    simp [parentInstruction, decision, current, user]
  rcases inv.endpoint.refined.machine.control selected with gate | crypto
  · have hreached := gate_reached_of_gateInstruction gate
    obtain ⟨kind, _, hspecFn⟩ := All.stepSpec_of_reached hreached
    have hspec := hspecFn inv selected rfl ran
    cases kind with
    | sys =>
      obtain ⟨task, entry, lookup, phase, _, _, _⟩ := hspec
      obtain ⟨ctx, found, _⟩ := arrived
      simp [Control.scrubContext, lookup, phase, bind, Option.bind] at found
    | ord se np =>
      have row := hspec.1
      have after : Control.selected e.after :=
        ⟨row.current.trans selected.1, by rw [row.task]; exact selected.2⟩
      obtain ⟨ctx, found, pc⟩ := arrived
      cases Option.some.inj ((Control.activeContext after.1 after.2).symm.trans found)
      change e.after.RIP = target at pc
      have hnp := hspec.2.2
      cases np with
      | fall next =>
        obtain ⟨hrip, hadj, hfalls⟩ := hnp
        exact .next e.before.RIP instruction ⟨_, Control.activeContext selected.1 selected.2, rfl⟩
          (by rw [← pc, hrip]; exact hadj) hfalls
      | branch tgt fallOpt =>
        obtain ⟨hlo, hhi, hrel, hfalls, hdest⟩ := hnp
        rcases hdest with ht | ⟨f, _, hf, hadj⟩
        · exact .direct hlo hhi (by rw [← pc, ht]; exact hrel)
        · exact .next e.before.RIP instruction ⟨_, Control.activeContext selected.1 selected.2, rfl⟩
            (by rw [← pc, hf]; exact hadj) hfalls
      | callDirect tgt =>
        obtain ⟨hrip, hlo, hhi, hrel⟩ := hnp
        exact .direct hlo hhi (by rw [← pc, hrip]; exact hrel)
      | callIndirect tgt =>
        obtain ⟨hrip, hind⟩ := hnp
        exact .indirect (by rw [← pc, hrip]; exact hind)
      | rep fallNext =>
        obtain ⟨hrep, hadj, hfalls, hdest⟩ := hnp
        rcases hdest with hsame | hf
        · exact .repeated (by rw [← pc, hsame]; exact hrep)
        · exact .next e.before.RIP instruction ⟨_, Control.activeContext selected.1 selected.2, rfl⟩
            (by rw [← pc, hf]; exact hadj) hfalls
      | switch j =>
        obtain ⟨hrip, hbound⟩ := hnp
        have hlt := switch_bound_of_prior_local visibleKept machine past inv selected j hrip
        exact .indirect (by rw [← pc]; exact (hbound hlt).2)
      | ret =>
        exact ret inv mi step decision selected hnp.1 ⟨_, found, pc⟩
  · exact (live crypto).elim

/-- The transfer step of the history induction from source facts only. -/
theorem transfers_step_local (ret : Coverage.RetTransfer) (visibleKept : Pid1VisibleKept)
    {g : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event}
    (inv : Invariant installed g s w) (mi : MachineInv s) (machine : ∀ x ∈ g, MachineInv x.before)
    (past : PriorTransfers g) (step : Engine.step P s d = .next u es) :
    PriorTransfers (g ++ [⟨s, d, u, es⟩]) :=
  Coverage.PriorTransfers.snoc past (Coverage.transferAt_of_run (e := ⟨s, d, u, es⟩) inv mi
    (fun decision selected live lo hi arrived =>
      selectedRunTransfer_local ret visibleKept inv mi machine step past decision selected live lo
        hi arrived) step)

/-! ### `Launch.Pid1NoNonRetToPrepCont` (Leaf 3, verbatim `Contracts/Launch/DeadlinesCensusPremise.lean`) -/

def prepCallPCs : List Nat :=
  [0x402bfc, 0x402c16, 0x402c2e, 0x402c3f, 0x402c62, 0x403379, 0x403409]

def prepContPCs : List Nat :=
  [0x402c02, 0x402c1b, 0x402c33, 0x402c44, 0x402c68, 0x40337e, 0x40340e]

/-- Verbatim `Launch.Pid1NoNonRetToPrepCont` (`Contracts/Launch/DeadlinesCensusPremise.lean`). -/
def Pid1NoNonRetToPrepCont : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {es : List Event} {inputs : StepInputs},
    Invariant installed h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run inputs) = .next u es →
    s.RIP.toNat ∉ prepCallPCs → ¬ Pid1Phase.RetSuccessor s → ¬ Control.LiveCrypto h s →
    Control.selected u → u.RIP.toNat ∉ prepContPCs

theorem pid1NoNonRetToPrepCont_of_switch (sb : SwitchBounds) : Pid1NoNonRetToPrepCont := by
  have hprev : prepContPCs.all (fun pc =>
      match CallSetup.previousStart pc with
      | some p => prepCallPCs.contains p
      | none => true) = true := by decide +kernel
  have hdirs : ∀ pc ∈ prepContPCs, CallSetup.gateDirectSources pc = [] := by decide +kernel
  have hrep : ∀ pc ∈ prepContPCs, pc ∉ ReleasePC.repeatString := by decide +kernel
  have hind : ∀ pc ∈ prepContPCs, pc ∉ CallSetup.indirectTargets := by decide +kernel
  have hlo : ∀ pc ∈ prepContPCs, 0x400000 ≤ pc := by decide
  have hhi : ∀ pc ∈ prepContPCs, pc < 0x407000 := by decide
  intro h s u w es inputs inv mi sel step notCall notRet notCry selU inCont
  cases strict_run_census_of_switch sb inv mi sel step with
  | syscall task entry lookup phase _ =>
    have user := selU.2
    rw [lookup] at user
    simp [phase, Task.Phase.isUser] at user
  | ordinary _ next =>
    rcases next with cry | strict | ret
    · exact notCry cry
    · rcases strict with adj | ⟨lo, hi, rel⟩ | rep | ind
      · have hp := List.all_eq_true.mp hprev u.RIP.toNat inCont
        rw [adj] at hp
        exact notCall (List.elem_iff.mp hp)
      · have hmem := relative_source_listed lo hi (hlo _ inCont) (hhi _ inCont) rel
        rw [hdirs _ inCont] at hmem
        cases hmem
      · exact hrep _ inCont rep
      · exact hind _ inCont ind
    · exact notRet ret

theorem pid1NoNonRetToPrepCont_of_coverage (cov : GateTransferCoverage)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv) : Pid1NoNonRetToPrepCont :=
  pid1NoNonRetToPrepCont_of_switch (switchBounds_of_coverage cov visibleKept machine)

/-! ### The `pid1Ctx` field step from the direct run lemmas (no `Pid1Phase.run_census`) -/

/-- Every PID-1 syscall source is a row of the carried gate table. -/
theorem gateTable_row_of_syscall {s : KernelState}
    (site : s.RIP ∈ CallSetup.syscallPCs) :
    (gateTable (Machine.ThreadContext.capture s).RIP.toNat).isSome := by
  change (gateTable s.RIP.toNat).isSome
  unfold gateTable
  have checked : (CallSetup.syscallPCs.map BitVec.toNat).all
      (fun pc => ReleasePC.reached pc) = true := by
    decide +kernel
  have reached : ReleasePC.reached s.RIP.toNat = true :=
    List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨s.RIP, site, rfl⟩)
  simp [reached]

/-- `Pid1Phase.run_ctx` with `run_pid1_direct`/`run_df_direct` in place of the census leaf. -/
theorem run_ctx_direct {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (past : CallSetup.PriorTransfers h)
    (table : Control.selected s →
      (gateTable (Machine.ThreadContext.capture s).RIP.toNat).isSome →
      HoldsAt gateTable h s (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run inputs) = .next u es) : Coverage.Pid1Ctx u := by
  by_cases selected : Control.selected s
  · refine ⟨run_df_direct inv selected (mi.pid1Ctx.df selected) step, ?_⟩
    intro new found
    rcases run_pid1_direct inv selected step new found with
      user | ⟨entry, pending, issued⟩ | ⟨trap, trapped⟩ | ⟨work, exiting⟩
    · rw [user]; trivial
    · rw [pending]
      exact Pid1Phase.measured_of_issued inv mi past selected issued
        (table selected (gateTable_row_of_syscall issued.site))
    · rw [trapped]; trivial
    · rw [exiting]; trivial
  · exact mi.pid1Ctx.of_frame inv.reached (Pid1Phase.run_other inv mi selected step)
      (mi.pid1Ctx.sendWaitNumber.of_kept (Coverage.WaitsKept.run mi step))

/-- `Pid1Phase.ctx_step` with `run_ctx_direct` for the run case. -/
theorem ctx_step_direct {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (past : CallSetup.PriorTransfers h)
    (table : Control.selected s →
      (gateTable (Machine.ThreadContext.capture s).RIP.toNat).isSome →
      HoldsAt gateTable h s (Machine.ThreadContext.capture s))
    (source : ∀ {tid answers}, Pid1Phase.ResumeSendSource (s := s) (tid := tid)
      (answers := answers) mi)
    (step : Engine.step P s d = .next u es) :
    Coverage.Pid1Ctx u :=
  Pid1Phase.ctx_step_of_run inv mi (fun step => run_ctx_direct inv mi past table step) step source

end ProvableZdr.Gate.Proof.Census

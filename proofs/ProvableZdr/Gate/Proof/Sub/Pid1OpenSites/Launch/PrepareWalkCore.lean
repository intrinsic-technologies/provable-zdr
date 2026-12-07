import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P19
import ProvableZdr.Gate.Census.Rows.F405e49
import ProvableZdr.Gate.Census.Rows.F405e30
import ProvableZdr.Gate.Census.Rows.F4003f0
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.InterfaceAt

/-! # `PrepareSite`: the prepare code of the launch

From the launch header 0x400eb5 PID 1 runs `record_phase` (0x400014) and the `gate_phase`
prologue and dispatch (0x4011a0..0x4012b3) with `edx = 0x82`, so the dispatch takes the
request-preparation arm at 0x402bdf. From there the main proof's `PrepStage` follows it to the clock
header 0x4036db, or to the panic path (0x405df7/0x405e01 → 0x405e49 → 0x405e30 → 0x4003f0),
which calls `gate_stop` at the cleanup header 0x400083.

`Walk h s` is where PID 1 is while `Prepare h s` holds; `Good h s` adds that the session is
starting the request. It holds at every reached state, by induction along the history, given
`LaunchStarting` at the header. At a saved call `Walk` leaves only the three pending stages of
`PrepStage`: `pipe2`, the input `write` and the input `close`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup CryptoBridge
open ProvableZdr.Gate.Proof.Launch (PrepStage PipeStage NoPrepFrames RbxPreCond RbxBodyCond PrepQuietView
  PipesState StartingPost Pipe2Which PendingPipe2 PendingPipeWrite PendingPipeClose HasPrepFrame
  rbxPrePCs rbxBodyPCs)

/-! ## Program counters -/

/-- The launch caller of `record_phase` and `record_phase` itself, up to the call of `gate_phase`. -/
abbrev launchPrePCs : List (BitVec 64) :=
  [0x400eb5, 0x400ebc, 0x400ec3, 0x400ec8, 0x400eca, 0x400014, 0x400016, 0x400019, 0x400020]

/-- The PCs of `launchPrePCs` after `mov edx, 0x82` (0x400ec3). -/
abbrev launchRdxPCs : List (BitVec 64) :=
  [0x400ec8, 0x400eca, 0x400014, 0x400016, 0x400019, 0x400020]

/-- The panic path of the prepare code, from its two entries to the call of `gate_stop`. -/
abbrev panicPCs : List (BitVec 64) :=
  [0x405df7, 0x405dfc, 0x405e01, 0x405e04, 0x405e49, 0x405e4a, 0x405e4d, 0x405e30, 0x405e31,
   0x405e34, 0x4003f0, 0x4003f1]

/-! ## The walk -/

/-- Where PID 1 is in the prepare code. -/
inductive Walk (h : List Edge) (s : KernelState) : Prop where
  /-- The launch caller and `record_phase`. -/
  | pre (solo : Solo pid1 s) (nf : NoPrepFrames h) (cond : RbxPreCond (Machine.ThreadContext.capture s))
      (pc : s.RIP ∈ launchPrePCs) (rdx : s.RIP ∈ launchRdxPCs → s.regValue .rdx = 0x82)
  /-- The `gate_phase` prologue and dispatch. -/
  | body (nf : NoPrepFrames h) (body : RbxBodyCond s) (rdx : s.regValue .rdx = 0x82)
      (rax : s.RIP = 0x4011b7 → s.regValue .rax = 0x81)
      (ja : s.RIP = 0x4011ba → condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = true)
      (je : s.RIP = 0x4012b3 → condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true)
  /-- Request preparation, as the main proof tracks it. -/
  | prep (st : PrepStage h s)
  /-- The panic path. -/
  | panic (solo : Solo pid1 s) (pc : s.RIP ∈ panicPCs)

/-- The invariant of the induction. -/
def Good (h : List Edge) (s : KernelState) : Prop :=
  Prepare h s → PreClock h ∧ Walk h s

/-! ## Headers -/

theorem headerAt_snoc {h s d u es} (hdr : (enterSite u).isSome = false) :
    headerAt (h ++ [⟨s, d, u, es⟩]) u = headerAt h s := by
  unfold headerAt
  simp only [hdr, Bool.false_eq_true, ite_false, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem enterSite_selected {u : KernelState} (sel : Control.selected u)
    (pc : u.RIP = 0x400083 ∨ u.RIP = 0x4036db ∨ u.RIP = 0x400eb5) : (enterSite u).isSome = true := by
  obtain ⟨cur, user⟩ := sel
  unfold enterSite
  simp only [cur, user, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
  rcases pc with pc | pc | pc <;> rw [pc] <;> rfl

theorem header_rip {h e u} (hdr : (enterSite u).isSome = true) (prep : Prepare (h ++ [e]) u) :
    u.RIP = 0x400eb5 := by
  unfold Prepare headerAt at prep
  simp only [hdr, ite_true] at prep
  exact Option.some.inj prep

/-! ## Monitor facts -/

theorem noChild_of_preClock {h s w} (inv : Invariant installed h s w) (pc : PreClock h) :
    outstandingChild h = none := by
  obtain ⟨keys, j, ph⟩ := pc
  obtain ⟨-, act, q, hq, child, -, -, waited⟩ :=
    Proof.Launch.monAt_starting_invariants inv.endpoint.monitor ph
  rw [Proof.Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
  simp [Proof.Launch.activeChild, act, hq, waited, child]

theorem solo_of_preClock {h s w} (inv : Invariant installed h s w) (pc : PreClock h)
    (sel : Control.selected s) : Solo pid1 s :=
  (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry ProvableZdr.Gate.Proof.Launch.solo_of_selected_noChild)
    inv (noChild_of_preClock inv pc) sel

theorem PreClock.of_silent {h e s' w'} (inv' : Invariant installed (h ++ [e]) s' w')
    (nc : e.call = none) (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (pc : PreClock h) : PreClock (h ++ [e]) := by
  obtain ⟨keys, j, ph⟩ := pc
  exact ⟨keys, j, (Proof.Launch.monAt_silent_fields inv' nc nsm).1 ▸ ph⟩

theorem PreClock.of_run {h s i u es} (mi : MachineInv s) (cur : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) (pc : PreClock h) :
    PreClock (h ++ [⟨s, .run i, u, es⟩]) := by
  obtain ⟨keys, j, ph⟩ := pc
  have eq := (Proof.Launch.pid1_run_noEmission (h := h) mi cur step).2.2.2.2
  exact ⟨keys, j, by rw [eq]; exact ph⟩

/-! ## Selection -/

theorem selected_of_enterSite {u : KernelState} (hdr : (enterSite u).isSome = true) :
    Control.selected u := by
  unfold enterSite at hdr
  by_cases g : (u.external.current != some pid1 || !(u.external.task? pid1).any fun t => t.phase.isUser) = true
  · simp only [g, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hdr
  · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false] at g
    exact ⟨g.1, g.2⟩

/-- No selected state of `PrepStage` is at the launch header. -/
theorem PrepStage.ne_launch {h s} (st : PrepStage h s) (sel : Control.selected s) :
    s.RIP ≠ 0x400eb5 := by
  intro hEq
  cases st with
  | pipes p =>
    cases p with
    | prePipe1 _ _ inP _ _ _ _ _ _ _ => rw [hEq] at inP; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) inP
    | inMemset1 _ _ ms _ _ _ _ _ =>
      cases ms <;> simp_all
    | inPipe2Pre _ _ _ pre _ _ =>
      have := pre.pc; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this
    | inPipe2Pending _ _ pend _ =>
      obtain ⟨c, _, _, _, _, _, _, _, _⟩ := pend.call
      have ht : s.external.task? pid1 = some c.task := Option.get_mem c.present
      have hsel := sel.2; rw [ht] at hsel; simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at hsel
    | inPipe2Ret _ _ _ rip _ _ _ _ _ => rw [hEq] at rip; cases rip
    | postPipe which _ _ _ _ _ body =>
      cases which with
      | first => have := body.1; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this
      | second => have := body.1; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this
      | third => have := body.1; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this
    | inMemset2 _ _ ms _ _ _ _ _ =>
      cases ms <;> simp_all
  | format f =>
    cases f with
    | f1 s1 => have := s1.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ Proof.Launch.format1PCs) this
    | f2 s2 => have := s2.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ Proof.Launch.format2PCs) this
  | writeSetup ws =>
    have := ws.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this
  | inWritePre _ _ ex =>
    obtain ⟨_, _, _, _, _, _, _, wp, _⟩ := ex
    have := wp.pc; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this
  | inWritePending _ ex =>
    obtain ⟨_, _, _, _, pend⟩ := ex
    obtain ⟨c, _, _, _, _, _, _, _, _, _, _, _⟩ := pend.call
    have ht : s.external.task? pid1 = some c.task := Option.get_mem c.present
    have hsel := sel.2; rw [ht] at hsel; simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at hsel
  | inWriteRet _ _ _ rip _ _ _ _ _ _ => rw [hEq] at rip; cases rip
  | postWrite _ pw =>
    have := pw.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this
  | wipeClose _ wc =>
    have := wc.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this
  | inClosePre _ _ ex =>
    obtain ⟨_, _, _, _, _, cp, _⟩ := ex
    have := cp.pc; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this
  | inClosePending _ ex =>
    obtain ⟨_, _, _, pend⟩ := ex
    obtain ⟨c, _, _, _, _, _, _⟩ := pend.call
    have ht : s.external.task? pid1 = some c.task := Option.get_mem c.present
    have hsel := sel.2; rw [ht] at hsel; simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at hsel
  | inCloseRet _ _ rip _ _ _ => rw [hEq] at rip; cases rip
  | toClock tc =>
    have := tc.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x400eb5 : BitVec 64) ∈ _) this

/-- Every state of `PrepStage` has PID 1 alone in user mode, or inside one of the three pending
calls. -/
theorem PrepStage.solo_or_pending {h s} (st : PrepStage h s) :
    Solo pid1 s ∨
      (∃ which : Pipe2Which, PendingPipe2 which.fildes which.retPC s) ∨
      (∃ id0 fd0 count, PipesState h 3 id0 ∧ PendingPipeWrite id0 fd0 count s) ∨
      (∃ id0 fd0, PipesState h 3 id0 ∧ PendingPipeClose id0 fd0 s) := by
  cases st with
  | pipes p =>
    cases p with
    | prePipe1 solo => exact .inl solo
    | inMemset1 solo => exact .inl solo
    | inPipe2Pre _ solo => exact .inl solo
    | inPipe2Pending which _ pend _ => exact .inr (.inl ⟨which, pend⟩)
    | inPipe2Ret _ solo => exact .inl solo
    | postPipe _ solo => exact .inl solo
    | inMemset2 solo => exact .inl solo
  | format f =>
    cases f with
    | f1 s1 => exact .inl s1.solo
    | f2 s2 => exact .inl s2.solo
  | writeSetup ws => exact .inl ws.solo
  | inWritePre solo => exact .inl solo
  | inWritePending _ ex =>
    obtain ⟨id0, fd0, count, ps, pend⟩ := ex
    exact .inr (.inr (.inl ⟨id0, fd0, count, ps, pend⟩))
  | inWriteRet _ solo => exact .inl solo
  | postWrite _ pw => exact .inl pw.solo
  | wipeClose _ wc => exact .inl wc.solo
  | inClosePre solo => exact .inl solo
  | inClosePending _ ex =>
    obtain ⟨id0, fd0, ps, pend⟩ := ex
    exact .inr (.inr (.inr ⟨id0, fd0, ps, pend⟩))
  | inCloseRet solo => exact .inl solo
  | toClock tc => exact .inl tc.solo

/-! ## Instruction steps -/

set_option hygiene false in
/-- `rdx` is kept by the census row `row` at `s.RIP`. -/
local macro "kept_rdx " row:ident : tactic =>
  `(tactic| (have hold := ($row).step m sel ip run |>.1
             simp only [$row:ident, GateEffectSite.ofModels] at hold
             exact hold.agrees.agree (.reg 2) (by simp <;> decide) rfl))

/-- A direct `call` keeps `rdx`. -/
private theorem call_rdx {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (len : gateCallLength s.RIP.toNat = some 5) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx := by
  obtain ⟨row, _, atRow, _⟩ := gateCallSite_of_length len
  exact row.register m sel atRow run 2 (by decide)

private theorem pre_of {u : KernelState} {p : BitVec 64} (urip : u.RIP = p) (hp : p.toNat ∉ rbxBodyPCs)
    (d : RbxPreCond (Machine.ThreadContext.capture u) ∨ RbxBodyCond u) :
    RbxPreCond (Machine.ThreadContext.capture u) := by
  rcases d with d | d
  · exact d
  · exact (hp (urip ▸ d.inPCs)).elim

private theorem body_of {u : KernelState} {p : BitVec 64} (urip : u.RIP = p) (hp : p.toNat ∉ rbxPrePCs)
    (d : RbxPreCond (Machine.ThreadContext.capture u) ∨ RbxBodyCond u) : RbxBodyCond u := by
  rcases d with d | d
  · have g := d.1
    simp only [Machine.ThreadContext.capture] at g
    exact (hp (urip ▸ g)).elim
  · exact d

/-- A run step in the launch caller or `record_phase`. -/
theorem pre_run {h s w i u w' es} (inv : Invariant installed h s w)
    (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (pc' : PreClock (h ++ [⟨s, .run i, u, es⟩]))
    (solo : Solo pid1 s) (nf : NoPrepFrames h) (cond : RbxPreCond (Machine.ThreadContext.capture s))
    (pc : s.RIP ∈ launchPrePCs) (rdx : s.RIP ∈ launchRdxPCs → s.regValue .rdx = 0x82)
    (run : Engine.step P s (.run i) = .next u es) : Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have sel := Proof.Launch.selected_of_solo_prep solo
  obtain ⟨selU, rfl, push, d⟩ := Proof.Launch.rbxPre_run_step inv inv' sel cond run
  have nf' := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
    ProvableZdr.Gate.Proof.Launch.noPrepFrames_of_push_check) nf push
  have soloU := solo_of_preClock inv' pc' selU
  simp only [launchPrePCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with ip | ip | ip | ip | ip | ip | ip | ip | ip
  · have urip := (Census.F400980P1.step400eb5 inv sel ip run).2.2.1
    exact .pre soloU nf' (pre_of urip (by decide) d) (by rw [urip]; decide)
      (fun g => absurd (urip ▸ g) (by decide))
  · have urip := (Census.F400980P1.step400ebc inv sel ip run).2.2.1
    exact .pre soloU nf' (pre_of urip (by decide) d) (by rw [urip]; decide)
      (fun g => absurd (urip ▸ g) (by decide))
  · have urip := (Census.F400980P1.step400ec3 inv sel ip run).2.2.1
    have set : u.regValue .rdx = 0x82 := by
      have hold := (Census.F400980P1.row400ec3.step m sel ip run).1
      simp only [Census.F400980P1.row400ec3, GateEffectSite.ofModels] at hold
      exact hold.writes
    exact .pre soloU nf' (pre_of urip (by decide) d) (by rw [urip]; decide) (fun _ => set)
  · have urip := (Census.F400980P1.step400ec8 inv sel ip run).2.2.1
    have keep : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F400980P1.row400ec8
    exact .pre soloU nf' (pre_of urip (by decide) d) (by rw [urip]; decide)
      (fun _ => keep.trans (rdx (by rw [ip]; decide)))
  · have urip := (Census.F400980P1.step400eca inv sel ip run).2.2.1
    have keep := call_rdx m sel (by rw [ip]; decide +kernel) run
    exact .pre soloU nf' (pre_of urip (by decide) d) (by rw [urip]; decide)
      (fun _ => keep.trans (rdx (by rw [ip]; decide)))
  · have urip := (Census.F400014.step400014 inv sel ip run).2.2.1
    have keep : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F400014.row400014
    exact .pre soloU nf' (pre_of urip (by decide) d) (by rw [urip]; decide)
      (fun _ => keep.trans (rdx (by rw [ip]; decide)))
  · have urip := (Census.F400014.step400016 inv sel ip run).2.2.1
    have keep : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F400014.row400016
    exact .pre soloU nf' (pre_of urip (by decide) d) (by rw [urip]; decide)
      (fun _ => keep.trans (rdx (by rw [ip]; decide)))
  · have urip := (Census.F400014.step400019 inv sel ip run).2.2.1
    have keep : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F400014.row400019
    exact .pre soloU nf' (pre_of urip (by decide) d) (by rw [urip]; decide)
      (fun _ => keep.trans (rdx (by rw [ip]; decide)))
  · have urip := (Census.F400014.step400020 inv sel ip run).2.2.1
    have keep := call_rdx m sel (by rw [ip]; decide +kernel) run
    refine .body nf' (body_of urip (by decide) d) (keep.trans (rdx (by rw [ip]; decide))) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g

private theorem bodyPC {s : KernelState} (inPCs : s.RIP.toNat ∈ rbxBodyPCs) :
    s.RIP = 0x4011a0 ∨ s.RIP = 0x4011a1 ∨ s.RIP = 0x4011a3 ∨ s.RIP = 0x4011a5 ∨
      s.RIP = 0x4011a7 ∨ s.RIP = 0x4011a9 ∨ s.RIP = 0x4011aa ∨ s.RIP = 0x4011b1 ∨
      s.RIP = 0x4011b4 ∨ s.RIP = 0x4011b7 ∨ s.RIP = 0x4011ba ∨ s.RIP = 0x4012ad ∨
      s.RIP = 0x4012b3 := by
  simp only [rbxBodyPCs, List.mem_cons, List.not_mem_nil, or_false] at inPCs
  rcases inPCs with g | g | g | g | g | g | g | g | g | g | g | g | g
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | refine .inr ?_
  all_goals first
    | exact .inl (BitVec.eq_of_toNat_eq (by rw [g]; decide))
    | exact .inr (BitVec.eq_of_toNat_eq (by rw [g]; decide))

private theorem zf_4012ad {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4012ad) (rdx : s.regValue .rdx = 0x82) (run : Engine.step P s (.run i) = .next u es) :
    condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = true ∧ u.regValue .rdx = s.regValue .rdx := by
  have hold := (Census.F4011a0P00.row4012ad.step m sel ip run).1
  simp only [Census.F4011a0P00.row4012ad, GateEffectSite.ofModels] at hold
  refine ⟨?_, hold.agrees.agree (.reg 2) (by simp [cmpR32Imm32Effect, Effect.components]) rfl⟩
  have zf := hold.flags.2.2.2.1
  rw [condHolds_4, zf]
  change ((s.regValue .rdx).setWidth 32 - 0x82 == 0) = true
  rw [rdx]; decide

private theorem je_4012b3 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4012b3) (zf : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true)
    (run : Engine.step P s (.run i) = .next u es) : u.RIP = 0x402bdf := by
  obtain ⟨-, -, -, -, -, ⟨-, dst⟩ | ⟨bad, -⟩⟩ :=
    Proof.Launch.jcc32_exact_step 4 0x1926 m sel ip (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) run
  · exact dst.trans (by decide +kernel)
  · rw [zf] at bad; cases bad

/-- A run step in the `gate_phase` prologue and dispatch. -/
theorem body_run {h s w i u es} (inv : Invariant installed h s w)
    (nf : NoPrepFrames h) (body : RbxBodyCond s) (rdx : s.regValue .rdx = 0x82)
    (rax : s.RIP = 0x4011b7 → s.regValue .rax = 0x81)
    (ja : s.RIP = 0x4011ba → condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = true)
    (je : s.RIP = 0x4012b3 → condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true)
    (run : Engine.step P s (.run i) = .next u es) : Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have sel := Proof.Launch.selected_of_solo_prep body.solo
  obtain ⟨soloU, keep, rfl, d⟩ := Proof.Launch.rbxBody_run_step inv body run
  have nf' := nf.of_keep keep
  have stay : ∀ p : BitVec 64, u.RIP = p → p ≠ 0x402bdf → p ≠ 0x4011c0 → p ≠ 0x4012b9 →
      RbxBodyCond u := by
    intro p urip a b c
    rcases d with d | ⟨g, -, -⟩ | g | g
    · exact d
    · exact (a (urip.symm.trans g)).elim
    · exact (b (urip.symm.trans g)).elim
    · exact (c (urip.symm.trans g)).elim
  rcases bodyPC body.inPCs with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
  · have urip := (Census.F4011a0P00.step4011a0 inv sel ip run).2.2.1
    have k : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F4011a0P00.row4011a0
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4011a1 inv sel ip run).2.2.1
    have k : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F4011a0P00.row4011a1
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4011a3 inv sel ip run).2.2.1
    have k : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F4011a0P00.row4011a3
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4011a5 inv sel ip run).2.2.1
    have k : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F4011a0P00.row4011a5
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4011a7 inv sel ip run).2.2.1
    have k : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F4011a0P00.row4011a7
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4011a9 inv sel ip run).2.2.1
    have k : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F4011a0P00.row4011a9
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4011aa inv sel ip run).2.2.1
    have k : u.regValue .rdx = s.regValue .rdx := by kept_rdx Census.F4011a0P00.row4011aa
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4011b1 inv sel ip run).2.2.1
    obtain ⟨-, -, -, k⟩ := CallSetup.dispatcher_mov_effect m sel ip run
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4011b4 inv sel ip run).2.2.1
    obtain ⟨-, ax, -, -, k⟩ := CallSetup.dispatcher_lea_registers m sel ip run
    have ax' : u.regValue .rax = 0x81 := by rw [ax, rdx]; decide
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) (fun _ => ax') ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4011b7 inv sel ip run).2.2.1
    obtain ⟨-, regs, fall⟩ := CallSetup.dispatcher_cmp_effect m sel ip run
    have above : condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      cases c : condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS)
      · have g := fall c
        rw [rax ip] at g
        exact absurd g (by decide)
      · rfl
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) ((regs .rdx).trans rdx) ?_ (fun _ => above) ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · obtain ⟨-, regs, fall⟩ := CallSetup.dispatcher_ja_effect m sel ip run
    obtain ⟨-, -, -, -, -, -, tgt⟩ := Census.F4011a0P00.step4011ba inv sel ip run
    have urip : u.RIP = 0x4012ad := by
      rcases tgt with t | ⟨f, hf, t, -⟩
      · exact t
      · cases hf
        have g := fall t
        rw [ja ip] at g; cases g
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) ((regs .rdx).trans rdx) ?_ ?_ ?_ <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := (Census.F4011a0P00.step4012ad inv sel ip run).2.2.1
    obtain ⟨zf, k⟩ := zf_4012ad m sel ip rdx run
    refine .body nf' (stay _ urip (by decide) (by decide) (by decide)) (k.trans rdx) ?_ ?_ (fun _ => zf) <;>
      intro g <;> rw [urip] at g <;> cases g
  · have urip := je_4012b3 m sel ip (je ip) run
    rcases d with d | ⟨g, base, sp⟩ | g | g
    · have bad := d.inPCs; rw [urip] at bad; exact absurd bad (by decide)
    · exact .prep (.of_entry soloU nf' g base sp)
    · rw [urip] at g; cases g
    · rw [urip] at g; cases g

/-- A run step on the panic path. Its last instruction calls `gate_stop` at the cleanup
header. -/
theorem panic_run {h s w i u w' es} (inv : Invariant installed h s w)
    (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (pc' : PreClock (h ++ [⟨s, .run i, u, es⟩])) (hdr : (enterSite u).isSome = false)
    (solo : Solo pid1 s) (pc : s.RIP ∈ panicPCs)
    (run : Engine.step P s (.run i) = .next u es) : Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  have sel := Proof.Launch.selected_of_solo_prep solo
  have selOf : Pid1Phase.RunRow s u → Control.selected u := fun row =>
    ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩
  have fin : Pid1Phase.RunRow s u → u.RIP ∈ panicPCs → Walk (h ++ [⟨s, .run i, u, es⟩]) u :=
    fun row g => .panic (solo_of_preClock inv' pc' (selOf row)) g
  simp only [panicPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
  · obtain ⟨row, -, urip, -⟩ := Census.F4011a0P19.step405df7 inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F4011a0P19.step405dfc inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F4011a0P19.step405e01 inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F4011a0P19.step405e04 inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F405e49.step405e49 inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F405e49.step405e4a inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F405e49.step405e4d inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F405e30.step405e30 inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F405e30.step405e31 inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F405e30.step405e34 inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F4003f0.step4003f0 inv sel ip run
    exact fin row (by rw [urip]; decide)
  · obtain ⟨row, -, urip, -⟩ := Census.F4003f0.step4003f1 inv sel ip run
    have g := enterSite_selected (selOf row) (.inl urip)
    rw [hdr] at g; cases g

/-! ## The induction -/

/-- The session stays starting across a step of the prepare code. -/
private theorem prep_preClock {h s w d u w' es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w') (mi' : MachineInv u)
    (st : PrepStage h s) (step : Engine.step P s d = .next u es) (pc : PreClock h) :
    PreClock (h ++ [⟨s, d, u, es⟩]) := by
  rcases PrepStage.solo_or_pending st with solo | ⟨which, pend⟩ | ⟨id0, fd0, count, ps, pend⟩ | ⟨id0, fd0, ps, pend⟩
  · by_cases run : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := run
      exact PreClock.of_run mi solo.current step pc
    · obtain ⟨qv, nc, -⟩ := Proof.Launch.nonrun_solo_silent_prep mi solo (fun i eq => run ⟨i, eq⟩) step
      exact PreClock.of_silent inv' nc qv.nsm pc
  · by_cases rep : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := rep
      obtain ⟨-, -, -, -, -, -, -, -, keys, j, q, -, -, -, ph, -⟩ :=
        Proof.Launch.pipe2_reply_step inv mi inv' mi' which.fildes_cases pend step
      exact ⟨keys, j, ph⟩
    · obtain ⟨c, _, _, _, _, _, _, _, _⟩ := pend.call
      have htask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      obtain ⟨qv, nc, -⟩ := Proof.Launch.pending_nonreply_silent_prep mi c.selected htask
        (Cleanup.phase_of_pending c) pend.zombies (fun a eq => rep ⟨a, eq⟩) step
      exact PreClock.of_silent inv' nc qv.nsm pc
  · by_cases rep : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := rep
      obtain ⟨keys, j, q, ph, hq, -, -, h3⟩ := ps
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ph', -⟩ :=
        Proof.Launch.pipe_write_reply_step inv mi inv' ph hq (h3 rfl).2 pend step
      exact ⟨keys, j, ph'⟩
    · obtain ⟨c, _, _, _, _, _, _, _, _, _, _, _⟩ := pend.call
      have htask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      obtain ⟨qv, nc, -⟩ := Proof.Launch.pending_nonreply_silent_prep mi c.selected htask
        (Cleanup.phase_of_pending c) pend.zombies (fun a eq => rep ⟨a, eq⟩) step
      exact PreClock.of_silent inv' nc qv.nsm pc
  · by_cases rep : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := rep
      obtain ⟨keys, j, q, ph, hq, -, -, h3⟩ := ps
      obtain ⟨-, -, -, -, -, -, -, ph', -⟩ :=
        Proof.Launch.pipe_close_reply_step inv mi inv' ph hq (h3 rfl).2 pend step
      exact ⟨keys, j, ph'⟩
    · obtain ⟨c, _, _, _, _, _, _⟩ := pend.call
      have htask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      obtain ⟨qv, nc, -⟩ := Proof.Launch.pending_nonreply_silent_prep mi c.selected htask
        (Cleanup.phase_of_pending c) pend.zombies (fun a eq => rep ⟨a, eq⟩) step
      exact PreClock.of_silent inv' nc qv.nsm pc

/-- One edge preserves `Good`, given the machine invariant at both ends, `PrepInv` after the
edge, and the launch header's `PreClock` after the edge. -/
theorem good_step_of {h s w d u w' es} (mi : MachineInv s) (mi' : MachineInv u)
    (prepInv' : Proof.Launch.PrepInv (h ++ [⟨s, d, u, es⟩]) u)
    (start' : Control.selected u → u.RIP = 0x400eb5 → PreClock (h ++ [⟨s, d, u, es⟩]))
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (good : Good h s) :
    Good (h ++ [⟨s, d, u, es⟩]) u := by
  intro prep
  cases hdr : (enterSite u).isSome
  case true =>
    have rip := header_rip hdr prep
    have selU := selected_of_enterSite hdr
    have pc' := start' selU rip
    refine ⟨pc', .pre (solo_of_preClock inv' pc' selU) ?_ ?_ (by rw [rip]; decide)
      (fun g => absurd (rip ▸ g) (by decide))⟩
    · cases prepInv' with
      | withChild _ _ nf _ => exact nf
      | outside _ nf _ => exact nf
      | inRbxPre _ _ nf _ => exact nf
      | inRbxBody nf _ => exact nf
      | inPrep st => exact (PrepStage.ne_launch st selU rip).elim
      | atClockEntry _ nf _ _ => exact nf
    · refine ⟨?_, fun g => ?_, fun g => ?_⟩
      · simp only [Machine.ThreadContext.capture]; rw [rip]; decide
      · simp only [Machine.ThreadContext.capture] at g; rw [rip] at g; exact absurd (by decide) g
      · simp only [Machine.ThreadContext.capture] at g; rw [rip] at g; cases g
  case false =>
    have prep0 : Prepare h s := by
      unfold Prepare at prep ⊢
      rwa [headerAt_snoc hdr] at prep
    obtain ⟨pc, walk⟩ := good prep0
    cases walk with
    | pre solo nf cond hpc rdx =>
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i, rfl⟩ := run
        have pc' := PreClock.of_run mi solo.current step pc
        exact ⟨pc', pre_run inv inv' pc' solo nf cond hpc rdx step⟩
      · obtain ⟨qv, nc, sc⟩ := Proof.Launch.nonrun_solo_silent_prep mi solo (fun i eq => run ⟨i, eq⟩) step
        have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
        have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
        exact ⟨PreClock.of_silent inv' nc qv.nsm pc,
          .pre (Proof.Launch.solo_of_quietView qv solo) (nf.of_keep sc) (qv.view.cpu ▸ cond)
            (hrip ▸ hpc) (fun g => (hreg _).trans (rdx (hrip ▸ g)))⟩
    | body nf body rdx rax ja je =>
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i, rfl⟩ := run
        exact ⟨PreClock.of_run mi body.solo.current step pc, body_run inv nf body rdx rax ja je step⟩
      · obtain ⟨qv, nc, sc⟩ := Proof.Launch.nonrun_solo_silent_prep mi body.solo (fun i eq => run ⟨i, eq⟩) step
        have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
        have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
        have hfl : u.RFLAGS = s.RFLAGS := congrArg (·.RFLAGS) qv.view.cpu
        exact ⟨PreClock.of_silent inv' nc qv.nsm pc,
          .body (nf.of_keep sc) (body.of_quietView qv) ((hreg _).trans rdx)
            (fun g => (hreg _).trans (rax (hrip ▸ g)))
            (fun g => by rw [hfl]; exact ja (hrip ▸ g))
            (fun g => by rw [hfl]; exact je (hrip ▸ g))⟩
    | prep st =>
      have pc' := prep_preClock inv mi inv' mi' st step pc
      refine ⟨pc', ?_⟩
      rcases Proof.Launch.prepStage_step inv mi inv' mi' st step with st' | ⟨-, selU, rip⟩ | ⟨soloU, -, rip, -⟩
      · exact .prep st'
      · refine .panic (solo_of_preClock inv' pc' selU) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at rip
        rcases rip with r | r <;> rw [r] <;> decide
      · have g := enterSite_selected (Proof.Launch.selected_of_solo_prep soloU) (.inr (.inl rip))
        rw [hdr] at g; cases g
    | panic solo hpc =>
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i, rfl⟩ := run
        have pc' := PreClock.of_run mi solo.current step pc
        exact ⟨pc', panic_run inv inv' pc' hdr solo hpc step⟩
      · obtain ⟨qv, nc, -⟩ := Proof.Launch.nonrun_solo_silent_prep mi solo (fun i eq => run ⟨i, eq⟩) step
        have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
        exact ⟨PreClock.of_silent inv' nc qv.nsm pc,
          .panic (Proof.Launch.solo_of_quietView qv solo) (hrip ▸ hpc)⟩

/-- One edge preserves `Good`. -/
theorem good_step {h s w d u w' es}
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (prepInv : ∀ {h s w}, Invariant installed h s w → Proof.Launch.PrepInv h s)
    (starting : LaunchStarting) (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (good : Good h s) :
    Good (h ++ [⟨s, d, u, es⟩]) u :=
  good_step_of (machine inv) (machine inv') (prepInv inv') (starting inv') inv inv' step good

/-- `Good` at every reached state. -/
theorem good_all (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (prepInv : ∀ {h s w}, Invariant installed h s w → Proof.Launch.PrepInv h s)
    (starting : LaunchStarting) {h s w} (inv : Invariant installed h s w) : Good h s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    intro prep
    exfalso
    have rip := (GateContract.bootEntry ok loaded).1
    unfold Prepare headerAt at prep
    split at prep
    · have g := Option.some.inj prep
      rw [rip] at g; cases g
    · simp at prep
  | @snoc pre t d u es _ step ih =>
    let e : Edge := ⟨t, d, u, es⟩
    obtain ⟨v, archive⟩ := inv.prefix pre.length e (by simp [e])
    have old : Invariant installed pre t v := by simpa using archive
    exact good_step machine prepInv starting old inv step (ih old)

/-- `Good` at every reached state with source facts, given `LaunchStarting` at states with source
facts. The machine invariant and `PrepInv` come from the source facts
(`Pid1Prov.prepInv_of_source`); no history induction. -/
theorem good_all_at (starting : LaunchStartingAt) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Good h s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    intro prep
    exfalso
    have rip := (GateContract.bootEntry ok loaded).1
    unfold Prepare headerAt at prep
    split at prep
    · have g := Option.some.inj prep
      rw [rip] at g; cases g
    · simp at prep
  | @snoc pre t d u es _ step ih =>
    let e : Edge := ⟨t, d, u, es⟩
    obtain ⟨v, archive⟩ := inv.prefix pre.length e (by simp [e])
    have old : Invariant installed pre t v := by simpa using archive
    obtain ⟨⟨mi, extra⟩, _⟩ := src.past (pre := pre) (x := e) (tail := []) rfl
    have prior : SourceFacts pre t := ⟨mi, extra, fun {p x tail} part =>
      src.past (pre := p) (tail := tail ++ [e]) (by simp [part, e])⟩
    exact good_step_of prior.machine src.machine (Pid1Prov.prepInv_of_source inv src)
      (starting inv src) old inv step (ih old prior)

/-- The number of a saved call is that of the pending syscall `c` of PID 1. -/
private theorem saved_number {h s task entry nr} (saved : SavedCall h s task entry nr)
    (c : KernelData.PendingSyscall s.external pid1) :
    (Engine.syscallNumber c.entry.context).toNat = nr := by
  have ht : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have found := saved.found
  rw [ht] at found
  obtain rfl := Option.some.inj found
  have ph := Cleanup.phase_of_pending c
  rcases saved.saved with g | ⟨wait, g⟩
  · rw [ph] at g; cases g; exact saved.number
  · rw [ph] at g; cases g

/-- At a saved call, `Good` leaves the clock before and one of the three pending prepare calls. -/
private theorem site_of_good {h s task entry nr} (saved : SavedCall h s task entry nr)
    (prep : Prepare h s) (good : Good h s) : PreClock h ∧ nr ∈ [1, 3, 293] := by
  obtain ⟨pc, walk⟩ := good prep
  refine ⟨pc, ?_⟩
  have user : Solo pid1 s → False := fun solo => by
    obtain ⟨t, ht, ph⟩ := solo.user
    have found := saved.found
    rw [ht] at found
    obtain rfl := Option.some.inj found
    rcases saved.saved with g | ⟨wait, g⟩ <;> rw [g] at ph <;> cases ph
  cases walk with
  | pre solo => exact (user solo).elim
  | body _ body => exact (user body.solo).elim
  | panic solo => exact (user solo).elim
  | prep st =>
    rcases PrepStage.solo_or_pending st with solo | ⟨_, pend⟩ | ⟨_, _, _, _, pend⟩ | ⟨_, _, _, pend⟩
    · exact (user solo).elim
    · obtain ⟨c, _, nr', _⟩ := pend.call
      rw [← saved_number saved c, nr']; decide
    · obtain ⟨c, _, nr', _⟩ := pend.call
      rw [← saved_number saved c, nr']; decide
    · obtain ⟨c, _, nr', _⟩ := pend.call
      rw [← saved_number saved c, nr']; decide

/-- **Slice A, `PrepareSite`**, from the machine invariant and the main proof's `PrepInv` at every reached
state, and `LaunchStarting`. -/
theorem prepareSite_of (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (prepInv : ∀ {h s w}, Invariant installed h s w → Proof.Launch.PrepInv h s)
    (starting : LaunchStarting) : PrepareSite :=
  fun inv saved prep => site_of_good saved prep (good_all machine prepInv starting inv)

/-- `PrepareSite` at states with source facts, from `LaunchStarting` at states with source facts. -/
theorem prepareSite_at (starting : LaunchStartingAt) : PrepareSiteAt :=
  fun inv src saved prep => site_of_good saved prep (good_all_at starting inv src)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch

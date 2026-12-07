import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendDocRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendReadyRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendReplyRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAt
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkArrive
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLength
import ProvableZdr.Gate.Census.SpecialRows
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.Cleanup.History

/-! # `SendArmsState`: the state byte is not 2 at the send arms' jumps and at boot

At the three send arms' jumps into the record scrub (`0x400d93`, `0x400e6f`, `0x400fa9`) and at
boot's fall-through into the record point (`0x400b56`) the state byte is not 2.

Each send arm has a row (`SendDocRow`, `SendReadyRow`, `SendReplyRow`): PID 1's last anchor step,
and PID 1 has stayed on the row since. Along the row the byte stays not 2 (`since_not2`): the only
store of 2 is the LOAD arm's `0x400ff9`, off every row; `gate_phase`'s two writers store 1 and 3
(`WriterValues`); every other edge keeps the byte (`StateStep`). The byte after the anchor step:

* document arm, anchor the dispatch `0x400d21`: the walk's `.state` clause gives the byte `b` in
  `rax`; with `b = 2` the dispatch would go to the WEIGHTS arm `0x400d9e`, off the row;
* READY send, anchor the `jne` at `0x400e2a`: its taken side `0x40108a` is off the row, so it fell
  through, and then the byte is 3 (`jneFall_state`);
* reply send, anchor the REQ/END marker `0x400e89`: the walk's `ReqAt` gives 3.

**Boot.** `BootState` (the byte is 0 at `0x400b56`) is an explicit premise for now. Its route is
`bootRow` (PID 1's last anchor step at the entry `0x400000`) with `entry_quiet`,
and the byte at the entry. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Census
open Sub.Kept
open LinuxUser.Machine (ThreadContext)

/-- **Premise (boot prefix).** At boot's fall-through into the record point the state byte is 0
(`Boot.InitialRecordFacts.tag` at `0x400b56`). -/
def BootState : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400b56 →
    Control.gateByte s stateAddr = some 0

/-! ### Tools -/

/-- A row with one anchor PC and no `returns`: its anchor steps start at that PC. -/
theorem anchor_pc {r : Row} {a : Nat} (ha : r.anchors = [⟨a, a, []⟩]) (hr : r.returns = [])
    {h0 : List Edge} {e0 : Edge} (anch : r.Anchored h0 e0) : e0.before.RIP.toNat = a := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · rw [ha, List.mem_singleton] at mem
    subst mem
    exact Nat.le_antisymm hi lo
  · rw [hr] at mem
    cases mem

theorem selected_of_row {s u : KernelState} (row : Pid1Phase.RunRow s u) (sel : Control.selected s) :
    Control.selected u :=
  ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩

/-- The state byte is kept by PID 1's own instruction at a PC that is not a writer. -/
theorem keep_at (step : StateStep) (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s)
    {h s w i u es} (inv : Invariant installed h s w) (run : Engine.step P s (.run i) = .next u es)
    (off : s.RIP.toNat ∉ writerPCs) : Control.gateByte u stateAddr = Control.gateByte s stateAddr :=
  step inv (partsOf inv) (past_parts partsOf inv) run (fun _ _ _ => off)

/-- The step of the anchor edge. -/
theorem anchor_step {h h0 rest : List Edge} {e0 : Edge} {s : KernelState} {i : StepInputs}
    (reached : Reached installed h s) (eq : h = h0 ++ e0 :: rest) (dec : e0.decision = .run i) :
    Engine.step P e0.before (.run i) = .next e0.after e0.events := by
  have := Cleanup.reached_member_step reached (e := e0) (by rw [eq]; simp)
  rwa [dec] at this

/-! ### The three send arms -/

/-- Document arm: the byte is not 2 at `0x400d93`. -/
theorem doc_state (step : StateStep) (vals : WriterValues)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) (switch : SwitchBounds)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400d93) :
    Control.gateByte s stateAddr ≠ some 2 := by
  have hpc : s.RIP.toNat = 0x400d93 := by rw [pc]; rfl
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have on : ∃ p ∈ sendDoc.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400d28, 0x400d93, []⟩, List.mem_cons_self .., by show 0x400d28 ≤ s.RIP.toNat; omega,
      by show s.RIP.toNat ≤ 0x400d93; omega, List.nil_prefix⟩
  have holds := Row.holds_of_regs sendDoc sendDoc_closed (fun _ m => by rw [show sendDoc.byHand = [] from rfl] at m; cases m) rfl
    (fun _ m => by rw [show sendDoc.dead = [] from rfl] at m; cases m) inv (partsOf inv) (past_parts partsOf inv)
  refine since_not2 (by decide +kernel) step vals partsOf inv (holds _ here on) ?_
  intro h0 e0 w0 rest i eq inv0 dec sel0 anch stay
  have pc0 : e0.before.RIP.toNat = 0x400d21 := anchor_pc rfl rfl anch
  have pc0' : e0.before.RIP = 0x400d21 := BitVec.eq_of_toNat_eq pc0
  have stepE := anchor_step inv.reached eq dec
  have vis := (walk inv0).live sel0
  rw [pc0] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400d21 = some .state from by decide] at vis
  obtain ⟨_, _, _, _, _, b, byte, rax⟩ := vis
  rw [keep_at step partsOf inv0 stepE (by rw [pc0]; decide), byte]
  intro b2
  have b2' : b = 2 := Option.some.inj b2
  subst b2'
  change e0.before.regValue .rax = BitVec.ofNat 64 (2 : UInt8).toNat at rax
  obtain ⟨row, _, _, target⟩ := SpecialRows.step400d21 inv0 sel0 pc0' stepE
  obtain ⟨rip, _⟩ := target (switch inv0 sel0 .mainPhase pc0')
  have idx : (GateJumpTable.mainPhase.index e0.before).toNat = 2 := by
    show (e0.before.regValue .rax).toNat = 2
    rw [rax]
    rfl
  rw [idx] at rip
  have dest : e0.after.RIP.toNat = 0x400d9e := by rw [rip]; decide +kernel
  obtain ⟨_, p, pm, pon⟩ := after_anchor_on inv here on eq stay (selected_of_row row sel0)
    (by rw [dest]; decide +kernel)
  exact not_on_of_all (L := sendDoc.live ++ sendDoc.anchors) (pc := 0x400d9e) (by decide +kernel)
    dest ⟨p, pm, pon⟩

/-- READY send: the byte is not 2 at `0x400e6f`. -/
theorem ready_state (step : StateStep) (vals : WriterValues)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (machineOf : ∀ {h s w}, Invariant installed h s w → ∀ e ∈ h, MachineInv e.before)
    (transfers : ∀ {h s w}, Invariant installed h s w → CallSetup.PriorTransfers h)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400e6f) :
    Control.gateByte s stateAddr ≠ some 2 := by
  have hpc : s.RIP.toNat = 0x400e6f := by rw [pc]; rfl
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have on : ∃ p ∈ sendReady.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e30, 0x400e6f, []⟩, List.mem_cons_self .., by show 0x400e30 ≤ s.RIP.toNat; omega,
      by show s.RIP.toNat ≤ 0x400e6f; omega, List.nil_prefix⟩
  have holds := Row.holds_of_regs sendReady sendReady_closed (fun _ m => by rw [show sendReady.byHand = [] from rfl] at m; cases m)
    rfl (fun _ m => by rw [show sendReady.dead = [] from rfl] at m; cases m) inv (partsOf inv) (past_parts partsOf inv)
  refine since_not2 (by decide +kernel) step vals partsOf inv (holds _ here on) ?_
  intro h0 e0 w0 rest i eq inv0 dec sel0 anch stay
  have pc0 : e0.before.RIP.toNat = 0x400e2a := anchor_pc rfl rfl anch
  have pc0' : e0.before.RIP = 0x400e2a := BitVec.eq_of_toNat_eq pc0
  have stepE := anchor_step inv.reached eq dec
  obtain ⟨row, _, _, _, _, _, dir⟩ := F400980P1.step400e2a inv0 sel0 pc0' stepE
  have fall : e0.after.RIP = 0x400e30 := by
    rcases dir with taken | ⟨f, hf, eqf, _⟩
    · exfalso
      have dest : e0.after.RIP.toNat = 0x40108a := by rw [taken]; rfl
      obtain ⟨_, p, pm, pon⟩ := after_anchor_on inv here on eq stay (selected_of_row row sel0)
        (by rw [dest]; decide +kernel)
      exact not_on_of_all (L := sendReady.live ++ sendReady.anchors) (pc := 0x40108a)
        (by decide +kernel) dest ⟨p, pm, pon⟩
    · cases Option.some.inj hf
      exact eqf
  rw [keep_at step partsOf inv0 stepE (by rw [pc0]; decide),
    jneFall_state step partsOf machineOf transfers inv0 sel0 pc0' stepE fall]
  decide

/-- Reply send: the byte is not 2 at `0x400fa9`. -/
theorem reply_state (step : StateStep) (vals : WriterValues)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (walk : ∀ {h s w}, Invariant installed h s w → Walk h s)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400fa9) :
    Control.gateByte s stateAddr ≠ some 2 := by
  have hpc : s.RIP.toNat = 0x400fa9 := by rw [pc]; rfl
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have on : ∃ p ∈ sendReply.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e90, 0x400fa9, []⟩, List.mem_cons_self .., by show 0x400e90 ≤ s.RIP.toNat; omega,
      by show s.RIP.toNat ≤ 0x400fa9; omega, List.nil_prefix⟩
  have holds := Row.holds_of_regs sendReply sendReply_closed (fun _ m => by rw [show sendReply.byHand = [] from rfl] at m; cases m)
    rfl (fun _ m => by rw [show sendReply.dead = [] from rfl] at m; cases m) inv (partsOf inv) (past_parts partsOf inv)
  refine since_not2 (by decide +kernel) step vals partsOf inv (holds _ here on) ?_
  intro h0 e0 w0 rest i eq inv0 dec sel0 anch _
  have pc0 : e0.before.RIP.toNat = 0x400e89 := anchor_pc rfl rfl anch
  have stepE := anchor_step inv.reached eq dec
  have state0 : Control.gateByte e0.before stateAddr = some 3 := by
    have vis := (walk inv0).live sel0
    rw [pc0] at vis
    unfold Vis at vis
    rw [show locTable.lookup 0x400e89 = some .request from by decide] at vis
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, state⟩ := vis.1
    exact state
  rw [keep_at step partsOf inv0 stepE (by rw [pc0]; decide), state0]
  decide

/-! ### `SendArmsState` -/

/-- **`SendArmsState`** from `StateStep`, `WriterValues`, `BootState`, the engine's parts, the walk,
the switch bounds, and the two main-proof facts `jneFall_state` reads. -/
theorem sendArmsState_of (step : StateStep) (vals : WriterValues) (boot : BootState)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (machineOf : ∀ {h s w}, Invariant installed h s w → ∀ e ∈ h, MachineInv e.before)
    (transfers : ∀ {h s w}, Invariant installed h s w → CallSetup.PriorTransfers h)
    (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) (switch : SwitchBounds) :
    SendArmsState := by
  intro h s w inv sel pc
  rcases pc with pc | pc | pc | pc
  · exact doc_state step vals partsOf walk switch inv sel pc
  · exact ready_state step vals partsOf machineOf transfers inv sel pc
  · exact reply_state step vals partsOf walk inv sel pc
  · rw [boot inv sel pc]
    decide

end ProvableZdr.Gate.Proof.Pid1Entries.State

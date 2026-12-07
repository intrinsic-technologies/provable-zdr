import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.BootEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendDocRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendReadyRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendReplyRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Census.SpecialRows
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WriterStores
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc

/-! # `SendArmsState` at a state with source facts

`State.sendArmsState_of` (`SendState.lean`) with the source facts of the current state in place of
its global premises: the rows hold by `Row.holds_regs_src`, the walk at the anchor is `walk_src`
on the archived source facts there, the switch bound is the carried stack fact, and the state
byte's step and writer facts are `StateStepS` and `WriterValuesS` (`Src/StateSrcDefs.lean`). Boot
is `bootStateS` (`BootEntry.lean`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Census
open Sub.Kept
open LinuxUser.Machine (ThreadContext)

/-- A row with one anchor PC and no `returns`: its anchor steps start at that PC
(`anchor_pc`, `SendState.lean`). -/
theorem anchor_pc_src {r : Row} {a : Nat} (ha : r.anchors = [⟨a, a, []⟩]) (hr : r.returns = [])
    {h0 : List Edge} {e0 : Edge} (anch : r.Anchored h0 e0) : e0.before.RIP.toNat = a := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · rw [ha, List.mem_singleton] at mem
    subst mem
    exact Nat.le_antisymm hi lo
  · rw [hr] at mem
    cases mem

theorem selected_of_row_src {s u : KernelState} (row : Pid1Phase.RunRow s u)
    (sel : Control.selected s) : Control.selected u :=
  ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩

/-- The step of the anchor edge. -/
theorem anchor_step_src {h h0 rest : List Edge} {e0 : Edge} {s : KernelState} {i : StepInputs}
    (reached : Reached installed h s) (eq : h = h0 ++ e0 :: rest) (dec : e0.decision = .run i) :
    Engine.step P e0.before (.run i) = .next e0.after e0.events := by
  have := Cleanup.reached_member_step reached (e := e0) (by rw [eq]; simp)
  rwa [dec] at this

/-- Document arm: the byte is not 2 at `0x400d93`. -/
theorem doc_stateS (step : StateStepS) (vals : WriterValuesS)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x400d93) : Control.gateByte s stateAddr ≠ some 2 := by
  have hpc : s.RIP.toNat = 0x400d93 := by rw [pc]; rfl
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have on : ∃ p ∈ sendDoc.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400d28, 0x400d93, []⟩, List.mem_cons_self .., by show 0x400d28 ≤ s.RIP.toNat; omega,
      by show s.RIP.toNat ≤ 0x400d93; omega, List.nil_prefix⟩
  have holds := Row.holds_regs_src sendDoc sendDoc_closed
    (fun _ m => by rw [show sendDoc.byHand = [] from rfl] at m; cases m) rfl
    (fun _ m => by rw [show sendDoc.dead = [] from rfl] at m; cases m) inv src
  refine since_not2S (by decide +kernel) step vals inv src (holds _ here on) ?_
  intro h0 e0 w0 rest i eq inv0 dec sel0 anch stay
  have src0 : SourceFacts h0 e0.before := src_prefix src eq
  have pc0 : e0.before.RIP.toNat = 0x400d21 := anchor_pc_src rfl rfl anch
  have pc0' : e0.before.RIP = 0x400d21 := BitVec.eq_of_toNat_eq pc0
  have stepE := anchor_step_src inv.reached eq dec
  have vis := (walk_src inv0 src0).live sel0
  rw [pc0] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400d21 = some .state from by decide] at vis
  obtain ⟨_, _, _, _, _, b, byte, rax⟩ := vis
  rw [step inv0 src0 stepE (fun _ _ _ => by rw [pc0]; decide), byte]
  intro b2
  have b2' : b = 2 := Option.some.inj b2
  subst b2'
  change e0.before.regValue .rax = BitVec.ofNat 64 (2 : UInt8).toNat at rax
  obtain ⟨row, _, _, target⟩ := SpecialRows.step400d21 inv0 sel0 pc0' stepE
  obtain ⟨rip, _⟩ := target (src0.extra.stack.toSS.switch.bound sel0 .mainPhase pc0')
  have idx : (GateJumpTable.mainPhase.index e0.before).toNat = 2 := by
    show (e0.before.regValue .rax).toNat = 2
    rw [rax]
    rfl
  rw [idx] at rip
  have dest : e0.after.RIP.toNat = 0x400d9e := by rw [rip]; decide +kernel
  obtain ⟨_, p, pm, pon⟩ := after_anchor_on inv here on eq stay (selected_of_row_src row sel0)
    (by rw [dest]; decide +kernel)
  exact not_on_of_all (L := sendDoc.live ++ sendDoc.anchors) (pc := 0x400d9e) (by decide +kernel)
    dest ⟨p, pm, pon⟩

/-- READY send: the byte is not 2 at `0x400e6f`. -/
theorem ready_stateS (step : StateStepS) (vals : WriterValuesS)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x400e6f) : Control.gateByte s stateAddr ≠ some 2 := by
  have hpc : s.RIP.toNat = 0x400e6f := by rw [pc]; rfl
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have on : ∃ p ∈ sendReady.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e30, 0x400e6f, []⟩, List.mem_cons_self .., by show 0x400e30 ≤ s.RIP.toNat; omega,
      by show s.RIP.toNat ≤ 0x400e6f; omega, List.nil_prefix⟩
  have holds := Row.holds_regs_src sendReady sendReady_closed
    (fun _ m => by rw [show sendReady.byHand = [] from rfl] at m; cases m) rfl
    (fun _ m => by rw [show sendReady.dead = [] from rfl] at m; cases m) inv src
  refine since_not2S (by decide +kernel) step vals inv src (holds _ here on) ?_
  intro h0 e0 w0 rest i eq inv0 dec sel0 anch stay
  have src0 : SourceFacts h0 e0.before := src_prefix src eq
  have pc0 : e0.before.RIP.toNat = 0x400e2a := anchor_pc_src rfl rfl anch
  have pc0' : e0.before.RIP = 0x400e2a := BitVec.eq_of_toNat_eq pc0
  have stepE := anchor_step_src inv.reached eq dec
  obtain ⟨row, _, _, _, _, _, dir⟩ := F400980P1.step400e2a inv0 sel0 pc0' stepE
  have fall : e0.after.RIP = 0x400e30 := by
    rcases dir with taken | ⟨f, hf, eqf, _⟩
    · exfalso
      have dest : e0.after.RIP.toNat = 0x40108a := by rw [taken]; rfl
      obtain ⟨_, p, pm, pon⟩ := after_anchor_on inv here on eq stay
        (selected_of_row_src row sel0) (by rw [dest]; decide +kernel)
      exact not_on_of_all (L := sendReady.live ++ sendReady.anchors) (pc := 0x40108a)
        (by decide +kernel) dest ⟨p, pm, pon⟩
    · cases Option.some.inj hf
      exact eqf
  rw [step inv0 src0 stepE (fun _ _ _ => by rw [pc0]; decide),
    jneFall_stateS step inv0 src0 sel0 pc0' stepE fall]
  decide

/-- Reply send: the byte is not 2 at `0x400fa9`. -/
theorem reply_stateS (step : StateStepS) (vals : WriterValuesS)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x400fa9) : Control.gateByte s stateAddr ≠ some 2 := by
  have hpc : s.RIP.toNat = 0x400fa9 := by rw [pc]; rfl
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have on : ∃ p ∈ sendReply.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e90, 0x400fa9, []⟩, List.mem_cons_self .., by show 0x400e90 ≤ s.RIP.toNat; omega,
      by show s.RIP.toNat ≤ 0x400fa9; omega, List.nil_prefix⟩
  have holds := Row.holds_regs_src sendReply sendReply_closed
    (fun _ m => by rw [show sendReply.byHand = [] from rfl] at m; cases m) rfl
    (fun _ m => by rw [show sendReply.dead = [] from rfl] at m; cases m) inv src
  refine since_not2S (by decide +kernel) step vals inv src (holds _ here on) ?_
  intro h0 e0 w0 rest i eq inv0 dec sel0 anch _
  have src0 : SourceFacts h0 e0.before := src_prefix src eq
  have pc0 : e0.before.RIP.toNat = 0x400e89 := anchor_pc_src rfl rfl anch
  have stepE := anchor_step_src inv.reached eq dec
  have state0 : Control.gateByte e0.before stateAddr = some 3 := by
    have vis := (walk_src inv0 src0).live sel0
    rw [pc0] at vis
    unfold Vis at vis
    rw [show locTable.lookup 0x400e89 = some .request from by decide] at vis
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, state⟩ := vis.1
    exact state
  rw [step inv0 src0 stepE (fun _ _ _ => by rw [pc0]; decide), state0]
  decide

/-- **`WriterValues` at a state with source facts**: `rbx` is the session pointer at both writers
(`Session.Src.rbx_at` on `rbxRow`'s spans `0x402bdf .. 0x4030d6` and `0x403111 .. 0x4032bb`). -/
theorem writerValuesS : WriterValuesS := by
  intro h s w i u es inv src active run
  refine writerValues_at inv active run fun pc => ?_
  have span : ∃ p ∈ Session.rbxRow.live, onSpan h (PhaseSrc.ctxOf s) p := by
    rcases pc with pc | pc
    · exact ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide, by show 0x402bdf ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    · exact ⟨⟨0x403111, 0x4032bb, []⟩, by decide, by show 0x403111 ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x4032bb; omega, List.nil_prefix⟩
  exact Session.Src.rbx_at _ (Nat.le_refl _) inv src (PhaseSrc.ctxOf s) (PhaseSrc.here_of active)
    span

/-- **`SendArmsState` at a state with source facts**, from `StateStepS` and `WriterValuesS`. -/
theorem sendArmsStateS (step : StateStepS) (vals : WriterValuesS) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x400d93 ∨ s.RIP = 0x400e6f ∨ s.RIP = 0x400fa9 ∨ s.RIP = 0x400b56) :
    Control.gateByte s 0x5510e0 ≠ some 2 := by
  rcases pc with pc | pc | pc | pc
  · exact doc_stateS step vals inv src sel pc
  · exact ready_stateS step vals inv src sel pc
  · exact reply_stateS step vals inv src sel pc
  · show Control.gateByte s stateAddr ≠ some 2
    rw [bootStateS step inv src sel pc]
    decide

/-- `SendArmsState` at a state with source facts, from `StateStepS` alone. -/
theorem sendArmsStateS_of (step : StateStepS) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x400d93 ∨ s.RIP = 0x400e6f ∨ s.RIP = 0x400fa9 ∨ s.RIP = 0x400b56) :
    Control.gateByte s 0x5510e0 ≠ some 2 :=
  sendArmsStateS step writerValuesS inv src sel pc

end ProvableZdr.Gate.Proof.Pid1Entries.State

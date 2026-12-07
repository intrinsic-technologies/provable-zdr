import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsIssue
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCore
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc

/-! # The saved R14 word from archived source facts

The register-only form of the save row identifies the last push. From that push to the
pop, each gate instruction on the row keeps the word, each crypto call runs below the word,
and the archived call bounds rule out kernel copy-out into it. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SaveCalls
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open SlotCalls (OutputSpill)

theorem save_bounds {a : Nat} (q : phaseR14Slot.Q a) : 0x447fe0 ≤ a ∧ a < 0x447fe8 := by
  obtain ⟨p, mem, lo, hi⟩ := q
  simp only [phaseR14Slot, List.mem_cons, List.mem_nil_iff, or_false] at mem
  subst mem
  exact ⟨lo, hi⟩

/-- The copy-out bounds for the save slot at every PID-1 `SYSCALL`. -/
theorem issueBounds_src (spill : OutputSpill) : CallsCarrier.IssueBounds phaseR14Slot.Q :=
  fun inv src on site step => saveBounds_at_issue ⟨SlotCalls.ioctlRbx_src, spill⟩ inv src on site step

theorem protected_save {a} (q : phaseR14Slot.Q a) : ProtectedOutputByte a :=
  Or.inl (save_bounds q)

theorem saveCrypto_of (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) :
    ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → CryptoCall im e ret →
      ∀ a, phaseR14Slot.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro h w im e ret inv parts past call a addr
  exact crypto_output_apart_at inv (callOutputRegs_of_parts regs inv parts past) call (protected_save addr)

/-- An accepted path preserves any observation that each individual edge preserves. -/
private theorem path_eq {α : Type} (f : KernelState → α) {s es t}
    (path : DispatcherPath s es t) (each : ∀ e ∈ es, f e.after = f e.before) : f t = f s := by
  induction path with
  | nil => rfl
  | @cons s d u ev rest t step _ _ ih =>
    exact (ih (fun e mem => each e (.tail _ mem))).trans (each ⟨s,d,u,ev⟩ (.head _))

private theorem crypto_stack_below : ReleasePC.cryptoCalls.all (fun row =>
    match Sub.Pid1Stack.rspRange row.1 with
    | some (_, hi) => decide (hi ≤ 0x447fe0)
    | none => false) = true := by decide +kernel

/-- With no bytes to preserve, every write check can use the vacuous by-hand proof. -/
private def saveTrail : Row :=
  { phaseR14Slot with bytes := [], byHand := WriteCensus.All.allEntries.map (·.1.toNat) }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem trail_closed : saveTrail.closed = true := by
  refine Row.closed_of_live (r := saveTrail) rfl ?_ ?_
  · exact List.all_eq_true.mpr (fun a m => Row.closed_anchor phaseR14Slot_closed m)
  apply List.all_eq_true.mpr
  intro p mem
  have old := Row.closed_live phaseR14Slot_closed mem
  unfold liveOK at old ⊢
  simp only [Bool.and_eq_true] at old ⊢
  refine ⟨⟨⟨old.1.1.1, ?_⟩, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    rintro ⟨pc, flow⟩ m
    have ok := List.all_eq_true.mp old.1.1.2 (pc, flow) m
    cases flow <;> exact ok
  · apply List.all_eq_true.mpr
    intro row m
    have ok := List.all_eq_true.mp old.1.2 row m
    simp only [cryptoOK, Bool.and_eq_true] at ok ⊢
    refine ⟨ok.1, ?_⟩
    have range := List.all_eq_true.mp crypto_stack_below row m
    cases hr : Sub.Pid1Stack.rspRange row.1 with
    | none => simp [hr] at range
    | some v => simp [show saveTrail.regs = [] from rfl, show saveTrail.bytes = [] from rfl]
  · apply List.all_eq_true.mpr
    intro row m
    simp only [Bool.or_eq_true]
    exact .inr (.inl (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨row, m, rfl⟩)))

private theorem crypto_keeps_save {h s w i u es} (inv : Invariant installed h s w)
    (sf : SourceFacts h s) (live : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) {a} (q : phaseR14Slot.Q a) :
    Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨pre, e, suffix, im, ret, split, call, _, bytes, _⟩ := crypto_step inv live active step
  obtain ⟨_, prior⟩ := inv.prefix pre.length e (by simp [split])
  rw [split, List.take_left] at prior
  have sfPre := src_prefix sf split
  have selected := cryptoCall_selected call
  have below := List.all_eq_true.mp crypto_stack_below _ call.call
  dsimp only at below
  split at below
  · rename_i lo hi range
    have bound := ((parts_of_src sfPre).frames.2.1.visible _
      (Control.activeContext selected.1 selected.2)).1 lo hi range
    have upper : (e.before.regValue .rsp).toNat ≤ hi := bound.2
    have hiBound : hi ≤ 0x447fe0 := of_decide_eq_true below
    have stk := call.stack
    obtain ⟨alo, ahi⟩ := save_bounds q
    exact bytes a (by omega) (by omega) (by omega) (crypto_output_apart_at prior
      (callOutputRegs_of_src prior sfPre) call (protected_save q))
  · cases below

/-- Each edge strictly after the last push keeps its saved word. -/
private theorem keeps_after_push (spill : OutputSpill) {pre : List Edge} {e : Edge} {w : Cursor}
    (inv : Invariant installed pre e.before w) (sf : SourceFacts pre e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (stay : Control.selected e.before → ReleasePC.reached e.before.RIP.toNat = true →
      ∃ p ∈ phaseR14Slot.live ++ phaseR14Slot.anchors, onSpan pre (ThreadContext.capture e.before) p)
    (last : ∀ i, e.decision = .run i → Control.selected e.before → ¬phaseR14Slot.Anchored pre e)
    {a} (q : phaseR14Slot.Q a) : Control.gateByte e.after a = Control.gateByte e.before a := by
  by_cases own : ∃ i, e.decision = .run i ∧ Control.selected e.before
  · obtain ⟨i, d, sel⟩ := own
    rw [d] at step
    rcases inv.endpoint.refined.machine.control sel with gate | live
    · have reached := Census.gate_reached_of_gateInstruction gate
      obtain ⟨p, inRow, on⟩ := stay sel reached
      rcases List.mem_append.mp inRow with mem | mem
      · exact own_bytes phaseR14Slot_closed (fun _ m => by simp [phaseR14Slot] at m)
          inv (parts_of_src sf) (past_of_src sf) sel reached mem on step a q
      · exact False.elim ((last i d sel) (.inl ⟨reached, p, mem, on⟩))
    · exact crypto_keeps_save inv sf live sel step q
  · apply peer_step_bytes (Q := phaseR14Slot.Q) (fun b qb => by
      obtain ⟨lo, hi⟩ := save_bounds qb
      exact ⟨by omega, by omega⟩) inv (parts_of_src sf) step
      (fun i d sel => own ⟨i, d, sel⟩)
      (fun call => CallsCarrier.pendingCall_q (issueBounds_src spill) inv sf call)
      (fun _ _ _ found phase => CallsCarrier.blocked_q (issueBounds_src spill) inv sf found phase) a q

/-- The phase's saved word, with copy-out bounds obtained only for the edges since its push. -/
theorem phaseR14Slot_src (spill : OutputSpill) : PhaseR14SlotSrc := by
  intro h s w inv sf ctx here on
  have trail := Row.holds_regs_src saveTrail trail_closed (fun pc _ => by simp [OwnStepKeeps, Row.Q, saveTrail])
    rfl (fun _ m => by simp [saveTrail, phaseR14Slot] at m) inv sf
  obtain ⟨h0, e0, w0, rest, i, cut, inv0, d0, sel0, anch, regs, _, stay, last⟩ := trail ctx here on
  refine ⟨h0, e0, w0, rest, i, cut, inv0, d0, sel0, anch, regs, ?_, stay, last⟩
  intro a q
  apply path_eq (fun t => Control.gateByte t a) (last_segment (cut ▸ inv.reached)).2
  intro x member
  obtain ⟨before, after, pos⟩ := List.mem_iff_append.mp member
  have split : h = (h0 ++ e0 :: before) ++ x :: after := by simp [cut, pos]
  obtain ⟨_, prior⟩ := inv.prefix (h0 ++ e0 :: before).length x (by simp [split])
  rw [split, List.take_left] at prior
  exact keeps_after_push spill prior (src_prefix sf split) (last_segment (split ▸ inv.reached)).1
    (fun sel reach => stay before x after pos _ (here_capture sel) reach)
    (last before x after · pos) q

end ProvableZdr.Gate.Proof.Sub.Kept.SaveCalls

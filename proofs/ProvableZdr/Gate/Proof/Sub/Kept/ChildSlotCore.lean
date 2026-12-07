import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.InCall
import ProvableZdr.Gate.Proof.Sub.Kept.CryptoStoreBounds

/-! # `ChildSlotStep` from three write footprints

`ChildSlotStep Sub.Kept.Parts` (`Sub/MTruncate/SlotDefs.lean`): every accepted step
other than PID 1's selected instruction at one of the eight writer PCs keeps `ACTIVE`
(`0x44e001`) and the child slot (`[0x451098, 0x4510a0)`). The step is one of three kinds:
* PID 1's own gate instruction: the write census (`own_bytes_of_ok`, the engine's `writeOK`)
  bounds every store away from the slot, except at `slotLoosePCs`, whose stores the provenance
  table bounds only by the whole SESSION block (`SlotLooseStores`);
* PID 1's step inside a crypto call: the callee writes its stack below the entry `%rsp` and its
  output (`SlotCryptoApart`);
* an edge on which PID 1 does not run: the kernel's copy-out for PID 1's saved call or wait
  (`SlotCallsApart`).
The three premises are the footprints the provenance table does not yet bound. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-! ## The premises -/

/-- (a) The stores at `slotLoosePCs` miss the slot. -/
def SlotLooseStores : Prop :=
  ∀ pc ∈ slotLoosePCs, ∀ {h s w i u es}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a

/-- (b) The output of every crypto call misses the slot. -/
def SlotCryptoApart : Prop :=
  ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → CryptoCall im e ret →
    ∀ a, Sub.MTruncate.ChildSlotAddress a → ¬ CryptoBridge.inRange (im.output e.after) a

/-- The pending reply and blocked wait at this state both miss the child slot. -/
def SlotCallsApartAt (s : KernelState) : Prop :=
    (∀ call : KernelData.PendingSyscall s.external pid1,
      AvoidRel.SyscallWriteDisjoint Sub.MTruncate.ChildSlotAddress s.external
        (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)) ∧
    (∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      PrefixResume.WaitWriteDisjoint Sub.MTruncate.ChildSlotAddress pid1 wait)

/-- (c) The kernel's copy-out for PID 1's saved call and for its blocked wait misses the slot. -/
def SlotCallsApart : Prop :=
  ∀ {h s w}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) →
    SlotCallsApartAt s

/-! ## (b) from the output registers -/

theorem slotCryptoApart_of (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) :
    SlotCryptoApart := by
  intro h w im e ret inv parts past call a addr
  exact crypto_output_apart_at inv (callOutputRegs_of_parts regs inv parts past) call (protected_child addr)

/-! ## The step -/

theorem slot_bss {a : Nat} (addr : Sub.MTruncate.ChildSlotAddress a) :
    0x408000 ≤ a ∧ a < 0x554728 := by
  rcases addr with rfl | ⟨lo, hi⟩ <;> omega

/-- Preservation at one accepted edge, given its loose-store and kernel footprints. -/
theorem childSlotStep_at {h s w d u es} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (step : Engine.step P s d = .next u es)
    (notWriter : ∀ i, d = .run i → Control.selected s → s.RIP ∉ Sub.MTruncate.childSlotWriterPCs)
    (loose : ∀ i, d = .run i → Control.selected s → s.RIP.toNat ∈ slotLoosePCs →
      ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a)
    (crypto : ∀ {pre e suffix w0 im ret}, h = pre ++ e :: suffix →
      Invariant installed pre e.before w0 → Parts pre e.before →
      (∀ {g x tail}, pre = g ++ x :: tail → Parts g x.before) → CryptoCall im e ret →
      ∀ a, Sub.MTruncate.ChildSlotAddress a → ¬ CryptoBridge.inRange (im.output e.after) a)
    (calls : SlotCallsApartAt s) :
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro a addr
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    have nw := notWriter i rfl active
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · have reached := Census.gate_reached_of_gateInstruction gate
      by_cases isLoose : s.RIP.toNat ∈ slotLoosePCs
      · exact loose i rfl active isLoose a addr
      · refine own_bytes_of_ok (r := childSlotRow) inv parts past active reached
          (fun wk row => ?_) step a (childSlotRow_Q addr)
        have ok := List.all_eq_true.mp slot_writes_ok _ row
        simp only [slotStoreOK, Bool.or_eq_true, List.contains_iff_mem] at ok
        rcases ok with (wr | lp) | ok
        · exact absurd wr nw
        · exact absurd lp isLoose
        · exact ok
    · obtain ⟨pre, e, suffix, im, ret, split, call, _, bytesK, _⟩ :=
        crypto_step inv liveC active step
      have hget : h[pre.length]? = some e := by rw [split]; simp
      obtain ⟨_, invPre⟩ := inv.prefix pre.length e hget
      rw [split, List.take_left] at invPre
      have partsPre : Parts pre e.before := past split
      have pastPre : ∀ {p x t}, pre = p ++ x :: t → Parts p x.before := fun {p x t} sp =>
        past (pre := p) (x := x) (tail := t ++ e :: suffix) (by rw [split, sp]; simp)
      have selE : Control.selected e.before := by
        obtain ⟨_, _, ordE⟩ := call.run
        obtain ⟨refE, _, _⟩ := ordE
        exact ⟨refE.selected, by rw [TaskAt.lookup refE.toTaskAt]; exact refE.user⟩
      have below := List.all_eq_true.mp crypto_rsp_below _ call.call
      dsimp only at below
      split at below
      · rename_i lo hi range
        have rspE := (partsPre.frames.2.1.visible _ (Control.activeContext selE.1 selE.2)).1
          lo hi range
        have r2 : (e.before.regValue .rsp).toNat ≤ hi := rspE.2
        have stk := call.stack
        have hb : hi ≤ 0x44e001 := of_decide_eq_true below
        have bss := slot_bss addr
        have above : (e.after.regValue .rsp).toNat ≤ a := by
          rcases addr with rfl | ⟨lo', _⟩ <;> omega
        exact bytesK a bss.1 bss.2 above (crypto split invPre partsPre pastPre call a addr)
      · cases below
  · have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i hd sel => own ⟨i, hd, sel⟩
    obtain ⟨reply, resume⟩ := calls
    exact peer_step_bytes (Q := Sub.MTruncate.ChildSlotAddress) (fun _ q => slot_bss q) inv parts
      step notOwn reply resume a addr

/-- `ChildSlotStep` from the three footprints. -/
theorem childSlotStep_of (loose : SlotLooseStores) (crypto : SlotCryptoApart)
    (calls : SlotCallsApart) : Sub.MTruncate.ChildSlotStep Parts := by
  intro h s w d u es inv parts past step notWriter
  exact childSlotStep_at inv parts past step notWriter
    (fun i hd active mem => loose _ mem inv parts past active rfl (hd ▸ step))
    (fun _ prior p arch call a q => crypto prior p arch call a q) (calls inv parts past)

end Sub.Kept
end ProvableZdr.Gate.Proof

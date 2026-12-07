import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsRbx
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateCallsIssue

/-! # PID 1's copy-outs and crypto outputs miss the state byte `0x5510e0`

Copy of `Sub/Kept/SaveCalls.lean`'s `issueBounds` and `saveCrypto_of` for the state
byte `StateByte`:
* Copy-out: `CallsCarrier.IssueBounds StateByte` from `Calls.stateBounds_at_issue` with the
  operand facts `Sub.Kept.SlotCalls.ioctlRbx` (proved) and `OutputSpill`.
* Crypto outputs: the output pointer and length registers at the crypto CALLs
  (`Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters`) and the scalar CALL's frame. The two
  session opens (`0x401256`, `0x401398`) end at or below `0x5510d0`; the two seals (`0x401319`,
  `0x40659f`) start at `0x5510e9` and `0x5510f1`; every other output lies in the phase frame. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open Sub.Kept.SlotCalls (OutputSpill)

/-- The copy-out bounds for the state byte at every PID-1 `SYSCALL`. -/
theorem stateIssue (spill : Sub.Kept.SlotCalls.OutputSpill) :
    Sub.Kept.CallsCarrier.IssueBounds StateByte :=
  fun inv src on site step =>
    Calls.stateBounds_at_issue ⟨Sub.Kept.SlotCalls.ioctlRbx, spill⟩ inv src on site step

/-- The output of every crypto call misses the state byte. -/
def StateCryptoApart : Prop :=
  ∀ {h w im e ret}, Invariant installed h e.before w → Sub.Kept.Parts h e.before →
    (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before) → CryptoCall im e ret →
    ∀ a, StateByte a → ¬ CryptoBridge.inRange (im.output e.after) a

private theorem gateInstruction_in_gate {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

set_option maxHeartbeats 1600000 in
/-- The crypto outputs miss the state byte, from the output pointer and length registers at the
crypto CALLs (`Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters`) and the scalar CALL's frame. -/
theorem stateCryptoApart_of (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) :
    StateCryptoApart := by
  intro h w im e ret inv parts past call a addr out
  unfold StateByte at addr
  obtain ⟨s, d, u, es⟩ := e
  obtain ⟨i, dec, ordinary⟩ := call.run
  dsimp only at dec ordinary
  subst dec
  have ev : es = [] := call.events
  subst ev
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have active : Control.selected s := Sub.Kept.cryptoCall_selected call
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have mem := call.call
  dsimp only at mem img out
  have bounds := List.all_eq_true.mp Sub.Kept.crypto_sites_gate _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  by_cases scalar : s.RIP = 0x401547
  · have p1 : s.RIP.toNat = 0x401547 := by rw [scalar]; rfl
    have t1 : u.RIP.toNat = 0x1019f0 := by rw [p1] at mem; omega
    rw [t1] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
    subst img
    have frame := CallSetup.scalar_frame inv.endpoint.refined.machine call scalar
    change reg u .rcx ≤ a ∧ a < reg u .rcx + reg u .r8 at out
    rw [frame.output, frame.capacity] at out
    omega
  · have gate := gateInstruction_in_gate inv.endpoint.refined.machine active bounds.1 bounds.2
    have R := regs inv parts.machine parts.stack parts.liveFrames parts.frames
      (fun sp => (past sp).frames) active gate scalar step im ret call
    unfold Sub.Pid1Stack.ClaimsJCopy.RegsAt at R
    dsimp only at R
    rcases mem with ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩
    all_goals
      rw [p1] at R
      rw [t1] at img
      simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
      subst img
    all_goals first
      | exact absurd (BitVec.toNat_inj.mp (by rw [p1]; rfl)) scalar
      | skip
    all_goals
      obtain ⟨hp, hl⟩ := R _ _ _ _ rfl
      simp only [CryptoImage.output, CryptoBridge.inRange, t1] at out
      simp only [pR .rcx (by decide), pR .r8 (by decide), pR .r9 (by decide)] at out
      try simp at out
      first
        | (have hl' := hl _ rfl; omega)
        | omega

end ProvableZdr.Gate.Proof.Pid1Entries.State

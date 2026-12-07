import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.InCall
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApartSrc

/-! # Crypto output bounds for the child slot, descriptor bytes and saved R14

The scalar call has its own frame contract. At every other measured CALL the output
registers determine the interval. The source form obtains those registers at the
archived call, before the callee changes them. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open Sub.Pid1Stack.ClaimsJCopy (RegsAt CryptoOutputRegisters)

/-- The register premise at this particular CALL source. -/
def CallOutputRegsAt (s : KernelState) : Prop :=
  ∀ {i u es}, Control.selected s → Control.GateInstruction s → s.RIP ≠ 0x401547 →
    Engine.step P s (.run i) = .next u es → ∀ im ret, CryptoCall im ⟨s, .run i, u, es⟩ ret → RegsAt s

theorem callOutputRegs_of_parts (regs : CryptoOutputRegisters) {h s w}
    (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) : CallOutputRegsAt s :=
  fun active gate ne step im ret call => regs inv parts.machine parts.stack parts.liveFrames
    parts.frames (fun sp => (past sp).frames) active gate ne step im ret call

theorem callOutputRegs_of_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    CallOutputRegsAt s := by
  let p := parts_of_src src
  intro i u es active gate ne step im ret call
  exact Sub.Pid1Stack.cryptoOutputRegistersSrc inv src
    p.machine p.stack p.liveFrames p.frames (fun sp => (past_of_src src sp).frames)
    active gate ne step im ret call

/-- These ranges cover the R14 save, ACTIVE, pipes, child slot and model descriptor. -/
def ProtectedOutputByte (a : Nat) : Prop :=
  (0x447fe0 ≤ a ∧ a < 0x447fe8) ∨ a = 0x44e001 ∨
    (0x451080 ≤ a ∧ a < 0x4510a0) ∨ (0x5510dc ≤ a ∧ a < 0x5510e0)

theorem protected_child {a} (q : Sub.MTruncate.ChildSlotAddress a) : ProtectedOutputByte a := by
  unfold Sub.MTruncate.ChildSlotAddress at q
  unfold ProtectedOutputByte
  omega

private theorem gateInstruction_in_gate {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

theorem crypto_sites_gate : ReleasePC.cryptoCalls.all
    (fun row => decide (0x400000 ≤ row.1) && decide (row.1 < 0x407000)) = true := by decide

set_option maxHeartbeats 1600000 in
private theorem crypto_output_apart_or_scalar {h w im e ret} (inv : Invariant installed h e.before w)
    (regs : CallOutputRegsAt e.before) (call : CryptoCall im e ret) {a}
    (addr : ProtectedOutputByte a ∨ (0x451040 ≤ a ∧ a < 0x451060)) :
    ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro out
  unfold ProtectedOutputByte at addr
  obtain ⟨s, d, u, es⟩ := e
  obtain ⟨i, dec, ordinary⟩ := call.run
  dsimp only at dec ordinary
  subst dec
  have ev : es = [] := call.events
  subst ev
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have active : Control.selected s := cryptoCall_selected call
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have mem := call.call
  dsimp only at mem img out
  have bounds := List.all_eq_true.mp crypto_sites_gate _ mem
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
    have R := regs active gate scalar step im ret call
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

theorem crypto_output_apart_at {h w im e ret} (inv : Invariant installed h e.before w)
    (regs : CallOutputRegsAt e.before) (call : CryptoCall im e ret) {a} (addr : ProtectedOutputByte a) :
    ¬ CryptoBridge.inRange (im.output e.after) a :=
  crypto_output_apart_or_scalar inv regs call (.inl addr)

/-- No measured crypto output overlaps the saved 32-byte attestation scalar. -/
theorem crypto_output_apart_scalar {h w im e ret} (inv : Invariant installed h e.before w)
    (regs : CallOutputRegsAt e.before) (call : CryptoCall im e ret) {a}
    (lo : 0x451040 ≤ a) (hi : a < 0x451060) : ¬ CryptoBridge.inRange (im.output e.after) a :=
  crypto_output_apart_or_scalar inv regs call (.inr ⟨lo, hi⟩)

end ProvableZdr.Gate.Proof.Sub.Kept

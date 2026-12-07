import ProvableZdr.Gate.Proof.Sub.Kept.ByteCensus
import ProvableZdr.Gate.Proof.Sub.Kept.ByteCalls
import ProvableZdr.Gate.Proof.Sub.Kept.FdStep
import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes

/-! # `ChildByteStep`: PID 1's CHILD byte stays 0

`ChildByteStep` (`Sub/MTruncate/SlotDefs.lean`): on every accepted step other than PID 1's
selected `movb $1` at `0x404444`, a 0 at the CHILD byte `0x44e000` stays 0. The step is one of four
kinds:
* PID 1's terminal scrub `rep stosb` at `0x4000a7`: it stores `al = 0` (`terminal_scrub_iteration`);
* PID 1's other gate instructions: the write census (`byte_writes_ok`) keeps the byte, with no
  loose store;
* PID 1's step inside a crypto call: the callee writes below the entry `%rsp`, which lies below the
  byte, and its output misses the byte (`byteCryptoApart_of`);
* an edge on which PID 1 does not run: the kernel's copy-out for PID 1's saved call or wait misses
  the byte (`ByteCalls.byteIssue`, from `OutputSpill`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-- `ChildByteStep Src`, spelled out (the definition lives in `MTruncate/ChildFlagSet.lean`). -/
def ChildByteShape (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → Src h s → Sub.MTruncate.PastSrc Src h →
    Engine.step P s d = .next u es →
    (∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x404444) →
    Control.gateByte s 0x44e000 = some 0 → Control.gateByte u 0x44e000 = some 0

/-- The output of every crypto call misses the CHILD byte. -/
def ByteCryptoApart : Prop :=
  ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → CryptoCall im e ret →
    ∀ a, ByteCalls.ChildByte a → ¬ CryptoBridge.inRange (im.output e.after) a

private theorem gateInstruction_in_gate {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

set_option maxHeartbeats 1600000 in
/-- The crypto outputs miss the CHILD byte, from the output pointer and length registers at the
crypto CALLs and the scalar CALL's frame. -/
theorem byteCryptoApart_of (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) :
    ByteCryptoApart := by
  intro h w im e ret inv parts past call a addr out
  unfold ByteCalls.ChildByte at addr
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

/-- The terminal scrub stores `al = 0`: a 0 at the CHILD byte stays 0. -/
theorem scrub_byte {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x4000a7) (step : Engine.step P s (.run i) = .next u es)
    (zero : Control.gateByte s 0x44e000 = some 0) : Control.gateByte u 0x44e000 = some 0 := by
  have keep := (WriteCensus.SpecialRows.w4000a7 inv active pc step).1 0x44e000
  by_cases may : (WriteCensus.WriteKind.rep 1).MayWrite s 0x44e000
  · obtain ⟨n, v, _, dst, run, _, _, _, _, _, _, _, filled⟩ :=
      Cleanup.terminal_scrub_iteration inv active pc i
    obtain ⟨rfl, -⟩ := Step.Result.next.inj (run.symm.trans step)
    obtain ⟨_, j, hj, ha⟩ := may
    have j0 : j = 0 := by omega
    subst j0
    have r : (s.regValue .rdi).toNat = 0x44e000 := by simpa using ha.symm
    rw [show rdi.read s = s.regValue .rdi from rfl, r] at dst
    have b := filled n (by omega)
    rw [← dst] at b
    exact Contracts.Wire.gateByte_of_bytesAt b ⟨0, Nat.one_pos⟩
  · rw [keep may]; exact zero

/-- One step keeps a 0 at the CHILD byte. -/
theorem childByte_step (spill : SlotCalls.OutputSpill) {h s w d u es}
    (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (step : Engine.step P s d = .next u es)
    (notWriter : ∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x404444)
    (zero : Control.gateByte s 0x44e000 = some 0) : Control.gateByte u 0x44e000 = some 0 := by
  have crypto : ByteCryptoApart := byteCryptoApart_of Sub.Pid1Stack.cryptoOutputRegisters
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    have nw := notWriter i rfl active
    by_cases scrub : s.RIP = 0x4000a7
    · exact scrub_byte inv active scrub step zero
    rw [← zero]
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · have reached := Census.gate_reached_of_gateInstruction gate
      refine own_bytes_of_ok (r := childByteRow) inv parts past active reached
        (fun wk row => ?_) step _ childByteRow_Q
      have ok := List.all_eq_true.mp byte_writes_ok _ row
      simp only [byteStoreOK, Bool.or_eq_true, beq_iff_eq] at ok
      rcases ok with (wr | sc) | ok
      · exact absurd wr nw
      · exact absurd sc scrub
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
        have above : (e.after.regValue .rsp).toNat ≤ 0x44e000 := by omega
        exact bytesK _ (by decide) (by decide) above (crypto invPre partsPre pastPre call _ rfl)
      · cases below
  · rw [← zero]
    have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i hd sel => own ⟨i, hd, sel⟩
    have src := inv.sourceFacts
    have ops : SlotCalls.Operands := ⟨SlotCalls.ioctlRbx, spill⟩
    exact peer_step_bytes (Q := ByteCalls.ChildByte)
      (fun _ q => by unfold ByteCalls.ChildByte at q; omega) inv parts step notOwn
      (fun call => CallsCarrier.pendingCall_q (ByteCalls.byteIssue ops) inv src call)
      (fun _ _ _ found phase => CallsCarrier.blocked_q (ByteCalls.byteIssue ops) inv src found phase)
      _ rfl

/-- `ChildByteStep Parts` from the output spill word. -/
theorem childByteStep_of_spill (spill : SlotCalls.OutputSpill) : ChildByteShape Parts :=
  fun inv parts past step notWriter zero => childByte_step spill inv parts past step notWriter zero

end Sub.Kept
end ProvableZdr.Gate.Proof

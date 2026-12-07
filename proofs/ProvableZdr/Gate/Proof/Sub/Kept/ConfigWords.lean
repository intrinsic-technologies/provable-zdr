import ProvableZdr.Gate.Proof.Sub.Kept.ConfigRows
import ProvableZdr.Gate.Proof.Sub.Kept.SpillCalls
import ProvableZdr.Gate.Proof.Sub.Kept.EngineCalls
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlot
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Fork
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSpillHistory
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P09

/-! # The CONFIG words at the fork

The two `ForkWord` rows of the child exec path (`Sub/ChildExecPath/Fork.lean`), at PID 1's fork
`SYSCALL` `0x400214`:
* `engineWord_at_fork`: `CONFIG.engine` (`0x44e018`) holds the path address `0x407105`. `engineRow`
  holds there; its anchor is the store at `0x400ae9`.
* `configSpill_at_fork`: `gate_phase`'s spill (`0x447a98`) holds the CONFIG pointer `0x44e008`.
  `spillRow` holds there; at its anchor, the load at `0x4036ab`, the PID-1 table gives the spill
  (`Pid1Prov.configWords_at_read_of_table`).
The rows' copy-out obligations come from `EngineCalls` and `SpillCalls`, which take the output
spill premise (`SlotCalls.OutputSpill`) like `ChildSlotStep`; the engine row's crypto outputs miss
the word by the output registers (`engineCryptoApart_of`); the spill row has no crypto call. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

theorem spillRow_Q : spillRow.Q = SpillCalls.SpillWord := by
  funext a; apply propext; simp [Row.Q, spillRow, SpillCalls.SpillWord]

theorem engineRow_Q : engineRow.Q = EngineCalls.EngineWord := by
  funext a; apply propext; simp [Row.Q, engineRow, EngineCalls.EngineWord]

/-- The output of every crypto call misses the engine word. -/
def EngineCryptoApart : Prop :=
  ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → CryptoCall im e ret →
    ∀ a, EngineCalls.EngineWord a → ¬ CryptoBridge.inRange (im.output e.after) a

private theorem gateInstruction_in_gate {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

set_option maxHeartbeats 1600000 in
/-- The crypto outputs miss the engine word, from the output pointer and length registers at the
crypto CALLs and the scalar CALL's frame. -/
theorem engineCryptoApart_of (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) :
    EngineCryptoApart := by
  intro h w im e ret inv parts past call a addr out
  unfold EngineCalls.EngineWord at addr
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

/-! ## The rows' call obligations -/

theorem spill_calls (spill : SlotCalls.OutputSpill) : ∀ p ∈ spillRow.live, CallMisses spillRow p := by
  intro p mem
  have ops : SlotCalls.Operands := ⟨SlotCalls.ioctlRbx, spill⟩
  have nc : Pid1Entries.Phase.noCrypto p = true := by
    simp only [spillRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide +kernel
  exact {
    pending := fun inv _ call _ => by
      rw [spillRow_Q]
      exact CallsCarrier.pendingCall_q (SpillCalls.spillIssue ops) inv inv.sourceFacts call
    blocked := fun inv _ _ _ _ found phase _ => by
      rw [spillRow_Q]
      exact CallsCarrier.blocked_q (SpillCalls.spillIssue ops) inv inv.sourceFacts found phase
    crypto := fun _ _ call on => (Pid1Entries.Phase.crypto_off nc call on).elim }

theorem engine_calls (spill : SlotCalls.OutputSpill) : ∀ p ∈ engineRow.live, CallMisses engineRow p := by
  intro p _
  have ops : SlotCalls.Operands := ⟨SlotCalls.ioctlRbx, spill⟩
  have crypto : EngineCryptoApart := engineCryptoApart_of Sub.Pid1Stack.cryptoOutputRegisters
  exact {
    pending := fun inv _ call _ => by
      rw [engineRow_Q]
      exact CallsCarrier.pendingCall_q (EngineCalls.engineIssue ops) inv inv.sourceFacts call
    blocked := fun inv _ _ _ _ found phase _ => by
      rw [engineRow_Q]
      exact CallsCarrier.blocked_q (EngineCalls.engineIssue ops) inv inv.sourceFacts found phase
    crypto := fun inv parts call _ => by
      rw [engineRow_Q]
      exact crypto inv parts (past_of_inv inv) call }

/-! ## The words at the fork -/

/-- `gate_phase`'s CONFIG spill holds `0x44e008` at the fork `SYSCALL`. -/
theorem configSpill_at_fork (spill : SlotCalls.OutputSpill) :
    Sub.ChildExecPath.ForkWord 0x447a98 0x44e008 := by
  intro h s w inv sel pc
  have holds := Row.holds spillRow spillRow_closed (fun _ m => by simp [spillRow] at m)
    (spill_calls spill) (fun _ m => by simp [spillRow] at m) inv
  have rip : (ThreadContext.capture s).RIP.toNat = 0x400214 := by
    change s.RIP.toNat = 0x400214; rw [pc]; rfl
  obtain ⟨h0, e0, w0, rest, i, split, inv0, dec, sel0, anch, _, bytes, _, _⟩ :=
    holds (ThreadContext.capture s) (Or.inl (Control.activeContext sel.1 sel.2))
      ⟨⟨0x400200, 0x400214, []⟩, by simp [spillRow],
        by show 0x400200 ≤ (ThreadContext.capture s).RIP.toNat; omega,
        by show (ThreadContext.capture s).RIP.toNat ≤ 0x400214; omega, List.nil_prefix⟩
  have pc0 : e0.before.RIP = 0x4036ab := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp only [spillRow, List.mem_singleton] at mem
      subst mem
      change 0x4036ab ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ 0x4036ab at hi
      exact BitVec.eq_of_toNat_eq (by rw [show (0x4036ab : BitVec 64).toNat = 0x4036ab from rfl]; omega)
    · simp [spillRow] at mem
  have step0 := Pid1Entries.Phase.anchor_step inv split dec
  have keep := (WriteCensus.W4011a0P09.write4036ab inv0 sel0 pc0 step0).1
  have src0 := inv0.sourceFacts
  have word : configPointer e0.before = 0x44e008 :=
    (Pid1Prov.configWords_at_read_of_table inv0 src0 (Pid1Prov.preparationHistory_of_source inv0 src0)
      sel0 pc0).1
  have w0' : WordAt e0.before 0x447a98 0x44e008 :=
    WordAt.of_bss_load (addr := 0x447a98) (val := 0x44e008) inv0.endpoint.refined.machine sel0 rfl
      (by decide) (by decide) word
  refine ⟨w0'.1, w0'.2.1, fun j small => ?_⟩
  rw [bytes _ (by rw [spillRow_Q]; unfold SpillCalls.SpillWord; omega),
    keep _ (by simp [WriteCensus.WriteKind.MayWrite]), w0'.2.2 j small]

/-- `CONFIG.engine` holds the path address at the fork `SYSCALL`. -/
theorem engineWord_at_fork (spill : SlotCalls.OutputSpill) :
    Sub.ChildExecPath.ForkWord 0x44e018 Sub.ChildExecPath.pathAddress := by
  intro h s w inv sel pc
  have holds := Row.holds engineRow engineRow_closed (fun _ m => by simp [engineRow] at m)
    (engine_calls spill) (fun _ m => by simp [engineRow] at m) inv
  have rip : (ThreadContext.capture s).RIP.toNat = 0x400214 := by
    change s.RIP.toNat = 0x400214; rw [pc]; rfl
  obtain ⟨h0, e0, w0, rest, i, split, inv0, dec, sel0, anch, _, bytes, _, _⟩ :=
    holds (ThreadContext.capture s) (Or.inl (Control.activeContext sel.1 sel.2))
      ⟨⟨0x400200, 0x400216, []⟩, by simp [engineRow],
        by show 0x400200 ≤ (ThreadContext.capture s).RIP.toNat; omega,
        by show (ThreadContext.capture s).RIP.toNat ≤ 0x400216; omega, List.nil_prefix⟩
  have pc0 : e0.before.RIP = 0x400ae9 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp only [engineRow, List.mem_singleton] at mem
      subst mem
      change 0x400ae9 ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ 0x400ae9 at hi
      exact BitVec.eq_of_toNat_eq (by rw [show (0x400ae9 : BitVec 64).toNat = 0x400ae9 from rfl]; omega)
    · simp [engineRow] at mem
  have step0 := Pid1Entries.Phase.anchor_step inv split dec
  obtain ⟨effect, ext⟩ := Census.F400980P0.row400ae9.step inv0.endpoint.refined.machine sel0 pc0 step0
  have write : memLoad e0.after.external 0x44e018 64 = 0x407105 := effect.writes
  have w0' : WordAt e0.after 0x44e018 0x407105 :=
    WordAt.of_bss_load (addr := 0x44e018) (val := 0x407105) inv0.endpoint.refined.machine sel0
      (by rw [ext]) (by decide) (by decide) write
  refine ⟨w0'.1, w0'.2.1, fun j small => ?_⟩
  rw [bytes _ (by rw [engineRow_Q]; unfold EngineCalls.EngineWord; omega), w0'.2.2 j small]

end Sub.Kept
end ProvableZdr.Gate.Proof

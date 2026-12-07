import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackStep
import ProvableZdr.Gate.Census.Prov.PointerFrame
import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoRbx
import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoSeal
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSaved
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoRegisterPlacement

/-! # `cryptoCallApart` from the output registers

Copy of the fresh check of `cryptoCallApart`, verbatim in namespace `Sub.Pid1Stack.ClaimsJCopy`.
It proves `Census.Pid1StackCopy.CryptoCallApart` from one premise, `CryptoOutputRegisters`: the
output pointer and length register values at the measured crypto CALL PCs other than `0x401547`
(whose placement is `placement_401547`). The source facts supply those registers through the kept
rows and the seal pointer restoration proof. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Stack.ClaimsJCopy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs CallSetup Census
open Sub.Pid1Stack

/-- The per-row table check. -/
def rowOk (pc : Nat) : Bool :=
  match outputObject pc with
  | none => false
  | some o =>
    objOk pc o &&
    (match objStart o with
     | some lo => decide ((rspIn pc).2 ≤ lo)
     | none => false) &&
    (match topSpec pc with
     | .offs _ => true
     | _ => false) &&
    !isPhasePro pc && decide ((rspIn pc).2 ≤ 0x447fd8)

set_option maxRecDepth 8192 in
theorem rows_ok : ReleasePC.cryptoCalls.all (fun row => rowOk row.1) = true := by
  decide +kernel

theorem facts_of_rowOk {pc : Nat} (ok : rowOk pc = true) :
    ∃ o lo ds, outputObject pc = some o ∧ objOk pc o = true ∧ objStart o = some lo ∧
      (rspIn pc).2 ≤ lo ∧ topSpec pc = .offs ds ∧ isPhasePro pc = false ∧ (rspIn pc).2 ≤ 0x447fd8 := by
  unfold rowOk at ok
  cases hout : outputObject pc with
  | none => rw [hout] at ok; cases ok
  | some o =>
    rw [hout] at ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨obj, st⟩, top⟩, pro⟩, r12⟩ := ok
    cases hst : objStart o with
    | none => rw [hst] at st; cases st
    | some lo =>
      rw [hst] at st
      cases htop : topSpec pc with
      | free => rw [htop] at top; cases top
      | empty => rw [htop] at top; cases top
      | offs ds =>
        exact ⟨o, lo, ds, rfl, obj, hst, of_decide_eq_true st, rfl, pro, r12⟩

/-- The remaining gap: the output placement at the crypto CALLs other than `0x401547`, under the
claim's own hypotheses. -/
def CryptoOutputPlacement : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → MachineInv s → StackSwitchR12 h s →
    LiveFrames h s → Sub.Pid1Stack.Pid1Frames h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1Frames pre x.before) →
    Control.selected s → Control.GateInstruction s → s.RIP ≠ 0x401547 →
    Engine.step P s (.run i) = .next u es →
    ∀ im ret, CryptoCall im ⟨s, .run i, u, es⟩ ret → OutputInObject h s u im

/-- The gap in register form, under the claim's own hypotheses. -/
def CryptoOutputRegisters : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → MachineInv s → StackSwitchR12 h s →
    LiveFrames h s → Sub.Pid1Stack.Pid1Frames h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1Frames pre x.before) →
    Control.selected s → Control.GateInstruction s → s.RIP ≠ 0x401547 →
    Engine.step P s (.run i) = .next u es →
    ∀ im ret, CryptoCall im ⟨s, .run i, u, es⟩ ret → RegsAt s

/-- `CryptoOutputRegisters` with the source facts as one more hypothesis: the form
the kept-since rows prove (`cryptoOutputRegisters_of`), and the one `cryptoCallApart` needs. -/
def CryptoOutputRegistersSrc : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → MachineInv s → StackSwitchR12 h s →
    LiveFrames h s → Sub.Pid1Stack.Pid1Frames h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1Frames pre x.before) →
    Control.selected s → Control.GateInstruction s → s.RIP ≠ 0x401547 →
    Engine.step P s (.run i) = .next u es →
    ∀ im ret, CryptoCall im ⟨s, .run i, u, es⟩ ret → RegsAt s

theorem placement_of_src (regs : CryptoOutputRegistersSrc) : CryptoOutputPlacement := by
  intro h s w i u es inv src mi ss live frames arch active gate ne step im ret call
  exact placement_of_regsAt inv call ne (regs inv src mi ss live frames arch active gate ne step im ret call)

/-! ## The claim from the placement -/

private theorem slot_add_toNat {f : CallFrame} {j : Nat} (hj : j < 8) (lt : f.slot.toNat + 8 < 2 ^ 64) :
    (f.slot + BitVec.ofNat 64 j).toNat = f.slot.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem cryptoCallApart_of_placement (place : CryptoOutputPlacement) :
    Census.Pid1StackCopy.CryptoCallApart := by
  intro h s w i u es inv src mi ss live frames arch active gate step im ret call
  have k := keepCtx_of inv frames arch active
  have rowAt := List.all_eq_true.mp rows_ok _ call.call
  dsimp only at rowAt
  obtain ⟨o, lo, ds, hout, hobj, hst, hlo, hds, hpro, hr12⟩ := facts_of_rowOk rowAt
  have inObj : OutputInObject h s u im := by
    by_cases p : s.RIP = 0x401547
    · exact placement_401547 inv call p
    · exact place inv src mi ss live frames arch active gate p step im ret call
  obtain ⟨a0, at0, inside⟩ := inObj o hout
  have a0eq : a0 = lo := objStart_at hst at0
  have sound := objOk_sound k hobj at0
  have sp : (u.regValue .rsp).toNat + 8 = (s.regValue .rsp).toNat := call.stack
  have inside' : ∀ x, CryptoBridge.inRange (im.output u) x → a0 ≤ x ∧ x < a0 + o.capacity := inside
  have rsp := k.rsp
  change (rspIn s.RIP.toNat).1 ≤ (s.regValue .rsp).toNat ∧ (s.regValue .rsp).toNat ≤ (rspIn s.RIP.toNat).2
    at rsp
  intro a prot
  dsimp only at prot ⊢
  rcases prot with (⟨f, mem, j, hj, rfl⟩ | ⟨⟨f, mem, _, slot⟩, j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · -- a live return slot of `h`
    obtain ⟨_, _, _, _, slotEq⟩ := k.frames f mem
    have lt : f.slot.toNat + 8 < 2 ^ 64 := by
      rw [slotEq]; exact (stackPtr f.edge.before).isLt
    have eqA := slot_add_toNat hj lt
    obtain ⟨d, _, above⟩ := k.above hds f mem
    change (s.regValue .rsp).toNat + d ≤ f.slot.toNat at above
    refine ⟨by rw [eqA]; omega, fun inr => ?_⟩
    have g : Guarded (callStack h) s.RIP.toNat (f.slot + BitVec.ofNat 64 j).toNat :=
      .inl ⟨f, mem, by rw [eqA]; omega, by rw [eqA]; omega⟩
    have := inside' _ inr
    rcases sound _ g with c | c <;> omega
  · -- `gate_phase`'s save area (40 bytes from the saved `%r12`)
    refine ⟨by omega, fun inr => ?_⟩
    have g : Guarded (callStack h) s.RIP.toNat (0x447fd0 + j) :=
      .inr ⟨⟨f, mem, by rw [slot]; rfl⟩, hpro, by omega, by omega⟩
    have := inside' _ inr
    rcases sound _ g with c | c <;> omega
  · -- the CALL's own return slot
    refine ⟨by omega, fun inr => ?_⟩
    have := inside' _ inr
    omega

theorem cryptoCallApart_of_src (regs : CryptoOutputRegistersSrc) :
    Census.Pid1StackCopy.CryptoCallApart :=
  cryptoCallApart_of_placement (placement_of_src regs)

/-! ## The registers from the rows

`cryptoOutputRegisters_of` proves `CryptoOutputRegistersSrc` CALL by CALL from the kept-since rows of
`KfSigkill.CryptoRegs` (`regs_<pc>`), with `rbx` at the session-pointer `lea`s from
`KfSigkill.CryptoRbx.rbxAnchors` and `r8` at `gcm_seal`'s CALL from `KfSigkill.CryptoSeal.sealR8_of`.
Its one premise is `KfSigkill.CryptoSeal.SealR15`, the value `r15 = 0x5510f1` at `0x403aaa`
after the cleanup return and the spill reload paths meet. The proof uses the supplied source facts. -/

open KfSigkill in
theorem cryptoOutputRegisters_of (r15 : CryptoSeal.SealR15) : CryptoOutputRegistersSrc := by
  intro h s w i u es inv src mi ss live frames arch active gate ne step im ret call
  exact regsAt_of_call CryptoRbx.rbxAnchors r15 inv src call ne

end ProvableZdr.Gate.Proof.Sub.Pid1Stack.ClaimsJCopy

namespace ProvableZdr.Gate.Proof.Sub.Pid1Stack

/-- The register rows and restored seal pointer at the measured crypto CALLs. -/
theorem cryptoOutputRegistersSrc : ClaimsJCopy.CryptoOutputRegistersSrc :=
  ClaimsJCopy.cryptoOutputRegisters_of KfSigkill.SealRestore.header

/-- A crypto CALL leaves the caller's protected bytes and its own return slot above the callee's
stack and outside the call's output buffer. -/
theorem cryptoCallApart : Census.Pid1StackCopy.CryptoCallApart :=
  ClaimsJCopy.cryptoCallApart_of_src cryptoOutputRegistersSrc

end ProvableZdr.Gate.Proof.Sub.Pid1Stack

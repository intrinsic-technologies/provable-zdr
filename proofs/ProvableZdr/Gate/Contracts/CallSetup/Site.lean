import ProvableZdr.Gate.Contracts.CallSetup.Call
import ProvableZdr.Gate.Proof.Control

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs

private abbrev disp : BitVec 32 := 0xffd004a4

private theorem secretCode : ∀ x ∈ codeRange 0x401547 (encodeCallRel32 disp), x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x1547 5
  all_goals decide +kernel

private noncomputable def location : Control.Location :=
  ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 31, 171, Img.Fn.f_4011a0.b31 Img.place_f_4011a0⟩

private theorem locate_secret : Control.locate 0x401547 = some location := by kernel_rfl

/-- Extract the direct-CALL guard from this instruction in its certified block. -/
private theorem secretPush {s : KernelState} (gate : Control.GateInstruction s) (pc : s.RIP = 0x401547)
    (i : StepInputs) : ForAllInputs (DataPushPre s.RIP) (attemptState s i.bits) := by
  have loc : Control.locate s.RIP = some location := pc.symm ▸ locate_secret
  have guard := gate.pre loc i
  have placed : Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 171 = 0x401547 := rfl
  rw [pc, ← placed]
  exact ((guard.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (pc.trans placed.symm)).1)

theorem active {e im ret} (call : CryptoCall im e ret) : Control.selected e.before := by
  obtain ⟨_, _, ref, _, _⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  exact ⟨ref.selected, by rw [pid]; exact ref.user⟩

structure Push (e : Edge) : Prop where
  registers : ∀ g : Syntax.Reg, g ≠ .rsp → reg e.after g = reg e.before g
  df : e.after.RFLAGS.DF = e.before.RFLAGS.DF
  tables : e.after.external = {e.before.external with backing := e.after.external.backing}
  store : e.after.external = memStore e.before.external (pushAddr e.before) (BitVec.add (n := 64) e.before.RIP 5)

/-- The architectural effect preserves the gate's arguments and all kernel
tables across a near CALL; its only memory write pushes the continuation. -/
theorem push_of_effect {e : Edge} {disp : BitVec 32} :
    let eff := @callEffect KernelData (fun _ => branchTarget e.before.RIP 5 (disp.signExtend 64))
      (BitVec.add (n := 64) e.before.RIP 5) e.before
    eff.Holds e.before e.after →
    e.after.external = (applyWrites e.before eff.writes).external → Push e := by
  intro eff effect store
  dsimp only [eff] at effect store
  constructor
  · intro g other
    have keep (n : BitVec 5) (ne : n ≠ 4#5) :
        e.after.GPR[gprIndex n] = e.before.GPR[gprIndex n] := by
      exact effect.agrees.agree (.reg n) (by simp [ne]) rfl
    apply congrArg BitVec.toNat
    cases g
    · exact keep 0 (by decide)
    · exact keep 1 (by decide)
    · exact keep 2 (by decide)
    · exact keep 3 (by decide)
    · contradiction
    · exact keep 5 (by decide)
    · exact keep 6 (by decide)
    · exact keep 7 (by decide)
    · exact keep 8 (by decide)
    · exact keep 9 (by decide)
    · exact keep 10 (by decide)
    · exact keep 11 (by decide)
    · exact keep 12 (by decide)
    · exact keep 13 (by decide)
    · exact keep 14 (by decide)
    · exact keep 15 (by decide)
  · have keep := effect.agrees.agree .df (by simp) rfl
    change dfBit e.after.RFLAGS = dfBit e.before.RFLAGS at keep
    exact keep
  · obtain ⟨b, old⟩ := effect.agrees.grow
    exact old.trans (by rw [old])
  · exact store.trans (pushEffect_applyWrites_external _ _ _ _)

/-- The exact memory write and the argument registers across the measured secret-key CALL. -/
theorem secretPushFrame {e im ret h} (m : Control.MachineControl h e.before)
    (call : CryptoCall im e ret) (pc : e.before.RIP = 0x401547) : Push e := by
  have selected := active call
  have gate := m.gateAt selected (by rw [pc]; decide) (by rw [pc]; decide)
  obtain ⟨effect, store⟩ := call_effect (disp := disp) call (by rw [pc]; decide)
    (gate.ready (by rw [pc]; decide +kernel)) (pc.symm ▸ m.fetch selected secretCode)
    (secretPush gate pc)
  exact push_of_effect effect store

end ProvableZdr.Gate.Proof.CallSetup

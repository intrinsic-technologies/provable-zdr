import ProvableZdr.Gate.CryptoBridge.Projected
import ProvableZdr.Gate.CryptoBridge.Footprint
import LinuxUserProofs.Step.Models
import X86Proofs.Instructions.Push.Triple

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge

/-- A register PUSH, with its actual encoding and the register selected by that encoding. -/
inductive Save where
  | short (op : UInt8) (valid : PushOpcode op)
  | rex (rexByte op : UInt8) (validPrefix : RexPrefix rexByte.toBitVec) (valid : PushOpcode op)

def Save.bytes : Save → List UInt8
  | .short op _ => [op]
  | .rex rexByte op _ _ => [rexByte, op]

def Save.source : Save → BitVec 5
  | .short op _ => gprNumber 0 0 (opcodeReg op)
  | .rex rexByte op _ _ => gprNumber 0 (rexB rexByte.toBitVec) (opcodeReg op)

def Save.effect {σ : Type} [PhysicalMemory σ] (x : Save) (pc : BitVec 64) :
    X86.State σ → Effect := pushR64Effect pc x.bytes.length x.source

private theorem Save.rules {σ : Type} [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (x : Save) (pc : BitVec 64) :
    StepEffect (σ := σ) (DataPushPre pc) (codeRange pc x.bytes) (x.effect pc) ∧
    StepExact (σ := σ) (DataPushPre pc) (codeRange pc x.bytes) (x.effect pc) := by
  cases x with
  | short op ok => exact ⟨push_r64_effect_step_data pc op ok, push_r64_effect_exact_data pc op ok⟩
  | rex b op hb ho => exact ⟨push_r64_rex_effect_step_data pc b op hb ho,
                              push_r64_rex_effect_exact_data pc b op hb ho⟩

/-- A concrete register save on both machines, with its full evaluated write list. The
unchanged live flags can differ from flags outside the caller's selected set. -/
theorem Save.paired_effect [Bindings] {r : RamState} {s : KernelState} {tid watch flags inside}
    (x : Save) (pc : BitVec 64) (i : StepInputs)
    (bare : ReadyToStep r) (bareCode : CodeIn (codeRange pc x.bytes) r) (barePre : DataPushPre pc r)
    (ref : KernelData.UserExecution s.external tid) (selected : s.external.userExecution? tid = some ref)
    (before : Ascon.AtCPU watch r s) (flagEq : SameFlags flags r s)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (code : CodeIn (codeRange pc x.bytes) s)
    (pre : ForAllInputs (DataPushPre pc) (attemptState s i.bits))
    (allowed : Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (bound : ∀ a, (Component.mem (pushAddr s) 8).Covers a → inside a.toNat)
    (watched : ∀ a, (Component.mem (pushAddr s) 8).Covers a → NoWriteAlias watch (Memory.space s.external) a)
    (outside : ∀ a : BitVec 64, ¬ inside a.toNat → ∀ w, (Component.mem (pushAddr s) 8).Covers w →
      NoWriteAlias (· = a) (Memory.space s.external) w) :
    ∃ t u, Machine.step r = some (.next t) ∧ Ordinary tid s i u ∧ Ascon.AtCPU watch t u ∧
      ReadyToStep t ∧ ReadyToStepAt 0 false u ∧ SameFlags flags t u ∧
      (x.effect pc r).Holds r t ∧ (x.effect pc (attemptState s i.bits)).Holds s u ∧
      FootprintFrame (x.effect pc (attemptState s i.bits)).writes inside s u := by
  let a := attemptState s i.bits
  have g : r.GPR = a.GPR := before.regs
  have slot : pushAddr r = pushAddr a := congrArg (fun rg => rg[gprIndex 4] - (8 : BitVec 64)) g
  have val : (Operand.reg x.source : Operand 64).read r = (Operand.reg x.source : Operand 64).read a :=
    congrArg (fun rg => rg[gprIndex x.source]) g
  have eq : x.effect pc r = x.effect pc a := by
    simp only [Save.effect, pushR64Effect, pushEffect, slot, val]
  have common : ProjectedEffects flags r s (x.effect pc r) (x.effect pc a) :=
    ⟨rfl, congrArg Effect.writes eq, fun f live => ⟨_, rfl, congrArg some (flagEq f live).symm⟩⟩
  have covering {c : Component} (member : c ∈ (x.effect pc a).components)
      {b} (h : c.Covers b) : (Component.mem (pushAddr s) 8).Covers b := by
    change c ∈ (pushR64Effect pc x.bytes.length x.source a).components at member
    rw [pushR64Effect_components] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases h
    · exact h
    · cases h
  obtain ⟨t, u, rs, us, obs, rt, ru, fs, ramRule, rule, _, store⟩ :=
    paired_step_projected (x.rules pc).1 (x.rules pc).2 bare bareCode barePre ref selected before i ready
      (.of_models (by intros; exact (x.rules pc).1) _ _) (.of_models (by intros; exact (x.rules pc).2) _ _)
      code pre allowed common (by
        intro w hw
        simp only [Save.effect, pushR64Effect, pushEffect, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Operand.full_reg _
        · exact (Operand.full_mem (n := 64) _).2 (by decide)) (by
        intro w hw b hit
        rw [eq] at hw
        exact watched b (covering (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)) hit))
  exact ⟨t, u, rs, us, obs, rt, ru, fs, ramRule, rule,
    .of_effect rule store (fun _ m b hit => bound b (covering m hit))
      (fun a out _ m w hit => outside a out w (covering m hit))⟩

/-- The exact successor PC and stack pointer used by the next prologue instruction. -/
theorem Save.progress {σ : Type} [PhysicalMemory σ] [MemoryLayout σ] (x : Save) {pc : BitVec 64}
    {s u : X86.State σ} (rule : (x.effect pc s).Holds s u) :
    u.RIP = pc + BitVec.ofNat 64 x.bytes.length ∧ stackPtr u = pushAddr s := by
  refine ⟨rule.rip, ?_⟩
  exact rule.writes.1

end ProvableZdr.Gate.CryptoBridge

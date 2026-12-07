import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfDirState
import ProvableZdr.Llama2c.Img.Evals447
import ProvableZdr.Llama2c.Img.Evals464

/-! The conversion jump table dispatches the format byte X to block 245. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

private theorem xPC : place_vfscanf.pc Fn.vfscanf.code 316 = 0x40f841#64 := by decide +kernel
private theorem xRel : (place_vfscanf.rel32 Fn.vfscanf.code 12).signExtend 64 = 0x5000#64 := by decide +kernel
private theorem xLookup {n : Nat} (a : Vector (Fin n) Reg.count) :
    @List.lookup _ _ (instBEqOfDecidableEq (α := Nat)) 0x40ff33
      (tableEdges place_vfscanf Fn.vfscanf.code [255, 268, 245, 145, 277, 285, 276] a) = some ⟨.local 245, a⟩ := by
  rfl

private noncomputable abbrev base109 (π : Placement) := π.pc Fn.vfscanf.code 316 + 7 +
  (π.rel32 Fn.vfscanf.code 12).signExtend 64
private noncomputable abbrev addr109 (π : Placement) (v : Regs) := base109 π + (Value.get 64 v[0] <<< 2)
private noncomputable abbrev target109 (π : Placement) (m : KernelData) (v : Regs) :=
  (memLoad m (addr109 π v) 32).signExtend 64 + base109 π

theorem_by guard109Eval (π : Placement) (v : Regs) (m : KernelData) (rd : Readable m (addr109 π v) 4)
    (low : (target109 π m v).toNat < Memory.userLimit) :
    (Fn.vfscanf.b109 π).eval (dialect image.code) v m = _ := by
  dsimp only [target109, addr109, base109] at rd low
  rw [Fn.vfscanf.b109_eval, ite_eq_left rd, ite_eq_left low]

theorem_by jump109Eval (π : Placement) (v : Regs) (m : KernelData) (rd : Readable m (addr109 π v) 4)
    (low : (target109 π m v).toNat < Memory.userLimit)
    (edge : ∀ {n} (a : Vector (Fin n) Reg.count),
      @List.lookup _ _ (instBEqOfDecidableEq (α := Nat)) ((dialect (σ := KernelData) image.code).key ⟨64, target109 π m v⟩)
        (tableEdges π Fn.vfscanf.code [255, 268, 245, 145, 277, 285, 276] a) = some ⟨.local 245, a⟩) :
    (Fn.vfscanf.b109 π).eval (dialect image.code) v m = _ := by
  refine (guard109Eval π v m rd low).trans ?_
  dsimp only [target109, addr109, base109] at edge
  simp only [edge]
  rfl

private noncomputable abbrev base282 (π : Placement) := π.pc Fn.vfscanf.code 848 + 7 +
  (π.rel32 Fn.vfscanf.code 33).signExtend 64
private noncomputable abbrev addr282 (π : Placement) (v : Regs) := base282 π + (Value.get 64 v[1] <<< 2)
private noncomputable abbrev target282 (π : Placement) (m : KernelData) (v : Regs) :=
  (memLoad m (addr282 π v) 32).signExtend 64 + base282 π

theorem_by guard282Eval (π : Placement) (v : Regs) (m : KernelData) (rd : Readable m (addr282 π v) 4)
    (low : (target282 π m v).toNat < Memory.userLimit) :
    (Fn.vfscanf.b282 π).eval (dialect image.code) v m = _ := by
  dsimp only [target282, addr282, base282] at rd low
  rw [Fn.vfscanf.b282_eval, ite_eq_left rd, ite_eq_left low]

theorem_by jump282Eval (π : Placement) (v : Regs) (m : KernelData) (rd : Readable m (addr282 π v) 4)
    (low : (target282 π m v).toNat < Memory.userLimit)
    (edge : ∀ {n} (a : Vector (Fin n) Reg.count),
      @List.lookup _ _ (instBEqOfDecidableEq (α := Nat)) ((dialect (σ := KernelData) image.code).key ⟨64, target282 π m v⟩)
        (tableEdges π Fn.vfscanf.code [251, 252, 253, 254, 262] a) = some ⟨.local 251, a⟩) :
    (Fn.vfscanf.b282 π).eval (dialect image.code) v m = _ := by
  refine (guard282Eval π v m rd low).trans ?_
  dsimp only [target282, addr282, base282] at edge
  simp only [edge]
  rfl

private theorem hhBase : place_vfscanf.pc Fn.vfscanf.code 848 +
    (7#64 + (place_vfscanf.rel32 Fn.vfscanf.code 33).signExtend 64) = 0x414940#64 := by decide +kernel
private theorem hhLookup {n : Nat} (a : Vector (Fin n) Reg.count) :
    @List.lookup _ _ (instBEqOfDecidableEq (α := Nat)) 0x40ff96
      (tableEdges place_vfscanf Fn.vfscanf.code [251, 252, 253, 254, 262] a) = some ⟨.local 251, a⟩ := by rfl

theorem_by vfHHEval (v : Regs) (m : KernelData) (idx : Value.get 64 v[1] = 0#64) (tab : TableAt m) :
    (Fn.vfscanf.b282 place_vfscanf).eval (dialect image.code) v m = _ := by
  have base : base282 place_vfscanf = 0x414940#64 := hhBase
  have addr : addr282 place_vfscanf v = 0x414940#64 := by simp only [addr282, idx, base]; decide
  have target : target282 place_vfscanf m v = 0x40ff96#64 := by
    simp only [target282, addr, tab.jumpHH, base]; decide
  exact jump282Eval place_vfscanf v m (by rw [addr]; exact tab.jumpHHRead) (by rw [target]; decide)
    (fun a => by simp only [dialectKey, target, value_get_mk, BitVec.reduceToNat]; exact hhLookup a)

/-- The selected edge preserves the registers used by the integer scan. -/
theorem vfJumpX {c : VfCall} {B p : BitVec 64} {d : BitVec 8} {s : SF} {v : Regs} {m : KernelData}
    {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (h : VfWidth c B p d s v m) (tab : TableAt m) (idx : Value.get 64 v[0] = 23#64)
    (k : ∀ v', VfWidth c B p d s v' m →
      Runs Bk ⟨"vfscanf", 245, 0, ⟨v', Fn.vfscanf.b245 place_vfscanf, m⟩, []⟩ Q) :
    Runs (20 + Bk) ⟨"vfscanf", 109, 0, ⟨v, Fn.vfscanf.b109 place_vfscanf, m⟩, []⟩ Q := by
  have disp : BitVec.signExtend 64 4294948587#32 = 18446744073709532907#64 := by decide
  have addr : addr109 place_vfscanf v = 4278436#64 := by simp only [addr109, base109, idx, xPC, xRel]; decide
  have target : target109 place_vfscanf m v = 0x40ff33#64 := by simp only [target109, addr, tab.jumpX, disp, base109, xPC, xRel]; decide
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, jump109Eval place_vfscanf v m (by rw [addr]; exact tab.jumpXRead) (by rw [target]; decide)
      (fun a => by simp only [dialectKey, target, value_get_mk, BitVec.reduceToNat]; exact xLookup a)]
    simp only [Edge.eval, Thread.transfer_jump_local, Thread.enter_of_func lookupVf, Fn.vfscanf.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  · apply k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.fr, h.live, h.st, h.locals⟩
    all_goals try simp only [savedControls]
    all_goals call_norm
    all_goals first | exact h.r3 | exact h.r4 | exact h.r5 | exact h.r12 | exact h.r14 | exact h.r15 | exact h.df | exact h.ctl
  · decide

end ProvableZdr.Llama2c.Musl.Fmt.Scan

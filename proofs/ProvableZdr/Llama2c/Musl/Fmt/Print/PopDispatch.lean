import ProvableZdr.Llama2c.Musl.Fmt.Scan.Uflow
import ProvableZdr.Llama2c.Musl.Fmt.Print.Spec
import ProvableZdr.Llama2c.Img.Evals252

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.CFG.Values.select

set_option maxRecDepth 8192 in
theorem lookupPop : image.func "pop_arg" = some (Fn.pop_arg.ir place_pop_arg) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.pop_arg.fn, place_pop_arg⟩)
    (i := entries.findIdx (fun e => e.fn.name == "pop_arg")) rfl

noncomputable abbrev popBlock (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"pop_arg", b, 0, ⟨v, body place_pop_arg, m⟩, []⟩

def popTarget : ArgKind → Nat
  | .pointer => 26
  | .int => 2

noncomputable def popBody : ArgKind → Placement → Body KernelData
  | .pointer => Fn.pop_arg.b26
  | .int => Fn.pop_arg.b2

private theorem loadPC : place_pop_arg.pc Fn.pop_arg.code 4 = 0x40905e#64 := by decide +kernel
private theorem loadRel : place_pop_arg.rel32 Fn.pop_arg.code 0 = 0xaa43#32 := by decide +kernel
private theorem ptrBlock : (place_pop_arg.blockAddr Fn.pop_arg.code 26).toNat = 0x409159 := by decide +kernel
private theorem intBlock : (place_pop_arg.blockAddr Fn.pop_arg.code 2).toNat = 0x40906e := by decide +kernel

private theorem popBase : place_pop_arg.pc Fn.pop_arg.code 4 + BitVec.ofNat 64 7 +
    (place_pop_arg.rel32 Fn.pop_arg.code 0).signExtend 64 = 0x413aa8#64 := by
  rw [loadPC, loadRel]; decide
private theorem edges26 {n : Nat} (a : Vector (Fin n) Reg.count) :
    (tableEdges place_pop_arg Fn.pop_arg.code [26, 2, 6, 10, 14, 18, 22, 30, 34] a).lookup 0x409159 =
      some ⟨.local 26, a⟩ := by simp only [tableEdges, List.map, List.lookup_cons, ptrBlock, Nat.reduceBEq]
private theorem edges2 {n : Nat} (a : Vector (Fin n) Reg.count) :
    (tableEdges place_pop_arg Fn.pop_arg.code [26, 2, 6, 10, 14, 18, 22, 30, 34] a).lookup 0x40906e =
      some ⟨.local 2, a⟩ := by simp only [tableEdges, List.map, List.lookup_cons, ptrBlock, intBlock, Nat.reduceBEq]

/-- The calling core keeps its count, precision state and width in caller-saved registers. -/
structure PopRegs (v w : Regs) : Prop where
  r8 : w[8] = v[8]
  r9 : w[9] = v[9]
  r10 : w[10] = v[10]
  r11 : w[11] = v[11]

theorem PopRegs.trans {a b c} (ab : PopRegs a b) (bc : PopRegs b c) : PopRegs a c :=
  ⟨bc.r8.trans ab.r8, bc.r9.trans ab.r9, bc.r10.trans ab.r10, bc.r11.trans ab.r11⟩

private theorem start {v : Regs} (m : KernelData) (k : ArgKind)
    (tag : (word v 6).setWidth 32 = BitVec.ofNat 32 k.code) :
    ∃ w, (popBlock 0 Fn.pop_arg.b0 v m).blockStep image = .next (popBlock 1 Fn.pop_arg.b1 w m) ∧
      Keep v w ∧ PopRegs v w ∧ w[22] = v[22] ∧ word w 0 = word v 2 ∧ w[7] = v[7] ∧
      word w 6 = BitVec.ofNat 64 (k.code - 9) := by
  unfold word at tag
  cases k <;> (
    dsimp only [ArgKind.code] at tag ⊢
    refine ⟨?_, ?edge, ?_⟩
    case edge =>
      rw [Thread.blockStep_enter lookupPop, Fn.pop_arg.b0_eval]
      scan_simp [tag, Refine.cmpSpec_lt, Refine.cmpSpec_ge, Thread.enter_of_func lookupPop, Fn.pop_arg.ir]
      rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl⟩, rfl, rfl, rfl, rfl⟩)

private theorem preserveControls {v w : Regs} (fs : w[53] = v[53]) (mx : w[39] = v[39]) :
    savedControls w = savedControls v := by simp only [savedControls, fs, mx]

local macro "kept_pop " i:num : tactic => `(tactic| (
  rw [Values.getElem_select]
  with_unfolding_all change ((_ : Vector Value 63)[$i]) = _
  simp (disch := decide) only [Vector.getElem_push_lt]))

private theorem evalJump (cm : X86.UserProcess.CodeMap) (π : Placement) (v : Regs) (m : KernelData)
    (b : Nat) (base offset : BitVec 64) (displacement : BitVec 32)
    (pc : π.pc Fn.pop_arg.code 4 + 7 + (π.rel32 Fn.pop_arg.code 0).signExtend 64 = base)
    (idx : v[6].get 64 <<< 2 = offset) (read : Readable m (base + offset) 4)
    (entry : memLoad m (base + offset) 32 = displacement)
    (low : (displacement.signExtend 64 + base).toNat < Memory.userLimit)
    (found : ∀ a : Vector (Fin 63) Reg.count,
      (tableEdges π Fn.pop_arg.code [26,2,6,10,14,18,22,30,34] a).lookup (displacement.signExtend 64 + base).toNat =
        some ⟨.local b, a⟩) :
    ∃ w : Regs, (Fn.pop_arg.b1 π).eval (dialect cm) v m = .jump ⟨.local b,w,m⟩ ∧
      Keep v w ∧ PopRegs v w ∧ w[22] = v[22] ∧ w[0] = v[0] ∧ w[7] = v[7] := by
  rw [Fn.pop_arg.b1_eval]
  simp only [pc, idx, read, entry, low, ↓reduceIte, dialectKey, value_get_mk, found, Edge.eval]
  refine ⟨_,rfl,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · kept_pop 3
  · kept_pop 4
  · kept_pop 5
  · kept_pop 12
  · kept_pop 13
  · kept_pop 14
  · kept_pop 15
  · apply preserveControls
    · kept_pop 53
    · kept_pop 39
  · kept_pop 8
  · kept_pop 9
  · kept_pop 10
  · kept_pop 11
  · kept_pop 22
  · kept_pop 0
  · kept_pop 7

private theorem jump {v : Regs} {m : KernelData} (k : ArgKind)
    (idx : word v 6 = BitVec.ofNat 64 (k.code - 9))
    (read : Readable m k.entry 4) (entry : memLoad m k.entry 32 = k.displacement) :
    ∃ w, (popBlock 1 Fn.pop_arg.b1 v m).blockStep image = .next (popBlock (popTarget k) (popBody k) w m) ∧
      Keep v w ∧ PopRegs v w ∧ w[22] = v[22] ∧ w[0] = v[0] ∧ w[7] = v[7] := by
  have dest : k.displacement.signExtend 64 + 0x413aa8#64 = k.target := by
    rw [BitVec.add_comm]; exact (argument_dispatch k).2
  have off : v[6].get 64 <<< 2 = BitVec.ofNat 64 (4*(k.code-9)) := by
    change word v 6 <<< 2 = _; rw [idx]; cases k <;> decide
  have low : k.target.toNat < Memory.userLimit := by cases k <;> decide
  have found (a : Vector (Fin 63) Reg.count) :
      (tableEdges place_pop_arg Fn.pop_arg.code [26,2,6,10,14,18,22,30,34] a).lookup k.target.toNat =
        some ⟨.local (popTarget k),a⟩ := by cases k with
    | pointer => exact edges26 a
    | int => exact edges2 a
  obtain ⟨w,step,kept,live,df,ax,di⟩ := evalJump image.code place_pop_arg v m (popTarget k) _ _ _ popBase off read entry
      (by rw [dest]; exact low) (fun a => by rw [dest]; exact found a)
  refine ⟨w,?_,kept,live,df,ax,di⟩
  rw [Thread.blockStep_enter lookupPop, step, Thread.transfer_jump_local, Thread.enter_of_func lookupPop]
  cases k <;> rfl

/-- Execute the checked rel32 dispatch to the register-argument loader. -/
theorem popDispatch (c : Call) (k : ArgKind) (tag : (word c.args 6).setWidth 32 = BitVec.ofNat 32 k.code)
    (read : Readable c.mem k.entry 4) (entry : memLoad c.mem k.entry 32 = k.displacement) :
    ∃ v, StepsLe image 10 (popBlock 0 Fn.pop_arg.b0 c.args c.mem) (popBlock (popTarget k) (popBody k) v c.mem) ∧
      Keep c.args v ∧ PopRegs c.args v ∧ v[22] = c.args[22] ∧ word v 0 = word c.args 2 ∧ word v 7 = word c.args 7 := by
  obtain ⟨v, a, ka, liveA, da, ax, di, idx⟩ := start c.mem k tag
  obtain ⟨w, b, kb, liveB, db, bx, bi⟩ := jump k idx read entry
  exact ⟨w, (StepsLe.blockAt lookupPop a (by decide : max 1 (Fn.pop_arg.counts 0).length ≤ 5)).trans
    (StepsLe.blockAt lookupPop b (by decide : max 1 (Fn.pop_arg.counts 1).length ≤ 5)),
    ka.trans kb, liveA.trans liveB, db.trans da, (congrArg (Value.get 64) bx).trans ax, congrArg (Value.get 64) (bi.trans di)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

import ProvableZdr.Llama2c.Musl.Fmt.Print.PopDispatch
import ProvableZdr.Llama2c.Musl.Fmt.Print.Walk
import ProvableZdr.Llama2c.Img.Evals269

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.CFG.Values.select

def conversionBlock : ArgKind → Nat | .pointer => 169 | .int => 138
noncomputable def conversionBody : ArgKind → Placement → Body KernelData
  | .pointer => Fn.printf_core.b169 | .int => Fn.printf_core.b138
def conversionPC : ArgKind → BitVec 64 | .pointer => 0x409dd6 | .int => 0x409b57

private abbrev labels := [194,530,173,113,111,110,138,161,121,133,127,169,144]
private theorem pc194 : (place_printf_core.blockAddr Fn.printf_core.code 194).toNat = 0x40a00b := by decide +kernel
private theorem pc530 : (place_printf_core.blockAddr Fn.printf_core.code 530).toNat = 0x40b9c3 := by decide +kernel
private theorem pc173 : (place_printf_core.blockAddr Fn.printf_core.code 173).toNat = 0x409e2c := by decide +kernel
private theorem pc113 : (place_printf_core.blockAddr Fn.printf_core.code 113).toNat = 0x409979 := by decide +kernel
private theorem pc111 : (place_printf_core.blockAddr Fn.printf_core.code 111).toNat = 0x409956 := by decide +kernel
private theorem pc110 : (place_printf_core.blockAddr Fn.printf_core.code 110).toNat = 0x40994d := by decide +kernel
private theorem pc138 : (place_printf_core.blockAddr Fn.printf_core.code 138).toNat = 0x409b57 := by decide +kernel
private theorem pc161 : (place_printf_core.blockAddr Fn.printf_core.code 161).toNat = 0x409d2f := by decide +kernel
private theorem pc121 : (place_printf_core.blockAddr Fn.printf_core.code 121).toNat = 0x409a01 := by decide +kernel
private theorem pc133 : (place_printf_core.blockAddr Fn.printf_core.code 133).toNat = 0x409ae2 := by decide +kernel
private theorem pc127 : (place_printf_core.blockAddr Fn.printf_core.code 127).toNat = 0x409a4f := by decide +kernel
private theorem pc169 : (place_printf_core.blockAddr Fn.printf_core.code 169).toNat = 0x409dd6 := by decide +kernel

private theorem edges138 {n : Nat} (a : Vector (Fin n) Reg.count) :
    (tableEdges place_printf_core Fn.printf_core.code labels a).lookup 0x409b57 = some ⟨.local 138,a⟩ := by
  simp only [tableEdges,List.map,List.lookup_cons,pc194,pc530,pc173,pc113,pc111,pc110,pc138,Nat.reduceBEq]

private theorem edges169 {n : Nat} (a : Vector (Fin n) Reg.count) :
    (tableEdges place_printf_core Fn.printf_core.code labels a).lookup 0x409dd6 = some ⟨.local 169,a⟩ := by
  simp only [tableEdges,List.map,List.lookup_cons,pc194,pc530,pc173,pc113,pc111,pc110,pc138,pc161,pc121,pc133,pc127,pc169,Nat.reduceBEq]

private theorem basePC : place_printf_core.pc Fn.printf_core.code 339 + 7 +
    (place_printf_core.rel32 Fn.printf_core.code 3).signExtend 64 = 0x413af0#64 := by decide +kernel

local macro "kept_switch " i:num : tactic => `(tactic| (
  rw [Values.getElem_select]
  with_unfolding_all change ((_ : Vector Value 63)[$i]) = _
  simp (disch := decide) only [Vector.getElem_push_lt]))

private theorem sameControls {v w : Regs} (fs : w[53]=v[53]) (mx : w[39]=v[39]) :
    savedControls w=savedControls v := by simp only [savedControls,fs,mx]

private theorem evalSwitch (cm : X86.UserProcess.CodeMap) (π : Placement) (v : Regs) (m : KernelData)
    (b : Nat) (base offset : BitVec 64) (disp : BitVec 32)
    (pc : π.pc Fn.printf_core.code 339 + 7 + (π.rel32 Fn.printf_core.code 3).signExtend 64 = base)
    (idx : v[2].get 64 <<< 2=offset) (rd : Readable m (base+offset) 4)
    (slot : memLoad m (base+offset) 32=disp) (low : (disp.signExtend 64+base).toNat < Memory.userLimit)
    (found : ∀ a : Vector (Fin 63) Reg.count, (tableEdges π Fn.printf_core.code labels a).lookup
      (disp.signExtend 64+base).toNat = some ⟨.local b,a⟩) :
    ∃ w : Regs, (Fn.printf_core.b100 π).eval (dialect cm) v m = .jump ⟨.local b,w,m⟩ ∧
      Keep v w ∧ PopRegs v w ∧ w[22]=v[22] := by
  rw [Fn.printf_core.b100_eval]
  simp only [pc,idx,rd,slot,low,↓reduceIte,dialectKey,value_get_mk,found,Edge.eval]
  refine ⟨_,rfl,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · kept_switch 3
  · kept_switch 4
  · kept_switch 5
  · kept_switch 12
  · kept_switch 13
  · kept_switch 14
  · kept_switch 15
  · apply sameControls
    · kept_switch 53
    · kept_switch 39
  · kept_switch 8
  · kept_switch 9
  · kept_switch 10
  · kept_switch 11
  · kept_switch 22

/-- The loaded conversion letter identifies the actual signed relative target
in the switch table. String and signed decimal go to their separate blocks. -/
theorem conversionDispatch {m v} (k : ArgKind) (idx : word v 2=BitVec.ofNat 64 (k.char-65))
    (rd : Readable m (conversionWord k).addr 4)
    (slot : memLoad m (conversionWord k).addr 32 = (conversionWord k).value) :
    Walk 16 (block 100 Fn.printf_core.b100 v m) (conversionBlock k) (conversionBody k)
      (fun w m' => m'=m ∧ Keep v w ∧ PopRegs v w ∧ w[22]=v[22]) := by
  let disp : BitVec 32 := (conversionWord k).value
  have dest : disp.signExtend 64 + 0x413af0#64=conversionPC k := by
    rw [BitVec.add_comm]; exact (tableValues k).2.2
  have off : v[2].get 64 <<< 2=BitVec.ofNat 64 (4*(k.char-65)) := by
    change word v 2 <<< 2=_; rw [idx]; cases k <;> decide
  have low : (conversionPC k).toNat < Memory.userLimit := by cases k <;> decide
  have found (a : Vector (Fin 63) Reg.count) : (tableEdges place_printf_core Fn.printf_core.code labels a).lookup
      (conversionPC k).toNat=some ⟨.local (conversionBlock k),a⟩ := by
    cases k with | pointer => exact edges169 a | int => exact edges138 a
  obtain ⟨w,e,kept,live,df⟩ := evalSwitch image.code place_printf_core v m (conversionBlock k) _ _ disp basePC off rd slot
    (by rw [dest]; exact low) (fun a => by rw [dest]; exact found a)
  refine ⟨w,m,StepsLe.blockAt lookupCore ?_ (by decide),rfl,kept,live,df⟩
  rw [Thread.blockStep_enter lookupCore,e,Thread.transfer_jump_local,Thread.enter_of_func lookupCore]
  cases k <;> rfl

end ProvableZdr.Llama2c.Musl.Fmt.Print

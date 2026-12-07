import ProvableZdr.Llama2c.Main.JumpTable
import ProvableZdr.Llama2c.Basic.Release

namespace ProvableZdr.Llama2c.Main
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 24000

inductive Flag where | tokenizer | mode | temperature | seed | steps deriving DecidableEq
namespace Flag
def letter : Flag → BitVec 8
  | .tokenizer => 122 | .mode => 109 | .temperature => 116 | .seed => 115 | .steps => 110
def index (f : Flag) : BitVec 64 := (f.letter.setWidth 32 - 105).setWidth 64
def address (f : Flag) : BitVec 64 := (f.index <<< 3) + 0x413400
def target : Flag → BitVec 64
  | .tokenizer => 0x401168 | .mode => 0x401350 | .temperature => 0x4012e0 | .seed => 0x401300 | .steps => 0x401338
def label : Flag → Nat
  | .tokenizer => 10 | .mode => 40 | .temperature => 32 | .seed => 34 | .steps => 38
noncomputable def body : Flag → Body KernelData
  | .tokenizer => b10 Img.place_main | .mode => b40 Img.place_main | .temperature => b32 Img.place_main
  | .seed => b34 Img.place_main | .steps => b38 Img.place_main
def argument (f : Flag) : List UInt8 := [45,UInt8.ofNat f.letter.toNat]
end Flag

theorem releaseFlags : Spec.Llama2c.releaseArgv =
    ["runq".toUTF8.toList,"/m".toUTF8.toList,Flag.tokenizer.argument,"/t".toUTF8.toList,Flag.mode.argument,"chat".toUTF8.toList,
     Flag.temperature.argument,"0".toUTF8.toList,Flag.seed.argument,"1".toUTF8.toList,Flag.steps.argument,"512".toUTF8.toList] := by decide +kernel

theorem linkedTargets (f : Flag) :
    elfBytes.readLE (f.address.toNat-0x400000) 8 = f.target.toNat ∧ Img.place_main.blockAddr code f.label = f.target := by
  cases f <;> constructor <;> decide +kernel

private theorem addr41 : Img.place_main.blockAddr code 41 = 0x401360 := by decide +kernel
private theorem addr52 : Img.place_main.blockAddr code 52 = 0x401417 := by decide +kernel
private theorem addr40 : Img.place_main.blockAddr code 40 = 0x401350 := by decide +kernel
private theorem addr38 : Img.place_main.blockAddr code 38 = 0x401338 := by decide +kernel
private theorem addr36 : Img.place_main.blockAddr code 36 = 0x401318 := by decide +kernel
private theorem addr34 : Img.place_main.blockAddr code 34 = 0x401300 := by decide +kernel
private theorem addr32 : Img.place_main.blockAddr code 32 = 0x4012e0 := by decide +kernel
private theorem addr31 : Img.place_main.blockAddr code 31 = 0x4012c8 := by decide +kernel
private theorem addr10 : Img.place_main.blockAddr code 10 = 0x401168 := by decide +kernel

private theorem selected {n : Nat} (args : Vector (Fin n) Reg.count) (f : Flag) :
    @List.lookup Nat _ (instBEqOfDecidableEq (α := Nat)) f.target.toNat
      (tableEdges Img.place_main code [41,52,40,38,36,34,32,31,10] args) =
      some ⟨.local f.label,args⟩ := by
  simp only [tableEdges,List.map_cons,List.map_nil,addr41,addr52,addr40,addr38,addr36,addr34,addr32,addr31,addr10]
  cases f <;> rfl

theorem lookup : Img.image.func "main" = some (ir Img.place_main) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨fn,Img.place_main⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "main")) rfl

def block (k : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"main",k,0,⟨v,body,m⟩,[]⟩

/-- The loaded operand is readable, lies below the user limit, and its value
selects the release flag's block in the actual indirect edge declaration. -/
theorem operandSelection (cm : CodeMap) (m : KernelData) (v : Regs) (f : Flag)
    (argument : Value.get 64 v[0] = f.index) (read : Readable m f.address 8)
    (load : memLoad m f.address 64 = f.target) :
    (Readable m (tableAddress v) 8 ∧ (loaded v m).toNat < Memory.userLimit) ∧
      ∀ {n} (args : Vector (Fin n) Reg.count),
      @List.lookup Nat _ (instBEqOfDecidableEq (α := Nat)) ((dialect (σ := KernelData) cm).key ⟨64,loaded v m⟩)
        (tableEdges Img.place_main code [41,52,40,38,36,34,32,31,10] args) = some ⟨.local f.label,args⟩ := by
  have address : BitVec.setWidth 64 (BitVec.setWidth 8 f.index) <<< 3 + 4273152 = f.address := by cases f <;> decide +kernel
  have low : f.target.toNat < Memory.userLimit := by cases f <;> decide +kernel
  have ptrEq : tableAddress v = f.address := by unfold tableAddress lane; rw [argument,address]
  have tEq : loaded v m = f.target := by unfold loaded; rw [ptrEq,load]
  have guard : Readable m (tableAddress v) 8 ∧ (loaded v m).toNat < Memory.userLimit := ⟨ptrEq ▸ read,tEq ▸ low⟩
  refine ⟨guard,?_⟩
  intro n args
  rw [tEq]
  exact selected args f

end ProvableZdr.Llama2c.Main

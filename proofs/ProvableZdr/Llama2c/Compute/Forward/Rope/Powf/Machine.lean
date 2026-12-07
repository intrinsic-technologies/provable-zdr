import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Numeric

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.powf
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000

/-- The logarithm and exponential constants in the two read-only pages used by powf. -/
def Coefficients (m : KernelData) : Prop :=
  ∀ (addr : BitVec 64) (bytes : Nat), 0x413000 ≤ addr.toNat → addr.toNat + bytes ≤ 0x415000 →
    Readable m addr bytes ∧ memLoad m addr (8*bytes) = rom addr (8*bytes)

def atBlock (label : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"powf",label,0,⟨v,body,m⟩,[]⟩

abbrev DefaultControl (v : Regs) : Prop :=
  mxcsrControlBits (Value.get 32 v[39]) = mxcsrControlBits 0x1f80

theorem lookup : Img.image.func "powf" = some (ir Img.place_powf) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨fn,Img.place_powf⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "powf")) rfl

def state2 (v : Regs) : State2 :=
  ⟨Value.get 64 v[0], Value.get 64 v[7], Value.get 128 v[26]⟩

def state3 (v : Regs) : State3 :=
  ⟨Value.get 64 v[0], Value.get 64 v[1], Value.get 64 v[6], Value.get 64 v[7], Value.get 128 v[23], Value.get 128 v[25], Value.get 128 v[26], Value.get 128 v[27], Value.get 128 v[28]⟩

def state4 (v : Regs) : State4 :=
  ⟨Value.get 64 v[7], Value.get 128 v[23], Value.get 128 v[24], Value.get 128 v[25], Value.get 128 v[26], Value.get 128 v[27], Value.get 128 v[28], Value.get 128 v[29]⟩

def state5 (v : Regs) : State5 :=
  ⟨Value.get 64 v[7], Value.get 128 v[24], Value.get 128 v[28]⟩

def state6 (v : Regs) : State6 :=
  ⟨Value.get 64 v[0], Value.get 64 v[1], Value.get 64 v[2], Value.get 128 v[23], Value.get 128 v[24], Value.get 128 v[25], Value.get 128 v[28]⟩

abbrev Default (mx : BitVec 32) := mxcsrControlBits mx = mxcsrControlBits 0x1f80

theorem defaultMul {mx : BitVec 32} (h : Default mx) (a : BitVec 128) (b : BitVec 64) :
    mulsSpec 64 mx a b = mulsSpec 64 0x1f80 a b := by unfold mulsSpec; rw [arithWidthControl (Or.inr rfl) h]
theorem defaultAdd {mx : BitVec 32} (h : Default mx) (a : BitVec 128) (b : BitVec 64) :
    addsSpec 64 mx a b = addsSpec 64 0x1f80 a b := by unfold addsSpec; rw [arithWidthControl (Or.inr rfl) h]
theorem defaultSub {mx : BitVec 32} (h : Default mx) (a : BitVec 128) (b : BitVec 64) :
    subsSpec 64 mx a b = subsSpec 64 0x1f80 a b := by unfold subsSpec; rw [arithWidthControl (Or.inr rfl) h]
theorem defaultInt {mx : BitVec 32} (h : Default mx) (a : BitVec 128) (b : BitVec 32) :
    cvtsi2sSpec 32 64 mx a b = cvtsi2sSpec 32 64 0x1f80 a b := by unfold cvtsi2sSpec; rw [intWidthControl (Or.inr rfl) h]
theorem defaultWiden {mx : BitVec 32} (h : Default mx) (a : BitVec 128) (b : BitVec 32) :
    cvtss2sdSpec mx a b = cvtss2sdSpec 0x1f80 a b := widenControl h ..
theorem defaultNarrow {mx : BitVec 32} (h : Default mx) (a : BitVec 128) (b : BitVec 64) :
    cvtsd2ssSpec mx a b = cvtsd2ssSpec 0x1f80 a b := narrowControl h ..

theorem link0 : Img.place_powf.pc code 13 + 7 + (Img.place_powf.rel32 code 0).signExtend 64 = 0x413980 := by decide +kernel
theorem link1 : Img.place_powf.pc code 14 + 8 + (Img.place_powf.rel32 code 1).signExtend 64 = 0x4137b8 := by decide +kernel
theorem link2 : Img.place_powf.pc code 21 + 8 + (Img.place_powf.rel32 code 2).signExtend 64 = 0x413aa0 := by decide +kernel
theorem link3 : Img.place_powf.pc code 36 + 8 + (Img.place_powf.rel32 code 3).signExtend 64 = 0x413a80 := by decide +kernel
theorem link4 : Img.place_powf.pc code 40 + 8 + (Img.place_powf.rel32 code 4).signExtend 64 = 0x413a88 := by decide +kernel
theorem link5 : Img.place_powf.pc code 41 + 8 + (Img.place_powf.rel32 code 5).signExtend 64 = 0x413a90 := by decide +kernel
theorem link6 : Img.place_powf.pc code 43 + 8 + (Img.place_powf.rel32 code 6).signExtend 64 = 0x413a98 := by decide +kernel
theorem link7 : Img.place_powf.pc code 53 + 8 + (Img.place_powf.rel32 code 7).signExtend 64 = 0x414800 := by decide +kernel
theorem link8 : Img.place_powf.pc code 55 + 7 + (Img.place_powf.rel32 code 8).signExtend 64 = 0x414700 := by decide +kernel
theorem link9 : Img.place_powf.pc code 59 + 8 + (Img.place_powf.rel32 code 9).signExtend 64 = 0x414818 := by decide +kernel
theorem link10 : Img.place_powf.pc code 65 + 8 + (Img.place_powf.rel32 code 10).signExtend 64 = 0x414808 := by decide +kernel
theorem link11 : Img.place_powf.pc code 71 + 8 + (Img.place_powf.rel32 code 11).signExtend 64 = 0x414810 := by decide +kernel
theorem link21 : Img.place_powf.pc code 179 + 8 + (Img.place_powf.rel32 code 21).signExtend 64 = 0x41375c := by decide +kernel

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf

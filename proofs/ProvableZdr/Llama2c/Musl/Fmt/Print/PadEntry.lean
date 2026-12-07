import ProvableZdr.Llama2c.Musl.Fmt.Print.PadByte
import ProvableZdr.Llama2c.Img.Evals257

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

attribute [local irreducible] X86Proofs.memStore

set_option maxRecDepth 8192 in
theorem lookupPad : image.func "pad.part.0"=some (Fn.pad_part_0.ir place_pad_part_0) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.pad_part_0.fn,place_pad_part_0⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="pad.part.0")) rfl

noncomputable abbrev padAt (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData :=
  ⟨"pad.part.0",b,0,⟨v,body place_pad_part_0,m⟩,s⟩

abbrev padPC := 0x409213#64
abbrev padCallFrame : Frame KernelData := .call "pad.part.0" 1 (some ⟨64,padPC⟩)
abbrev padFillLink (c : Call) (B : BitVec 64) :=
  memStore (memStore (memStore (memStore (memStore c.mem (B+296#64) (word c.args 13))
    (B+288#64) (word c.args 12)) (B+280#64) (word c.args 5)) (B+272#64) (word c.args 3)) B padPC

private theorem fillPC : place_pad_part_0.pc Fn.pad_part_0.code 16=padPC := by decide +kernel

structure PadFillChild (c : Call) (B : BitVec 64) (d : Call) : Prop where
  memory : d.mem=padFillLink c B
  rsp : d.rsp=B
  dest : word d.args 7=B+8#64
  byte : word d.args 6=48
  one : word d.args 2=1
  bx : word d.args 3=1
  file : word d.args 5=word c.args 7
  n : word d.args 12=1
  buf : word d.args 13=B+8#64
  r14 : d.args[14]=c.args[14]
  r15 : d.args[15]=c.args[15]
  df : d.args[22]=c.args[22]
  ctrl : savedControls d.args=savedControls c.args

theorem padFillEntry (c : Call) {B} (fr : Region c.mem B 312) (sp : c.rsp=B+304#64)
    (pad : c.args[6].get 64=48) (prec : c.args[2].get 64=1) (length : c.args[1].get 64=0) :
    ∃ d : Call, PadFillChild c B d ∧
      (padAt 0 Fn.pad_part_0.b0 c.args c.mem).blockStep image =
        .ofOption (Thread.enterFn image "memset" d.args d.mem [padCallFrame]) := by
  have bsp : c.args[4].get 64 = B+304#64 := sp
  refine ⟨⟨?_,padFillLink c B⟩,?child,?edge⟩
  case edge =>
    rw [Thread.blockStep_enter lookupPad,Fn.pad_part_0.b0_eval]
    scan_simp [pad,prec,length,bsp,fr.wrL,fr.wr0L,fillPC,padFillLink,word,Refine.cmpSpec_lt,
      BitVec.reduceSignExtend,BitVec.reduceToInt,Int.reduceLT]
    rfl
  case child =>
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

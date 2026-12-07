import ProvableZdr.Llama2c.Musl.Fmt.Print.PadFill
import ProvableZdr.Llama2c.Img.Evals258

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

abbrev padWriterPC := 0x40926d#64
abbrev padWriterFrame : Frame KernelData := .call "pad.part.0" 10 (some ⟨64,padWriterPC⟩)
abbrev padWriterMem (c : Call) (B : BitVec 64) := memStore (padFilled c B) B padWriterPC

private theorem writePC : place_pad_part_0.pc Fn.pad_part_0.code 43=padWriterPC := by decide +kernel

structure PadWriterChild (c : Call) (B : BitVec 64) (d : Call) : Prop where
  mem : d.mem=padWriterMem c B
  sp : d.rsp=B
  ptr : word d.args 7=B+8#64
  len : word d.args 6=1
  file : word d.args 2=word c.args 7
  byte : memLoad d.mem (B+8#64) 8=48
  ret : d.ret=padWriterPC
  r14 : word d.args 14=word c.args 14
  r15 : word d.args 15=word c.args 15
  df : d.args[22]=c.args[22]
  ctrl : savedControls d.args=savedControls c.args

theorem padWrite {c : Call} {B v} (fr : Region c.mem B 312) (h : PadFilledRegs c B v)
    (read : Readable (padFilled c B) (word c.args 7) 4)
    (clear : memLoad (padFilled c B) (word c.args 7) 32 &&& 32#32=0) :
    ∃ d : Call, PadWriterChild c B d ∧ ∀ u, Thread.enterFn image "__fwritex" d.args d.mem [padWriterFrame]=some u →
      StepsLe image 16 (padAt 1 Fn.pad_part_0.b1 v (padFilled c B)) u := by
  obtain ⟨sp,bx,bp,n,buf,r14,r15,df,ctrl⟩ := h
  dsimp only [word] at sp bx bp n buf r14 r15 read clear
  have hs : Memory.space (padFilled c B)=Memory.space c.mem := by simp only [padFilled,padFillLink,space_memStore]
  have push := fr.wr0L (len:=8) hs (by decide)
  refine ⟨⟨?_,padWriterMem c B⟩,?child,?path⟩
  case path =>
    intro u ent
    change StepsLe image (4+(4+(4+4))) _ _
    refine (StepsLe.blockAt (b:=1) lookupPad (u:=padAt 3 Fn.pad_part_0.b3 ?_ (padFilled c B)) ?first
      (by decide : max 1 (Fn.pad_part_0.counts 1).length≤4)).trans ?_
    case first =>
      rw [Thread.blockStep_enter lookupPad,Fn.pad_part_0.b1_eval]
      scan_simp [bp,read,Thread.enter_of_func lookupPad,Fn.pad_part_0.ir]; rfl
    refine (StepsLe.blockAt (b:=3) lookupPad (u:=padAt 7 Fn.pad_part_0.b7 ?_ (padFilled c B)) ?second
      (by decide : max 1 (Fn.pad_part_0.counts 3).length≤4)).trans ?_
    case second =>
      rw [Thread.blockStep_enter lookupPad,Fn.pad_part_0.b3_eval]
      scan_simp [bx,clear,BitVec.setWidth_eq,BitVec.setWidth_setWidth_of_le,Thread.enter_of_func lookupPad,Fn.pad_part_0.ir]; rfl
    refine (StepsLe.blockAt (b:=7) lookupPad (u:=padAt 9 Fn.pad_part_0.b9 ?_ (padFilled c B)) ?third
      (by decide : max 1 (Fn.pad_part_0.counts 7).length≤4)).trans ?_
    case third =>
      rw [Thread.blockStep_enter lookupPad,Fn.pad_part_0.b7_eval]
      scan_simp [clear,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq,Thread.enter_of_func lookupPad,Fn.pad_part_0.ir]; rfl
    apply StepsLe.blockAt (b:=9) lookupPad _ (by decide : max 1 (Fn.pad_part_0.counts 9).length≤4)
    rw [←Thread.Outcome.ofOption_some,←ent]
    rw [Thread.blockStep_enter lookupPad,Fn.pad_part_0.b9_eval]
    scan_simp [sp,n,bp,buf,push,writePC,padWriterMem]
    rfl
  case child =>
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,r14,r15,df,ctrl⟩
    · change memLoad (padWriterMem c B) (B+8#64) 8=_
      unfold padWriterMem padFilled
      scan_simp [fr.skipB0L,fr.hitL,padFillLink]
    · exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push

end ProvableZdr.Llama2c.Musl.Fmt.Print

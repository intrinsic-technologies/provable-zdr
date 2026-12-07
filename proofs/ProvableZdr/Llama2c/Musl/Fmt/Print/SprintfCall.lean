import ProvableZdr.Llama2c.Musl.Fmt.Print.Spec
import ProvableZdr.Llama2c.Musl.Fmt.Scan.File
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Step
import ProvableZdr.Llama2c.Img.Evals251
import ProvableZdr.Llama2c.Img.Evals334
import ProvableZdr.Llama2c.Img.Evals467

namespace ProvableZdr.Llama2c.Musl.Fmt.Print

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

set_option maxRecDepth 8192 in
theorem lookupSprintf : image.func "sprintf"=some (Fn.sprintf.ir place_sprintf) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.sprintf.fn,place_sprintf⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="sprintf")) rfl

set_option maxRecDepth 8192 in
theorem lookupVsprintf : image.func "vsprintf"=some (Fn.vsprintf.ir place_vsprintf) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.vsprintf.fn,place_vsprintf⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="vsprintf")) rfl

set_option maxRecDepth 8192 in
theorem lookupVsnprintf : image.func "vsnprintf"=some (Fn.vsnprintf.ir place_vsnprintf) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.vsnprintf.fn,place_vsnprintf⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="vsnprintf")) rfl

noncomputable abbrev sprintfAt (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"sprintf",b,0,⟨v,body place_sprintf,m⟩,s⟩
noncomputable abbrev vsprintfAt (v : Regs) (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"vsprintf",0,0,⟨v,Fn.vsprintf.b0 place_vsprintf,m⟩,s⟩
noncomputable abbrev vsnprintfAt (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"vsnprintf",b,0,⟨v,body place_vsnprintf,m⟩,s⟩

abbrev sprintfPC := 0x408fb8#64
abbrev sprintfChildFrame : Frame KernelData := .call "sprintf" 3 (some ⟨64,sprintfPC⟩)
private theorem afterCall : place_sprintf.pc Fn.sprintf.code 23=sprintfPC := by decide +kernel

/-- B is the base of the 1320-byte advertised frame. The caller's four
remaining GP arguments occupy the register save area starting at slot 2. -/
abbrev sprintfSaved (c : Call) (B : BitVec 64) :=
  memStore (memStore (memStore (memStore c.mem (B+1152#64) (word c.args 2))
    (B+1160#64) (word c.args 1)) (B+1168#64) (word c.args 8)) (B+1176#64) (word c.args 9)

abbrev sprintfLink (c : Call) (B : BitVec 64) :=
  memStore (memStore (memStore (memStore (memStore (sprintfSaved c B) (B+1112#64) 16#32)
    (B+1120#64) (B+1328#64)) (B+1116#64) 48#32) (B+1128#64) (B+1136#64)) (B+1096#64) sprintfPC

structure SprintfChild (c : Call) (B : BitVec 64) (d : Call) : Prop where
  memory : d.mem=sprintfLink c B
  sp : d.rsp=B+1096#64
  dest : word d.args 7=word c.args 7
  capacity : word d.args 6=0x7fffffff
  format : word d.args 2=word c.args 6
  va : word d.args 1=B+1112#64
  saved : CalleeSavedKept c.args d.args
  df : d.args[22]=c.args[22]

/-- The real sprintf entry, varargs setup and vsprintf tail jump. The
single pending frame resumes at sprintf's epilogue when vsnprintf returns. -/
theorem sprintfToVsnprintf (c : Call) {B} (fr : Region c.mem B 1328) (sp : c.rsp=B+1320#64)
    (al : (word c.args 0).setWidth 8=0) :
    ∃ d : Call, SprintfChild c B d ∧ ∀ s, StepsLe image (16+(16+8))
      (sprintfAt 0 Fn.sprintf.b0 c.args c.mem s)
      (vsnprintfAt 0 Fn.vsnprintf.b0 d.args d.mem (sprintfChildFrame::s)) := by
  have rsp : c.args[4].get 64=B+1320#64 := sp
  have low : (c.args[0].get 64).setWidth 8=0#8 := al
  refine ⟨⟨?_,sprintfLink c B⟩,?child,?path⟩
  case path =>
    intro s
    refine (StepsLe.blockAt lookupSprintf (u:=sprintfAt 2 Fn.sprintf.b2 ?_ (sprintfSaved c B) s) ?a
      (by decide : max 1 (Fn.sprintf.counts 0).length≤16)).trans
      ((StepsLe.blockAt lookupSprintf (u:=vsprintfAt ?_ (sprintfLink c B) (sprintfChildFrame::s)) ?b
        (by decide : max 1 (Fn.sprintf.counts 2).length≤16)).trans
        (StepsLe.blockAt lookupVsprintf ?tail_ (by decide : max 1 (Fn.vsprintf.counts 0).length≤8)))
    case a =>
      rw [Thread.blockStep_enter lookupSprintf,Fn.sprintf.b0_eval]
      scan_simp [rsp,low,fr.wrL,Thread.enter_of_func lookupSprintf,Fn.sprintf.ir,sprintfSaved,word]; rfl
    case b =>
      rw [Thread.blockStep_enter lookupSprintf,Fn.sprintf.b2_eval]
      scan_simp [fr.wrL,sprintfSaved,sprintfLink,afterCall,Thread.enterFn_of_func lookupVsprintf,
        Thread.enter_of_func lookupVsprintf,Fn.vsprintf.ir]; rfl
    case tail_ =>
      rw [Thread.blockStep_enter lookupVsprintf,Fn.vsprintf.b0_eval]
      scan_simp [Thread.enterFn_of_func lookupVsnprintf,Thread.enter_of_func lookupVsnprintf,Fn.vsnprintf.ir]; rfl
  case child => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

import ProvableZdr.Llama2c.Musl.Fmt.Print.StringDryCopy
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringDryDirection
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFreshDirection

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

/-- The path from the public sprintf entry to the emitting printf_core call,
including the complete NULL pass and the temporary FILE orientation. -/
theorem sprintfToEmitCopy {c : PrintCall} (h : SprintfEntry c) (s : List (Frame KernelData)) :
    ∃ d vf dry core u,
      SprintfChild c.toCall (stringBase c) d ∧
      SnFileChild d (stringBase c) (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) vf ∧
      StringFileReady vf.mem (stringBase c) (word c.args 7) ∧
      StringMode vf (stringBase c) dry ∧ KeptBytes vf.mem dry [(stringBase c,808)] ∧
      SnDryCopy vf (stringBase c) dry ∧
      Vfprintf.CoreChild vf core (Vfprintf.stream vf) ∧ word core.args 5=0 ∧
      core.mem=Vfprintf.freshMem .temporary vf dry ∧ core.args[22]=c.args[22] ∧
      Thread.enterFn image "printf_core" core.args core.mem
        (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::vsnprintfChildFrame::sprintfChildFrame::s)=some u ∧
      StepsLe image 1450 (sprintfAt 0 Fn.sprintf.b0 c.args c.mem s) u := by
  let stack := vsnprintfChildFrame::sprintfChildFrame::s
  obtain ⟨d,vf,saved,file,ready,frame,start⟩ := sprintfToVfprintf h s
  obtain ⟨out,dry,v,child,mem,result,live,dryFlag,phase⟩ := sprintfDryPassDF h saved file stack
  have geo := h.geometry.1.ofSpace frame.space
  have mode := stringModeAfterDry geo file.sp file.file ready child mem result
  have slots := (sprintfSetupUpper h saved file).2.1
  have ret : vf.ret=vsnprintfPC := by unfold Call.ret; rw [file.sp]; exact ready.link
  have copy := snDryCopy geo file.sp (file.va.trans saved.va) slots.gp slots.base
    (ret ▸ (by decide : vsnprintfPC.toNat<Memory.userLimit)) child mem result
  obtain ⟨inner,u,core,bp,store,emitFlag,ent,route⟩ := snFreshRouteDF live mode.temporary stack
  exact ⟨d,vf,out.store,inner,u,saved,file,ready,mode,(vfDryCompleted geo file.sp child mem result).1,
    copy,core,bp,store,emitFlag.trans (dryFlag.trans (file.df.trans saved.df)),ent,((start.trans phase).trans route).mono (by decide)⟩

/-- The path from the public sprintf entry to the emitting printf_core call,
including the complete NULL pass and the temporary FILE orientation. -/
theorem sprintfToEmit {c : PrintCall} (h : SprintfEntry c) (s : List (Frame KernelData)) :
    ∃ d vf dry core u,
      SprintfChild c.toCall (stringBase c) d ∧
      SnFileChild d (stringBase c) (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) vf ∧
      StringFileReady vf.mem (stringBase c) (word c.args 7) ∧
      StringMode vf (stringBase c) dry ∧ KeptBytes vf.mem dry [(stringBase c,808)] ∧
      Vfprintf.CoreChild vf core (Vfprintf.stream vf) ∧ word core.args 5=0 ∧
      core.mem=Vfprintf.freshMem .temporary vf dry ∧
      Thread.enterFn image "printf_core" core.args core.mem
        (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::vsnprintfChildFrame::sprintfChildFrame::s)=some u ∧
      StepsLe image 1450 (sprintfAt 0 Fn.sprintf.b0 c.args c.mem s) u := by
  obtain ⟨d,vf,dry,core,u,save,file,ready,mode,kept,_,child,bp,mem,_,ent,path⟩ := sprintfToEmitCopy h s
  exact ⟨d,vf,dry,core,u,save,file,ready,mode,kept,child,bp,mem,ent,path⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

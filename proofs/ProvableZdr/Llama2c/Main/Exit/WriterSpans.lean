import ProvableZdr.Llama2c.Main.Exit.WriterCorridors
import ProvableZdr.Llama2c.Main.Exit.ProbeResume
import ProvableZdr.Llama2c.Main.Exit.StreamCall

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio WriterCorridors Trace
set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

theorem probeSpan {c : Call} {t w} (en : Thread.enterFn image "__stdout_write" c.args c.mem callbackFrames = some t)
    (path : StepsLe image 12 t (StdoutWrite.block 2 Fn.__stdout_write.b2 w (StdoutWrite.installed c) callbackFrames)) :
    Span 12 t (StdoutWrite.block 2 Fn.__stdout_write.b2 w (StdoutWrite.installed c) callbackFrames) := by
  obtain ⟨F,lookup,origin,pt⟩ := originOfFunction en
  cases Option.some.inj (StdoutWrite.lookup.symm.trans lookup)
  exact spanOfChecked (certifiedSites WriterProbeSites.sites) path origin (by rw [pt]; exact probe)

theorem innerSpan {c : Call} {t v m} (en : Thread.enterFn image "__stdio_write" c.args c.mem (regularFrames true) = some t)
    (path : StepsLe image 7 (StdoutWrite.block 3 Fn.__stdout_write.b3 v m callbackFrames) t) :
    Span 7 (StdoutWrite.block 3 Fn.__stdout_write.b3 v m callbackFrames) t := by
  obtain ⟨F,lookup,_,pt⟩ := originOfFunction en
  cases Option.some.inj (WriteRequest.lookup.symm.trans lookup)
  have enter := Thread.enter_of_blocks StdoutWrite.lookup (b:=3) (body:=Fn.__stdout_write.b3 place___stdout_write) rfl v m callbackFrames
  exact spanOfChecked (certifiedSites WriterProbeSites.sites) path (originOfEnter enter).1 (by rw [pt]; exact probeReturn)

theorem writeSpan (wrapper : Bool) {c : Call} {t w} (en : Thread.enterFn image "__stdio_write" c.args c.mem (regularFrames wrapper) = some t)
    (path : StepsLe image 30 t (WriteRequest.block 11 Fn.__stdio_write.b11 w (WriteRequest.prepared c) (regularFrames wrapper))) :
    Span 30 t (WriteRequest.block 11 Fn.__stdio_write.b11 w (WriteRequest.prepared c) (regularFrames wrapper)) := by
  obtain ⟨F,lookup,origin,pt⟩ := originOfFunction en
  cases Option.some.inj (WriteRequest.lookup.symm.trans lookup)
  apply spanOfChecked (certifiedSites WriterEntrySites.sites) path origin
  rw [pt]
  cases wrapper with
  | false => exact write false
  | true => exact write true

noncomputable def callbackEnd (wrapper : Bool) (o : CFG.Output Value KernelData Reg.count) :=
  if wrapper then StdoutWrite.block 6 Fn.__stdout_write.b6 o.values o.store callbackFrames
  else ExitFile.block 4 Fn.close_file.b4 o.values o.store outputFrames

theorem writeBackSpan (wrapper : Bool) {v m o}
    (walk : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 v m []) o)
    (ret : Thread.ret image (regularFrames wrapper) o = .next (callbackEnd wrapper o)) :
    Span 40 (WriteRequest.block 12 Fn.__stdio_write.b12 v m (regularFrames wrapper)) (callbackEnd wrapper o) := by
  obtain ⟨n,_,limit,path,last_⟩ := walk.under rfl (regularFrames wrapper)
  have steps : StepsLe image 40 _ (callbackEnd wrapper o) := ⟨n+1,by omega,path.trans (.succ (last_.trans ret) (.zero _))⟩
  have en := Thread.enter_of_blocks WriteRequest.lookup (b:=12) (body:=Fn.__stdio_write.b12 place___stdio_write) rfl v m (regularFrames wrapper)
  apply spanOfChecked (certifiedSites (WriterReturnSites.sites ++ CloseSites.sites)) steps (originOfEnter en).1
  cases wrapper with
  | false => exact writeReturn false
  | true => exact writeReturn true

theorem outerBackSpan {v m o} (walk : ExecWithin image 2 (StdoutWrite.block 6 Fn.__stdout_write.b6 v m []) o)
    (ret : Thread.ret image callbackFrames o = .next (ExitFile.block 4 Fn.close_file.b4 o.values o.store outputFrames)) :
    Span 3 (StdoutWrite.block 6 Fn.__stdout_write.b6 v m callbackFrames) (ExitFile.block 4 Fn.close_file.b4 o.values o.store outputFrames) := by
  obtain ⟨n,_,limit,path,last_⟩ := walk.under rfl callbackFrames
  have steps : StepsLe image 3 _ _ := ⟨n+1,by omega,path.trans (.succ (last_.trans ret) (.zero _))⟩
  have en := Thread.enter_of_blocks StdoutWrite.lookup (b:=6) (body:=Fn.__stdout_write.b6 place___stdout_write) rfl v m callbackFrames
  exact spanOfChecked (certifiedSites WriterProbeSites.sites) steps (originOfEnter en).1 outerReturn

theorem closeBackSpan {v m w k}
    (walk : StepsLe image 7 (ExitFile.block 4 Fn.close_file.b4 v m outputFrames) (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 w k (stdioFrames []))) :
    Span 7 (ExitFile.block 4 Fn.close_file.b4 v m outputFrames) (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 w k (stdioFrames [])) := by
  have en := Thread.enter_of_blocks ExitFile.lookup (b:=4) (body:=Fn.close_file.b4 place_close_file) rfl v m outputFrames
  exact spanOfChecked (certifiedSites CloseSites.sites) walk (originOfEnter en).1 closeReturn

end ProvableZdr.Llama2c.Main.Exit

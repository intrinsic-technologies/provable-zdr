import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitContract
import ProvableZdr.Llama2c.Musl.Fmt.Print.FwritexTrace
import ProvableZdr.Llama2c.Musl.Fmt.Print.LabelWrapper

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

theorem fixedBuffered (aligned : AlignedRead) (s : FileSink) (t : PrintTemplate) {w : CallsSpec true}
    (run : SatisfiesCalls image "__fwritex" w) (fprintf first : Bool) :
    SatisfiesCalls image (Stdio.Print.name fprintf)
      (Stdio.Print.wrap fprintf (Vfprintf.bufferedSpec (dry:=drySpec t) (fun _ => 1244) (emitSpec s w t) first)) :=
  buffered t (emitContract aligned s t run) fprintf first

theorem fixedDiagnostic (aligned : AlignedRead) (s : FileSink) (t : PrintTemplate) {w : CallsSpec true}
    (run : SatisfiesCalls image "__fwritex" w) :
    SatisfiesCalls image "fprintf"
      (Stdio.Print.wrap true (Vfprintf.tempSpec (dry:=drySpec t) (fun _ => 1244) (emitSpec s w t))) :=
  diagnostic t (emitContract aligned s t run)

theorem emitted {s w t} {a : EmitContext s w} {actual : Call} {o rs p values}
    (bind : a.caller=actual) (file : word actual.args 7=p) (args : a.values=values)
    (post : (emitSpec s w t).post a o rs) (clear : clearFile p o.store) :
    FileFormatResult s t values p actual o ∧ FwritexTrace w p (a.items.flatMap Item.chunks) rs := by
  have fp : a.file=p := by unfold EmitContext.file; rw [bind,file]
  have clean : clearFile a.file o.store := fp ▸ clear
  have fmt := post.2.1 clean
  have trace := (post.2.2.complete clean).fwritex
  rw [fp,bind,args] at fmt
  exact ⟨fmt,fp ▸ trace⟩

/-- The exact __fwritex calls on the certified release template, with
empty calls retained in the order musl issues them. -/
theorem releaseSequence {s w t} {a : EmitContext s w} {o rs} (entry : EmitEntry t a)
    (post : (emitSpec s w t).post a o rs) (clear : clearFile a.file o.store) :
    FwritexTrace w a.file (writeChunks (segments t) a.values) rs ∧
      FileFormatResult s t a.values a.file a.caller o := by
  have trace := (post.2.2.complete clear).fwritex
  have chunks : a.items.flatMap Item.chunks=writeChunks (segments t) a.values := entry.bind.outputs
  exact ⟨chunks ▸ trace,post.2.1 clear⟩

theorem fixedBufferedSuccess {s w t first} {values : List ArgVal}
    {a : Vfprintf.FormatContext (drySpec t) (emitSpec s w t)} {o rs}
    (post : (Vfprintf.bufferedSpec (fun _ => 1244) (emitSpec s w t) first).post a o rs)
    (success : word o.values 0≠0xffffffff) (fits : (renderTemplate t values).length<2^31)
    (bind : ∀ actual, Vfprintf.AtRender a actual first → (a.render actual).caller=actual ∧ (a.render actual).values=values)
    (pre : ∀ actual, Vfprintf.AtRender a actual first → s.Emits (Vfprintf.stream a.caller) [] a.caller.mem actual.mem)
    (restore : ∀ actual, Vfprintf.AtRender a actual first → ∀ mid,
      (emitSpec s w t).post (a.render actual) mid rs →
      o.store=Vfprintf.restored a.caller mid.store → s.Emits (Vfprintf.stream a.caller) [] mid.store o.store) :
    FileFormatResult s t values (Vfprintf.stream a.caller) a.caller o := by
  apply Vfprintf.bufferedSuccessFormat s t values post success pre _ fits
  intro actual at_ mid written stored _ _ clear
  obtain ⟨call_,vs⟩ := bind actual at_
  have binding := at_
  obtain ⟨_,_,_,_,_,child,_⟩ := binding
  exact ⟨(emitted call_ child.file vs written clear).1,restore actual at_ mid written stored⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

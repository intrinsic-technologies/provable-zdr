import ProvableZdr.Llama2c.Musl.Fmt.Print.Label
import ProvableZdr.Llama2c.Musl.Fmt.Print.Wrappers
import ProvableZdr.Llama2c.Musl.Stdio.PrintSuccess

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio

/-- The release's printf("Assistant: ") through the real dry and emitting
core passes, for either initial orientation of the stdout buffer. -/
theorem labelBuffered (s : FileSink) {writer : CallsSpec true} (run : SatisfiesCalls image "__fwritex" writer)
    (first : Bool) : SatisfiesCalls image "printf"
      (Stdio.Print.wrap false (Vfprintf.bufferedSpec (dry:=drySpec .assistant) (fun _ => 1244)
        (labelSpec s writer) first)) :=
  buffered .assistant (labelContract s run) false first

/-- The successful emitting result used by bufferedSuccessFormat is
available from the child postcondition at the actual FILE pointer. -/
theorem labelRendered {s writer} {a : LabelContext writer} {actual : Call} {mid rs p}
    (bind : a.caller=actual) (file : word actual.args 7=p)
    (written : (labelSpec s writer).post a mid rs)
    (clear : (memLoad mid.store p 32 &&& 32)=0) :
    FileFormatResult s .assistant [] p actual mid := by
  obtain ⟨_,_,_,_,_,_,_,_,format⟩ := written
  rw [bind,file] at format
  exact format clear

theorem labelBufferedSuccess {s writer first}
    {a : Vfprintf.FormatContext (drySpec .assistant) (labelSpec s writer)} {o rs}
    (post : (Vfprintf.bufferedSpec (fun _ => 1244) (labelSpec s writer) first).post a o rs)
    (success : word o.values 0≠0xffffffff)
    (bind : ∀ actual, Vfprintf.AtRender a actual first → (a.render actual).caller=actual)
    (prefix_ : ∀ actual, Vfprintf.AtRender a actual first → s.Emits (Vfprintf.stream a.caller) [] a.caller.mem actual.mem)
    (restore : ∀ actual, Vfprintf.AtRender a actual first → ∀ mid,
      (labelSpec s writer).post (a.render actual) mid rs →
      o.store=Vfprintf.restored a.caller mid.store → s.Emits (Vfprintf.stream a.caller) [] mid.store o.store) :
    FileFormatResult s .assistant [] (Vfprintf.stream a.caller) a.caller o := by
  apply Vfprintf.bufferedSuccessFormat s .assistant [] post success prefix_ _ (by decide +kernel)
  intro actual at_ mid written stored _ _ clear
  have evidence := at_
  obtain ⟨_,_,_,_,_,child,_⟩ := evidence
  exact ⟨labelRendered (bind actual at_) child.file written clear,restore actual at_ mid written stored⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

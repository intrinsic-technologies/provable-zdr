import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempBytes
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempPrefix

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- On an accepted diagnostic, the flush moves precisely the formatted
suffix from the 80-byte stack buffer to the launch tty. -/
theorem diagnosticFormat {dry B body} {a : FormatContext dry body} {o rs} (s : Session)
    (template : Formats.PrintTemplate) (values : List Fmt.ArgVal) (room : TempRoom B a)
    (post : TempPost a o rs) (success : word o.values 0≠0xffffffff) (fits : (Fmt.renderTemplate template values).length<2^31)
    (entry : FileRep a.caller.mem (stream a.caller) .stderr)
    (render : ∀ d checked actual, TempAt a d checked actual → ∀ mid before, body.post (a.render actual) mid before →
      RenderedAt a.caller o mid rs before → Fmt.FileFormatResult (fileSink s) template values (stream a.caller) actual mid)
    (geometry : ∀ d checked actual, TempAt a d checked actual → ∀ mid before, body.post (a.render actual) mid before →
      ∀ (w : WriteRequest.Activation) after_ tail, FlushAt a.caller mid w.caller → w.fd=2 → WriteRequest.Ready w →
        WriteRequest.Post w after_ tail → rs=before++tail → (∃ tty, mid.store.tty? s.pty=some tty) ∧ w.tty=s.pty ∧
        (scratchBuffer a.caller).toNat+80≤Memory.userLimit ∧ Apart mid.store (coreSlot a.caller) 8 (scratchBuffer a.caller) 80) :
    Fmt.FileFormatResult (fileSink s) template values (stream a.caller) a.caller o := by
  apply tempFormat (fileSink s) template values post success fits (fun _ _ _ at_ => tempPrefix s at_ room entry) render
  intro d checked actual at_ mid before bodyPost w after_ tail sub fd wrote log store win ready _ _ sent _
  have f := (room.output d checked actual at_).2.2 mid before bodyPost
  obtain ⟨⟨_,seen⟩,target,low,away⟩ := geometry d checked actual at_ mid before bodyPost w after_ tail sub fd ready wrote log
  rw [store]; exact flushSink sub win f.file f.linkApart low away ready wrote target seen sent

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf

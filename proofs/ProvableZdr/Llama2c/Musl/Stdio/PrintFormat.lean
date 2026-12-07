import ProvableZdr.Llama2c.Musl.Stdio.PrintPublic
import ProvableZdr.Llama2c.Musl.Stdio.PrintArgs
import ProvableZdr.Llama2c.Musl.Fmt.Interface

namespace ProvableZdr.Llama2c.Musl.Stdio.Print
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- At the public call boundary B2's finite-template result carries the
same bytes and return count. The wrapper's stack writes emit no bytes. -/
theorem formatted {body : CallsSpec true} {a : Context body} {x o rs} (sink : Fmt.FileSink)
    (template : Formats.PrintTemplate) (values : List Fmt.ArgVal) (post : (wrap x body).post a o rs)
    (entry : sink.Emits (stream a.caller x) [] a.caller.mem (linked a.caller x))
    (rendered : ∀ mid, body.post a.formatter mid rs →
      Fmt.FileFormatResult sink template values (stream a.caller x) a.inner mid) :
    Fmt.FileFormatResult sink template values (stream a.caller x) a.caller o := by
  obtain ⟨abi,mid,past,actual,count,store⟩ := post
  obtain ⟨_,emit,result⟩ := rendered mid actual
  refine ⟨abi,?_,count.trans result⟩
  rw [store]; rw [←past.child.memory] at entry
  simpa using sink.append entry emit

end ProvableZdr.Llama2c.Musl.Stdio.Print

import ProvableZdr.Llama2c.Musl.Stdio.PrintFormat
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfRun

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- On an already-oriented buffered FILE, the two real printf_core
contracts suffice for the public variadic entries. -/
theorem Print.buffered {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (inspect : SatisfiesWithin Img.image "printf_core" dry B)
    {body : CallsSpec true} (render : SatisfiesCalls Img.image "printf_core" body) (fprintf : Bool) :
    SatisfiesCalls Img.image (Print.name fprintf) (Print.wrap fprintf (Vfprintf.bufferedSpec B body)) :=
  Print.contract fprintf (Vfprintf.bufferedContract inspect render)

/-- At first use, the wrapper calls the real __towrite before formatting. -/
theorem Print.first {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (inspect : SatisfiesWithin Img.image "printf_core" dry B)
    {body : CallsSpec true} (render : SatisfiesCalls Img.image "printf_core" body) (fprintf : Bool) :
    SatisfiesCalls Img.image (Print.name fprintf) (Print.wrap fprintf (Vfprintf.bufferedSpec B body true)) :=
  Print.contract fprintf (Vfprintf.firstContract inspect render)

/-- At a successful buffered return, the dry pass and the error-bit
restoration contribute no output. B2's finite template supplies every byte. -/
theorem Vfprintf.bufferedFormat {first : Bool} {dry : FnSpec KernelData} {B : dry.Ctx → Nat} {body : CallsSpec true} {a : FormatContext dry body} {o rs}
    (sink : Fmt.FileSink) (template : Formats.PrintTemplate) (values : List Fmt.ArgVal)
    (post : (bufferedSpec B body first).post a o rs) (fits : (Fmt.renderTemplate template values).length<2^31)
    (prefix_ : ∀ actual, AtRender a actual first → sink.Emits (stream a.caller) [] a.caller.mem actual.mem)
    (render : ∀ actual, AtRender a actual first → ∀ mid, body.post (a.render actual) mid rs →
      Fmt.FileFormatResult sink template values (stream a.caller) actual mid ∧ (memLoad mid.store (stream a.caller) 32 &&& 32)=0 ∧
      sink.Emits (stream a.caller) [] mid.store (restored a.caller mid.store)) :
    Fmt.FileFormatResult sink template values (stream a.caller) a.caller o := by
  obtain ⟨ret,d,checked,actual,mid,child,mem,parsed,real,linked,bodyPost,bp,path,store,_,_,rv,_⟩ := post
  have reached : AtRender a actual first := ⟨d,checked,child,mem,parsed,real,bp,linked,path⟩
  obtain ⟨⟨_,bytes,count⟩,clear,restore⟩ := render actual reached mid bodyPost
  refine ⟨ret,?_,?_⟩
  · rw [store]; simpa using sink.append (sink.append (prefix_ actual reached) bytes) restore
  · rw [rv,status,ite_eq_left clear,count]
    bv_omega

end ProvableZdr.Llama2c.Musl.Stdio

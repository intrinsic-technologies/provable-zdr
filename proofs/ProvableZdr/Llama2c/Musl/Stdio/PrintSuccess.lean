import ProvableZdr.Llama2c.Musl.Stdio.PrintBuffered

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A successful public buffered return selects a successful emitting-core
result with the same observed calls, for either stdout orientation. -/
theorem Vfprintf.bufferedSuccessFormat {first dry B body} {a : FormatContext dry body} {o rs}
    (sink : Fmt.FileSink) (template : Formats.PrintTemplate) (values : List Fmt.ArgVal)
    (post : (bufferedSpec B body first).post a o rs) (success : word o.values 0≠0xffffffff)
    (prefix_ : ∀ actual, AtRender a actual first → sink.Emits (stream a.caller) [] a.caller.mem actual.mem)
    (render : ∀ actual, AtRender a actual first → ∀ mid, body.post (a.render actual) mid rs →
      o.store=restored a.caller mid.store → word o.values 0=((word mid.values 0).setWidth 32).setWidth 64 →
      (word mid.values 0).setWidth 32≠0xffffffff → (memLoad mid.store (stream a.caller) 32 &&& 32)=0 →
      Fmt.FileFormatResult sink template values (stream a.caller) actual mid ∧ sink.Emits (stream a.caller) [] mid.store o.store)
    (fits : (Fmt.renderTemplate template values).length<2^31) :
    Fmt.FileFormatResult sink template values (stream a.caller) a.caller o := by
  obtain ⟨ret,d,checked,actual,mid,child,mem,parsed,real,link,post,bp,path,store,_,_,rv,_⟩ := post
  have arrived : AtRender a actual first := ⟨d,checked,child,mem,parsed,real,bp,link,path⟩
  have clear : (memLoad mid.store (stream a.caller) 32 &&& 32)=0 := by
    by_cases ok : (memLoad mid.store (stream a.caller) 32 &&& 32)=0
    · exact ok
    · exact (success (by rw [rv,status,ite_eq_right ok]; rfl)).elim
  rw [status,ite_eq_left clear] at rv
  have good : (word mid.values 0).setWidth 32≠0xffffffff := by intro z; apply success; rw [rv,z]; rfl
  obtain ⟨⟨_,bytes,n⟩,last⟩ := render actual arrived mid post store rv good clear
  refine ⟨ret,?_,?_⟩
  · simpa using sink.append (sink.append (prefix_ actual arrived) bytes) last
  · rw [rv,n]; bv_omega

theorem Print.formattedOnSuccess {body : CallsSpec true} {a : Print.Context body} {x o rs} (sink : Fmt.FileSink)
    (template : Formats.PrintTemplate) (values : List Fmt.ArgVal) (post : (Print.wrap x body).post a o rs)
    (success : word o.values 0≠0xffffffff) (entry : sink.Emits (Print.stream a.caller x) [] a.caller.mem (Print.linked a.caller x))
    (render : ∀ mid, body.post a.formatter mid rs → o.store=mid.store → word o.values 0=word mid.values 0 → word mid.values 0≠0xffffffff →
      Fmt.FileFormatResult sink template values (Print.stream a.caller x) a.inner mid) :
    Fmt.FileFormatResult sink template values (Print.stream a.caller x) a.caller o := by
  obtain ⟨ret,mid,path,bodyPost,ax,mem⟩ := post
  obtain ⟨_,bytes,n⟩ := render mid bodyPost mem ax (ax ▸ success)
  rw [←path.child.memory] at entry
  refine ⟨ret,?_,ax.trans n⟩
  rw [mem]; simpa using sink.append entry bytes

end ProvableZdr.Llama2c.Musl.Stdio

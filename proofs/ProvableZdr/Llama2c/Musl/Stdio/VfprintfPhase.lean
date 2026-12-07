import ProvableZdr.Llama2c.Musl.Stdio.VfprintfControl
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfDry

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev Out := CFG.Output Value KernelData Reg.count

set_option maxRecDepth 8192 in
theorem coreLookup : image.func "printf_core"=some (Fn.printf_core.ir place_printf_core) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.printf_core.fn,place_printf_core⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="printf_core")) rfl

/-- The register vector and memory at an actual emitting or inspecting call.
The witness starts at the original vfprintf entry under the same caller stack. -/
def Arrived (c inner : Call) (index : Nat) (pc : Ptr) : Prop :=
  ∃ s t u n, Thread.enterFn image "vfprintf" c.args c.mem s=some t ∧
    Thread.enterFn image "printf_core" inner.args inner.mem (frame index pc::s)=some u ∧ StepsLe image n t u

/-- B2 supplies the semantics and bound of printf_core on a null FILE. The
machine result, including its sign, stays available to both continuations. -/
structure DryFacts (S : FnSpec KernelData) (ctx : Call → S.Ctx) (c : Call) : Prop where
  room : DryRoom c
  entry : ∀ inner, CoreChild c inner 0 → inner.mem=dryMem c → Arrived c inner 2 dryPC → S.pre (ctx inner) inner.args inner.mem
  abi : ∀ inner, CoreChild c inner 0 → inner.mem=dryMem c → Arrived c inner 2 dryPC → ∀ o, S.post (ctx inner) o → inner.Returns o

theorem dryPhase {S : FnSpec KernelData} {B : S.Ctx → Nat} (body : SatisfiesWithin image "printf_core" S B)
    {c ctx} (h : DryFacts S ctx c) (s : List (Frame KernelData)) :
    ∃ t o inner w, Thread.enterFn image "vfprintf" c.args c.mem s=some t ∧ CoreChild c inner 0 ∧ inner.mem=dryMem c ∧ Arrived c inner 2 dryPC ∧ S.post (ctx inner) o ∧
      Live c w ∧ StepsLe image (B (ctx inner)+28) t
        (if ((word o.values 0).setWidth 32).msb then block 26 Fn.vfprintf.b26 w o.store s else block 3 Fn.vfprintf.b3 w o.store s) := by
  obtain ⟨t,v,start,front,r⟩ := enter h.room.room s
  obtain ⟨inner,child,mem,call⟩ := dryCall h.room r s
  have entered : ∃ u, Thread.enterFn image "printf_core" inner.args inner.mem (frame 2 dryPC::s)=some u := by
    rw [Thread.enterFn_of_func coreLookup]; exact ⟨_,rfl⟩
  obtain ⟨u,ent⟩ := entered
  have arrival : Arrived c inner 2 dryPC := by
    have next := call; rw [ent] at next
    exact ⟨s,t,u,25,start,ent,front.trans (StepsLe.blockAt lookup next (n:=12) (by decide))⟩
  obtain ⟨o,post,cont⟩ := StepsLe.call body (c:=ctx inner) lookup call (h.entry _ child mem arrival)
  have ret := h.abi _ child mem arrival _ post
  have guard : Frame.accepts (some ⟨64,dryPC⟩) o.tag=true := by rw [ret.1,dryGuard h.room child mem]; decide
  have resume : Thread.enter image "vfprintf" 2 o.values o.store s=some (block 2 Fn.vfprintf.b2 o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; rfl
  have back := cont _ guard resume
  obtain ⟨w,test,live⟩ := dryResult (m:=o.store) (child.live ret) s
  have result := (front.trans back).trans (StepsLe.blockAt lookup test (n:=2) (by decide))
  have count : max 1 (((Fn.vfprintf.ir place_vfprintf).counts 1).length-0)=12 := rfl
  refine ⟨t,o,inner,w,start,child,mem,arrival,post,live,?_⟩
  obtain ⟨n,bound,path⟩ := result
  refine ⟨n,?_,path⟩
  change n≤13+(max 1 (((Fn.vfprintf.ir place_vfprintf).counts 1).length-0)+(B (ctx inner)+1))+2 at bound
  omega

/-- A negative dry pass skips the FILE-processing blocks. The epilogue
returns -1 and leaves the dry pass’s memory unchanged. -/
theorem dryFailure {S : FnSpec KernelData} {B : S.Ctx → Nat} (body : SatisfiesWithin image "printf_core" S B)
    {c ctx} (h : DryFacts S ctx c)
    (reject : ∀ inner, CoreChild c inner 0 → inner.mem=dryMem c → Arrived c inner 2 dryPC → ∀ o, S.post (ctx inner) o → ((word o.values 0).setWidth 32).msb=true ∧ Footer c o.store) :
    ∃ t o inner mid, Thread.enterFn image "vfprintf" c.args c.mem []=some t ∧ CoreChild c inner 0 ∧ inner.mem=dryMem c ∧
      ExecWithin image (B (ctx inner)+39) t o ∧ c.Returns o ∧ word o.values 0=0xffffffff ∧ S.post (ctx inner) mid ∧ o.store=mid.store := by
  obtain ⟨t,mid,inner,w,start,call,mem,arrival,post,live,path⟩ := dryPhase body h []
  obtain ⟨neg,f⟩ := reject inner call mem arrival mid post
  rw [neg,ite_eq_left rfl] at path
  obtain ⟨o,tail_,abi,value,store⟩ := negative f live.sp live.ctrl
  exact ⟨t,o,inner,mid,start,call,mem,path.exec tail_,abi,value,post,store⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf

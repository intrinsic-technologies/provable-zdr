import ProvableZdr.Llama2c.Musl.Stdio.VfprintfControl
import ProvableZdr.Llama2c.Img.Evals332
import ProvableZdr.Llama2c.Img.Evals334

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

inductive OutputSite where | temporary | buffered
def OutputSite.index : OutputSite → Nat | .temporary => 7 | .buffered => 18
def OutputSite.pc : OutputSite → Ptr | .temporary => 0x40bde6 | .buffered => 0x40be81
noncomputable def OutputSite.body : OutputSite → Placement → Body KernelData
  | .temporary => Fn.vfprintf.b7 | .buffered => Fn.vfprintf.b18
noncomputable def OutputSite.returning : OutputSite → Placement → Body KernelData
  | .temporary => Fn.vfprintf.b8 | .buffered => Fn.vfprintf.b19

abbrev savedFormat (c : Call) := base c+16
abbrev linked (site : OutputSite) (c : Call) (m : KernelData) := memStore m (coreSlot c) site.pc

/-- At the two real formatting sites musl passes the original FILE and
format together with the va_list copy and argument tables of the dry pass. -/
theorem outputCall (site : OutputSite) {c m v} (r : Live c v) (bp : word v 5=0)
    (read : Readable m (savedFormat c) 8) (fmt : memLoad m (savedFormat c) 64=word c.args 6)
    (wr : Writable code m (coreSlot c) 8) (s : List (Frame KernelData)) :
    ∃ inner, CoreChild c inner (stream c) ∧ word inner.args 5=0 ∧ inner.mem=linked site c m ∧
      (block site.index site.body v m s).blockStep image=.ofOption
        (Thread.enterFn image "printf_core" inner.args inner.mem (frame (site.index+1) site.pc::s)) := by
  have sp : Value.get 64 v[4]=base c := r.sp
  change Readable m (base c+16) 8 at read
  change Writable code m (base c-8) 8 at wr
  change memLoad m (base c+16) 64=word c.args 6 at fmt
  cases site
  all_goals
    rw [Thread.blockStep_enter lookup]
    first | rw [show OutputSite.body .temporary=Fn.vfprintf.b7 from rfl,Fn.vfprintf.b7_eval] |
      rw [show OutputSite.body .buffered=Fn.vfprintf.b18 from rfl,Fn.vfprintf.b18_eval]
    dsimp only
    simp only [sp,image_code,ite_eq_left read,ite_eq_left wr,fmt]
    rw [Thread.transfer_call_fn]
    refine ⟨(⟨_,_⟩ : Call),?_,?_,?_,rfl⟩
    · exact ⟨r.stream,rfl,r.r12,r.r13,r.r14,rfl,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩
    · exact bp
    · rfl

theorem outputGuard {c inner m} (site : OutputSite) (child : CoreChild c inner (stream c)) (mem : inner.mem=linked site c m)
    (write : Writable code m (coreSlot c) 8) : inner.ret=site.pc := by
  unfold Call.ret; rw [child.sp,mem]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ write

theorem outputResume {c m inner o} (site : OutputSite) (child : CoreChild c inner (stream c)) (mem : inner.mem=linked site c m)
    (wr : Writable code m (coreSlot c) 8) (r : inner.Returns o) (s : List (Frame KernelData)) :
    Thread.ret image (frame (site.index+1) site.pc::s) o=.next (block (site.index+1) site.returning o.values o.store s) := by
  have accept : Frame.accepts (some ⟨64,site.pc⟩) o.tag=true := by rw [r.1,outputGuard site child mem wr]; cases site <;> decide
  rw [Thread.ret_call_of_accepts accept,Thread.enter_of_func lookup]; cases site <;> rfl

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf

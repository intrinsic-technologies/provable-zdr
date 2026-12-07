import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition

/-- The caller of the linked sampler malloc resumes at main block 21. Its
hardware return address is duplicated in the VM's guarded call frame. -/
def samplerStack : List (Frame KernelData) := [.call "main" 21 (some ⟨64,0x401240⟩)]

private theorem samplerStackOk : Img.instrs.lifting.StackOk "malloc" samplerStack := by
  have mallocEntry : Img.image.entry "malloc" = some ⟨Img.Fn.malloc.fn,Img.place_malloc⟩ := rfl
  have mainEntry : Img.image.entry "main" = some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  exact ⟨_,mallocEntry,.call mainEntry rfl (by decide +kernel) (.nil (by decide +kernel))⟩

/-- The real allocator caller can be recovered from the cut independently
of the lift chosen at the preceding main cut. -/
theorem reenterSampler {l s} (here : Here Concrete.carry l .sampler s) :
    let args := argsOf (Machine.ThreadContext.capture s)
    ∃ t, Thread.enterFn Img.image "malloc" args s.external samplerStack=some t ∧
      Agrees Img.instrs.lifting (launchThread Img.image s l.tid (some t)) ∧
      Running (launchThread Img.image s l.tid (some t)) l.tid t ∧ OnlyTask s l.tid := by
  intro args
  obtain ⟨t,entered,agree,run,alone⟩ := enterCut here Img.instrs samplerStack samplerStackOk
    (by intro r hr; simp [samplerStack] at hr)
  refine ⟨t,?_,agree,run,alone⟩
  have f : Img.image.func "malloc"=some (Img.Fn.malloc.ir Img.place_malloc) := rfl
  rw [Thread.enterFn_of_func f]
  exact entered

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

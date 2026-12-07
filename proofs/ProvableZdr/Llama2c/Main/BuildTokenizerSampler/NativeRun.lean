import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import LinuxUserProofs.VM.CallSteps

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem firstInstruction {n : Nat} {u v : Thread KernelData} (path : StepsN Img.image n u v)
    (positive : 0<n) : ∃ w, u.step Img.image=.next w := by
  cases path with
  | zero => omega
  | succ first _ => exact ⟨_,first⟩

theorem AtThread.afterRun {tid x y u v i} (active : AtThread tid x u) (alone : OnlyTask x.machine tid)
    (step : u.step Img.image=.next v)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y []) :
    AtThread tid y v ∧ OnlyTask y.machine tid := by
  obtain ⟨z,accepted,running,agree⟩ := Img.instrs.run_step step active.agrees active.running i
  rw [go] at accepted
  cases accepted
  have next : AtThread tid y v := ⟨agree,running⟩
  have store := thread_step_store step
  rw [active.relation.store,next.relation.store] at store
  exact ⟨next,TaskAlone.of_tasks alone (by rw [store])⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

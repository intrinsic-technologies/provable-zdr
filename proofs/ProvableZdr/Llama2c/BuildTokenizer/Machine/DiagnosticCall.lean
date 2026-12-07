import ProvableZdr.Llama2c.Musl.Fn.Exit
import ProvableZdr.Llama2c.BuildTokenizer.BuildErrors

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The real CALL after fwrite or fprintf pushes its linked return address and enters exit(1). -/
theorem diagnosticExitCall (d : Build.Failure) (v : Regs) (m : KernelData) (stack : Build.Frames)
    (wr : Writable image.code m (Build.slot v) 8) :
    ∃ w t, Thread.enterFn image "exit" w (Build.pushed v m d.guard) (Build.frames (d.label+1) d.guard stack) = some t ∧
      StepsLe image 2 (Build.block d.label d.body v m stack) t ∧
      word w 7 = 1 ∧ word w 4 = Build.slot v ∧ RegistersKeptBut [4,7] v w := by
  obtain ⟨w,step,one,sp,kept⟩ := Build.exitOne d v m stack wr
  have entered : Thread.enterFn image "exit" w (Build.pushed v m d.guard) (Build.frames (d.label+1) d.guard stack) =
      some (LinuxUserProofs.Musl.ExitProof.exitAt 0 (Fn.exit.b0 place_exit) w (Build.pushed v m d.guard)
        (Build.frames (d.label+1) d.guard stack)) := by rw [Thread.enterFn_of_func Llama2c.Exit.func_exit]; rfl
  rw [entered] at step
  exact ⟨w,_,entered,StepsLe.blockAt Build.lookup step (by cases d <;> decide),one,sp,kept⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine

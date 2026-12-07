import ProvableZdr.Spec.Llama2c.TtyLaunch
import ProvableZdr.Llama2c.Basic.ReachableTimers

/-! # The launch facts the startup proofs read

C's startup lemmas (boot, argv tables, auxv tables, the initializer frame and main handoff) read
six facts from the launch. `Startup` names exactly those, so the same proofs serve the v4
launch (`L2LaunchFor.startup`) and the pipe launch (`LaunchFor.startup`, in the game).

`timers` is stated for the descriptions the task's descriptor table references. The frozen v5
`LaunchFor` fixes the child's descriptor table and pipes but not unreferenced inherited
descriptions, so a global `NoArmedTimer` does not follow from it. -/

namespace ProvableZdr.Llama2c

open LinuxUser LinuxUserPrelude ProvableZdr.Spec ProvableZdr.Spec.Llama2c

/-- The launch facts used by the startup proofs. -/
structure Launch.Startup (elf : Prelude.Bytes.Chunked) (s : KernelState) (tid : Tid)
    (launch : Loader.Launch) (input : Loader.Input) : Prop where
  loaded : LoadedWith P elf input launch s tid
  argv : input.argv = releaseArgv
  envp : input.envp = []
  stack : StackRoom s engineStackBytes
  ids : launch.uid = launch.euid ∧ launch.gid = launch.egid ∧ launch.secure = false
  timers : ReachableTimersQuiet s tid
  tidLimit : tid.val < pidMaxLimit

end ProvableZdr.Llama2c

namespace ProvableZdr.Spec.Llama2c

open LinuxUser LinuxUserPrelude

/-- The v4 launch's startup facts. Every v4 description is on the tty, so none is a timerfd. -/
theorem L2LaunchFor.startup {elf s tid launch input body sys user tty ckpt tok}
    (h : L2LaunchFor elf s tid launch input body sys user tty ckpt tok) :
    Llama2c.Launch.Startup elf s tid launch input := by
  refine ⟨h.loaded,h.argv,h.envp,h.stack,h.ids,?_,h.tidOk.2.1⟩
  intro fd f state deadline found target
  simp only [descriptorFile?,Bind.bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,_,_,_,_,_,get⟩ := found
  rw [h.ttyOnly _ f get] at target
  cases target

end ProvableZdr.Spec.Llama2c

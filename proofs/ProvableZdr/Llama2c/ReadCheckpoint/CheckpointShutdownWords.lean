import ProvableZdr.Llama2c.Main.Exit.Status
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.BuildTransformer.Stack
import ProvableZdr.Llama2c.Main.StartupLegs.Reached

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.CallLegs Llama2c.Main.Exit

private theorem reachedEndpoint {l : Launch} {n t u} (span : Span n t u)
    {x : State image} (reached : Reached l x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) :
    ∃ y : State image, Reached l y.machine ∧ Agrees instrs.lifting y ∧ Running y l.tid u := by
  obtain ⟨i, bound, walk⟩ := span
  clear bound n
  induction walk generalizing x with
  | stop eq => exact eq ▸ ⟨x, reached, ag, run⟩
  | move _ _ step _ _ ih =>
    obtain ⟨y, go, running, agrees⟩ := instrs.run_step step ag run {}
    exact ih (reached.step (step_next go).1) agrees running

/-- Recover the machine loads from the five physical words at the reached
    libc entry. The actual caller determines whether the status is zero or one. -/
theorem checkpointExitWords {l : Launch} {s : KernelState} (words : ShutdownWords l)
    (pc : AtPC l s 0x401040) : EntryWords s.external := by
  obtain ⟨fini, weak, lock, tid, byte, flag⟩ := words s pc
  have load {a n value} (w : Word s a n value) (positive : 0 < n) (fit : value < 2 ^ (8*n)) :=
    Llama2c.Main.BuildTokenizerSampler.loadOfWord (w.readable positive) positive (w.bound positive) w fit
  have small : l.tid.val < 2^32 := by
    have h := l.ok.child.2.1
    unfold pidMaxLimit at h
    omega
  intro t current
  cases Option.some.inj (pc.current.symm.trans current)
  exact ⟨⟨⟨fini.readable (by decide), load fini (by decide) (by decide)⟩,
    ⟨weak.readable (by decide), load weak (by decide) (by decide)⟩,
    ⟨lock.readable (by decide), load lock (by decide) (by decide)⟩,
    tid.readable (by decide), flag.readable (by decide)⟩,
    load tid (by decide) small, fini.choose, fini.choose_spec.1⟩

/-- Replay the call with ordinary decisions. Its nominal endpoint is reached
    from the launch, so `ShutdownWords` applies to precisely the pushed store.
    Timer-shifted replays subsequently use the same memory view. -/
theorem checkpointExitWordsAfterCall {l : Launch} {n t u args mem frames}
    (words : ShutdownWords l) (span : Span n t u)
    (enter : Thread.enterFn image "exit" args mem frames = some u)
    {x : State image} (reached : Reached l x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) :
    ExitReads mem ∧ memLoad mem 0x4180a8 32 = BitVec.ofNat 32 l.tid.val ∧
      ∃ sp, mem.currentSpace? = some sp := by
  obtain ⟨y, hy, ay, ry⟩ := reachedEndpoint span reached ag run
  obtain ⟨task, hit, phase⟩ := ry.user
  have physical : mem = y.machine.external := (Thread.enterFn_store enter).symm.trans
    (((ay.tasks l.tid _ ry.position).user hit phase).2.2.2.2.2)
  have where_ : Thread.pc image u = some 0x401040 := by
    rw [Thread.enterFn_of_func Llama2c.Exit.func_exit] at enter
    cases enter
    change (image.entry "exit").map _ = some _
    rfl
  have rip := Option.some.inj ((Llama2c.Main.Startup.Instruction.fetch ay ry).1.symm.trans where_)
  exact physical ▸ checkpointExitWords words ⟨hy, ry.current, ry.user, rip⟩ l.tid ry.current

end ProvableZdr.Llama2c.ReadCheckpoint

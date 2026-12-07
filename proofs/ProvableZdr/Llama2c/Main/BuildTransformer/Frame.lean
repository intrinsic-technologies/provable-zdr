import ProvableZdr.Llama2c.Launch.StateSlot
import ProvableZdr.Llama2c.CallLegs.Shutdown
import ProvableZdr.Llama2c.Main.BuildTransformer.Stack

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86Proofs LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete ProvableZdr.Llama2c.Main.BuildTokenizerSampler

theorem loadWord {s : KernelState} {a v : BitVec 64} (held : Word s a 8 v.toNat) :
    memLoad s.external a 64 = v := by
  have native := CallLegs.wordOfLoad (s := s) (sp := held.choose) held.choose_spec.1 (held.readable (by decide)) (held.bound (by decide))
  exact BitVec.eq_of_toNat_eq (native.unique held (BitVec.isLt _) v.isLt)

theorem checkpointConfigOfStore {s t : KernelState} {addr : BitVec 64}
    (store : t.external = s.external) (config : CheckpointConfigAt s addr) :
    CheckpointConfigAt t addr := by
  simpa only [CheckpointConfigAt, store] using config

theorem checkpointFilesOfStore {l H base} {s t : KernelState} (store : t.external = s.external)
    (files : CheckpointFiles l H s base) : CheckpointFiles l H t base := by
  obtain ⟨path, modelFd, freeFd, unmapped, zero⟩ := files
  constructor <;> rw [store] <;> assumption

/-- The native reader and builder preserve the captured FS base and direction flag as
    well as every main-local byte, including the two prompt terminators. -/
theorem mainLocalsMemOfStore {l H base} {s t : KernelState} (store : t.external = s.external)
    (fs : word (argsOf (ThreadContext.capture t)) 53 = word (argsOf (ThreadContext.capture s)) 53)
    (df : (argsOf (ThreadContext.capture t))[22].get 1 = (argsOf (ThreadContext.capture s))[22].get 1)
    (locals : MainLocalsMem l H s base) : MainLocalsMem l H t base := by
  refine ⟨?_, ?_, ?_, ?_, fs.trans locals.fs, df.trans locals.df, locals.abi, locals.top,
    ?_, locals.layout, ?_, ?_, ?_, ?_⟩
  · simpa only [store] using locals.mode
  · simpa only [store] using locals.argvHigh
  · simpa only [store] using locals.user
  · simpa only [store] using locals.system
  · simpa only [store] using locals.heap
  · simpa only [store] using locals.noFiles
  · simpa only [store] using locals.sentinels
  · simpa only [store] using locals.beforeChat
  · apply locals.pristine.ofFields
    · simp only [Spec.Llama2c.pipeBytes, store]
    · simp only [Spec.Llama2c.pipeBytes, store]
    · simpa only [store] using locals.pristine.empty
    · intros; rw [store]

end ProvableZdr.Llama2c.Composition.CallLegs

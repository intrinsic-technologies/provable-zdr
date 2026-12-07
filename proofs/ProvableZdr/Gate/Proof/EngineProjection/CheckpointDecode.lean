import LinuxUserProofs.Process.CheckpointCall
import LinuxUserProofs.Memory

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory

/-- A non-replacing mapping reads one placement or refusal. A malformed packet
can only stop in the input decoder. -/
theorem decodeNonreplacing (k : KernelData) (args : Mmap.Arguments) (form : Mmap.Form)
    (nonreplace : args.replaces = false) (answers : List Answer) (cpu : CpuInfo) :
    (∃ e, (Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor args form).run
      {kernel := k,answers,cpu} = .error (.input e)) ∨
    ∃ (choice : Mmap.Choice (LinuxUserProofs.Memory.space k) k.placementFloor args form) (rest : List Answer),
      answers = choice.toAnswers ++ rest := by
  cases answers with
  | nil => exact .inl ⟨.missing,rfl⟩
  | cons head rest =>
    cases head with
    | value address =>
      by_cases valid : args.Candidate (LinuxUserProofs.Memory.space k) k.placementFloor address
      · exact .inr ⟨.allocated ⟨address,valid⟩,rest,rfl⟩
      · exact .inl ⟨.invalid,by simp [Mmap.Choice.read,readAnswer,valid]; rfl⟩
    | error err =>
      by_cases valid : form.mayFailWith args err = true
      · exact .inr ⟨.failed err valid,rest,by simp [Mmap.Choice.toAnswers,nonreplace]⟩
      · exact .inl ⟨.invalid,by simp [Mmap.Choice.read,readAnswer,nonreplace,valid]; rfl⟩
    | bytes _ | ok | flag _ | yield | interrupt => exact .inl ⟨.invalid,rfl⟩

/-- An `mmap` choice reads back from its own answers, at the `ExampleProofs` address space the gate's
statements use. the proofs package's `mmap_read_toAnswers` states it at
`LinuxUserProofs.Memory.space`, the same definition (lean-x86's `ExampleProofs` lemma of this
name is in `SyscallChoices`, which the gate does not import). -/
theorem mmapReadAnswers {cpu : CpuInfo} (kernel : KernelData) (args : Mmap.Arguments) {form : Mmap.Form}
    (choice : Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor args form) (rest : List Answer) :
    (Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor args form).run
      {kernel,answers := choice.toAnswers ++ rest,cpu} = .ok (choice,{kernel,answers := rest,cpu}) :=
  LinuxUserProofs.EngineProjection.mmap_read_toAnswers kernel args choice rest

end ProvableZdr.Gate.Proof.EngineProjectionCases

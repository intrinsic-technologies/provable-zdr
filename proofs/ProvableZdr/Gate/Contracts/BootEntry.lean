import ProvableZdr.Gate.Proof.BootModel
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private theorem free_of_empty (s : KernelState) (empty : s.external.openFiles.openFiles = ∅) :
    EngineSocketFree s := by
  intro tid task space _ _ _ fd f desc
  unfold descriptorFile? at desc
  simp [empty] at desc

/-- Successful PID-1 creation from a boot that hands init no descriptors or open files (as
`sBoot`'s) closes the empty descriptor table and installs the static ELF entry. -/
private theorem loaded_entry (p : Machine.Platform) (exe : Loader.Executable)
    (arguments : List (List UInt8)) (options : List (List UInt8 × List UInt8))
    (cfg : Loader.Configuration) (boot : Loader.Inherited)
    (choice : Loader.Choice) (s : KernelState)
    (h : (Loader.loadInit p exe arguments options cfg boot choice).toOption = some s)
    (isFresh : LinuxLemmas.Fresh boot) (static : exe.interpreterHeader = none) :
    s.RIP = BitVec.ofNat 64 (Loader.entryPoint exe choice none) ∧
    s.external.openFiles.openFiles = ∅ := by
  rw [LinuxLemmas.loadInit_build_fresh_static isFresh static h]
  exact ⟨rfl, rfl⟩

private theorem static_header : ((readExecutable gateElf).toOption.map fun exe =>
    (exe.entry, exe.type)) = some (0x400000, Elf.ET_EXEC) := by decide +kernel

theorem GateContract.bootEntry {b s} (_ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) :
    s.RIP = 0x400000 ∧ EngineSocketFree s := by
  unfold sBoot at loaded
  cases e : readExecutable gateElf with
  | error err => simp [e, Except.toOption] at loaded
  | ok exe =>
    have info := static_header
    simp [e, Except.toOption] at info
    simp only [e, Except.toOption] at loaded
    obtain ⟨rip, empty⟩ := loaded_entry P exe _ _ _ _ b.choice s loaded ⟨rfl, rfl, rfl⟩
      (LinuxLemmas.gate_static e)
    exact ⟨by simpa [info.1, info.2, Loader.entryPoint, Loader.add64, Loader.wordModulus,
      Loader.bias, Loader.Executable.isPie, Elf.ET_EXEC, Loader.ET_DYN] using rip,
      free_of_empty s empty⟩

end ProvableZdr.Gate.Proof

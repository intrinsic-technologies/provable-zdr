import ProvableZdr.Spec.Gate.Root

namespace ProvableZdr.Llama2c.Deploy
open LinuxUser LinuxUser.Loader ProvableZdr.Spec

set_option maxRecDepth 8192

private theorem parsed : (readExecutable Gate.engineElf).toOption.isSome := by decide +kernel

def program : Executable := (readExecutable Gate.engineElf).toOption.get parsed

theorem read_engine : readExecutable Gate.engineElf = .ok program := by
  have ok {e : Except Elf.Error Executable} (h : e.toOption.isSome) :
      e = .ok (e.toOption.get h) := by
    cases e with
    | error _ => cases h
    | ok _ => rfl
  exact ok parsed

def choice : Choice :=
  { stackTop := 140737488351232, stackAlign := 0, randomizeBrk := false, brkOffset := 0,
    random := List.replicate 16 0, loadBias := 0 }

theorem possible : choice.Possible program where
  stackAligned := by decide
  stackBelow := by decide
  stackRange := by decide
  align := by decide
  brkAligned := by decide
  brkRange := by decide
  brkFixed := fun _ => rfl
  random := rfl
  loadBiasAllowed := by decide +kernel
  interpreterPresent := by decide +kernel
  interpreterAligned := by decide

end ProvableZdr.Llama2c.Deploy

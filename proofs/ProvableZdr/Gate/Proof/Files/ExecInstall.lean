import ProvableZdr.Gate.Proof.Files.Departed
import ProvableZdr.Gate.Proof.Files.ExitMemory
import ProvableZdr.Gate.Proof.Files.ExitThread

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

namespace ExecInstall

private def Returns {α} (act : SysM α) (p : α → Prop) : Prop :=
  ∀ ctx last val, act.run ctx = .ok (val,last) → p val

private theorem tail {α β} {act : SysM α} {f : α → SysM β} {p : β → Prop}
    (rest : ∀ x, Returns (f x) p) : Returns (act >>= f) p := by
  intro ctx last val ok
  obtain ⟨x,mid,_,ran⟩ := sysm_bind_ok ok
  exact rest x mid last val ran

end ExecInstall
end ProvableZdr.Gate.Proof.Files

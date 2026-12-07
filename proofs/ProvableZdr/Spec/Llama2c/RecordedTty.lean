import LinuxUser.Tty
import LinuxUser.FileSystem.FileMetadata

/-! The v4 launch uses Option for two recorded tty facts. Preserve the frozen v4
source and its known/unknown values on the gate kernel's Recorded interface.
The checkpoint metadata also records its maximum file size. Only the original Llama2c namespace activates these coercions. -/
namespace ProvableZdr.Spec.Llama2c
open LinuxUser

scoped instance : Coe (Option Tty.Node) (Recorded Tty.Node) := ⟨Recorded.ofOption⟩
scoped instance : Coe (Option Tty.Termios) (Recorded Tty.Termios) := ⟨Recorded.ofOption⟩

scoped instance : Coe (Option MaxBytesBounds) (Recorded MaxBytesBounds) := ⟨Recorded.ofOption⟩

/-- The frozen metadata literal omits the type of its bound. Coercion from Option
happens after elaborating that literal, so give its constructor name explicitly. -/
scoped macro_rules
  | `(some (.exact $n)) => `(some (MaxBytesBounds.exact $n))

end ProvableZdr.Spec.Llama2c

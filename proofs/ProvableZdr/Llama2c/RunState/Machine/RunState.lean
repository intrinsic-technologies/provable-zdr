import ProvableZdr.Llama2c.RunState.Machine.MessagePhysical
import ProvableZdr.Llama2c.RunState.Machine.MessageNative
import ProvableZdr.Llama2c.RunState.Machine.Row
import ProvableZdr.Llama2c.Pipe.Device

namespace ProvableZdr.Llama2c.RunState.Machine
open Spec Composition Composition.CallLegs

/-- The constructor's native row and its exact-prefix site cover share the
    sixteen allocation decisions and the physical status-1 continuation. -/
theorem runStateAndSites {l : Launch} (device : PipeDevice l) :
    NativeCallAt Concrete.carry l .state ∧ SiteInterval l .state (some .transformerBack) :=
  rowOfMessage device (fun _ _ cut entry => messageNativeWriter cut entry) (messageSuffix device)

theorem runState : ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l →
    PipeDevice l → NativeCallAt Concrete.carry l .state :=
  fun _ _ _ device => (runStateAndSites device).1

theorem sites (l : Launch) : SiteInterval l .state (some .transformerBack) :=
  (runStateAndSites (Pipe.device l)).2

end ProvableZdr.Llama2c.RunState.Machine

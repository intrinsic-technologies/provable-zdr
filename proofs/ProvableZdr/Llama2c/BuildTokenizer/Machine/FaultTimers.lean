import ProvableZdr.Llama2c.BuildTokenizer.FaultProcess

namespace ProvableZdr.Llama2c.BuildTokenizer
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem FaultProcess.afterTimers {m k tid} (h : FaultProcess m tid) (timers : TimersExpired m k) :
    FaultProcess k tid := by
  induction timers with
  | refl => exact h
  | expire tm found target armed rest ih =>
    apply ih
    obtain ⟨task,proc,one,group,handler,soft⟩ := h
    exact ⟨task,proc,⟨one.found,one.group,one.alone,one.robust,one.outsideInit,one.children,
      one.modeled,one.external,one.notifying,one.zombies⟩,group,handler,soft⟩

end ProvableZdr.Llama2c.BuildTokenizer

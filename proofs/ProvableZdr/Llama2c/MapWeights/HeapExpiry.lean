import ProvableZdr.Llama2c.Calls.SlotLayout
import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Mallocng.AuxvFrame
import ProvableZdr.Llama2c.MapWeights.KernelFrame

namespace ProvableZdr.Llama2c.MapWeights

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

theorem readerKernelExpiry {m : KernelData} {file opened state deadline} (time : TimeState)
    (found : m.openFiles.openFiles.get? file = some opened) (target : opened.target = .timerfd state)
    (armed : state.timer = .armed deadline) : ReaderKernel m (expiredKernel m file state deadline time) := by
  have times := (TimersExpired.refl m).appendExpiry time found target armed
  have frame : TimerFrame m (expiredKernel m file state deadline time) := by
    have h := times.mapKernel (fun x => {m with openFiles := x.openFiles, time := x.time})
      (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm, rfl⟩)
    exact h
  exact ⟨rfl, rfl, rfl, ⟨fun _ _ before st => timers_static_lookup times before st,
    fun _ _ h => frame.armedAtEntry h, frame.count⟩, rfl, rfl⟩

theorem heapHereExpiry {m : KernelData} {E H tp keep rsp below above}
    (h : Llama2c.Calls.HeapHere E H tp keep m rsp below above)
    {file opened state deadline} (time : TimeState) (found : m.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .timerfd state) (armed : state.timer = .armed deadline) :
    Llama2c.Calls.HeapHere E H tp keep (expiredKernel m file state deadline time) rsp below above := by
  refine ⟨⟨h.window.low, h.window.high, readable_expired h.window.read, writable_expired h.window.write,
    AllInjective.expired h.window.injective⟩, h.inv.expired, h.sys.expiredKernel time found target armed,
    h.errno.expired, h.tpOut, h.stackOff, h.tpOff, h.errnoOff, ?_, h.keepOff,
    fun k member => readable_expired (h.keepMapped k member)⟩
  intro fresh
  exact (h.auxv fresh).transfer (fun rd _ => readable_expired rd) (fun _ _ _ => rfl)

end ProvableZdr.Llama2c.MapWeights

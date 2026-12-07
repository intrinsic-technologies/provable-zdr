import ProvableZdr.Llama2c.RunState.KernelPath
import ProvableZdr.Llama2c.Free.Timers

namespace ProvableZdr.Llama2c.RunState.Machine
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Mallocng

theorem currentOnPath {a b} (path : KernelPath a b) : b.current = a.current := by
  induction path with
  | refl => rfl
  | stores _ write ih =>
    obtain ⟨_,rfl⟩ := write.eq
    exact ih
  | returned _ post ih => exact post.frame.current.trans ih

private theorem timersAfterWrites {a b writes tid} (edit : KeptBytes a b writes)
    (before : Free.ReturnTimers a tid) : Free.ReturnTimers b tid := by
  intro s history
  obtain ⟨back,rfl⟩ := edit.eq
  let old : KernelState := {s with external := a}
  have quiet := before old (.refl a)
  apply Musl.Stdio.expiredReachableTimers (s := {old with external := {a with backing := back}}) history
  exact quiet

/-- Only timers reachable from the caller's descriptors must stay quiet. Any
    other armed timer can expire between two of the returned field allocations. -/
theorem timersOnPath {a b tid} (path : KernelPath a b) (current : a.current = some tid)
    (timers : Free.ReturnTimers a tid) : Free.ReturnTimers b tid := by
  induction path with
  | refl => exact timers
  | stores _ edit ih => exact timersAfterWrites edit ih
  | @returned call out _ _ _ before post ih =>
    intro s history
    let prior : KernelState := {s with external := call.call.mem}
    have quiet : ReachableTimersQuiet prior tid := ih prior (.refl _)
    exact Free.ReturnTimers.ofHeap (s := prior) ((currentOnPath before).trans current) quiet
      post.frame.kernel s history

end ProvableZdr.Llama2c.RunState.Machine

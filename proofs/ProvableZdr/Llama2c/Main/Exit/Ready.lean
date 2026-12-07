import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Pipe.SinkReturn
import LinuxUserProofs.VM.ExitCallTimers

namespace ProvableZdr.Llama2c.Main.Exit

open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete

/-- The child can enter exit_group at a reached cut. The process witnesses come
from the carry at this machine, including its current socket table. -/
theorem kernelReady {l : Launch} {s : KernelState} (facts : KernelFacts l s) :
    ExitReady s.external l.tid := by
  obtain ⟨task, proc, staged, groupExit, _⟩ := facts.staged
  refine ⟨facts.quiet.current, Nat.lt_trans (by decide : 0 < 1) l.ok.child.1,
    task, proc, ?_, groupExit⟩
  exact ⟨staged.found, staged.group, staged.alone, staged.robust,
    .inl staged.outsideInit, staged.children, staged.modeled, staged.notifying,
    staged.zombies⟩

/-- The accepted pipe write updates the sink and notifies its epoll readers.
Neither operation changes the task or process that will exit. -/
theorem readyAfterWrite {k : KernelData} {tid : Tid} (ready : ExitReady k tid)
    (id : PipeId) (queue : LinuxUser.Pipe) : ExitReady (Pipe.afterWrite k id queue) tid := by
  obtain ⟨quiet, positive, task, proc, alone, fresh⟩ := ready
  refine ⟨quiet, positive, task, proc, ?_, fresh⟩
  exact ⟨alone.found, alone.group, alone.alone, alone.robust, alone.namespaceReady,
    alone.children, alone.modeled, alone.notifying, alone.zombies⟩

/-- At the physical exit cut the same task which reached the cut is exit-ready. -/
theorem readyAtCut {l : Launch} {s : KernelState} (here : Here Concrete.carry l .exit s) :
    ExitReady s.external l.tid := by
  obtain ⟨ds, H, _, rfl, cut⟩ := here.2.1
  exact kernelReady cut.kernel

/-- Every returned pipe write preserves exit readiness, including allocation
failure and a fault while gathering the iovec. -/
theorem readyAfterPacket {ctx out : Syscalls.Context} {id : PipeId} {queue : LinuxUser.Pipe}
    {n segments : Nat} {bytes : List UInt8} {value : BitVec 64} {tid : Tid}
    (ready : ExitReady ctx.kernel tid)
    (packet : Pipe.writePacket ctx id queue n segments bytes = .ok (.returns value, out)) :
    ExitReady out.kernel tid := by
  unfold Pipe.writePacket at packet
  split at packet
  · contradiction
  · split at packet
    · cases packet
      exact readyAfterWrite ready _ _
    · contradiction
  · cases packet
    exact readyAfterWrite ready _ _
  · split at packet
    · cases packet
      exact readyAfterWrite ready _ _
    · contradiction

theorem readyAfterTimers {k u : KernelData} {tid : Tid} (ready : ExitReady k tid)
    (timers : TimersExpired k u) : ExitReady u tid := by
  induction timers with
  | refl => exact ready
  | expire _ _ _ _ _ ih => exact ih ready.expired

/-- The native flush's accepted write, including the syscall entry, user-phase
reply and arbitrary timer expiries, preserves the final exit_group precondition. -/
theorem readyAfterFlush {k start returned finish : KernelData} {tid : Tid}
    {ctx out : Syscalls.Context} {id : PipeId} {q : LinuxUser.Pipe}
    {n segments : Nat} {bytes : List UInt8} {value : BitVec 64}
    (ready : ExitReady k tid) (before : TimersExpired k start)
    (enter : PhaseChanged start ctx.kernel tid)
    (packet : Pipe.writePacket ctx id q n segments bytes = .ok (.returns value, out))
    (leave : PhaseChanged out.kernel returned tid) (after_ : TimersExpired returned finish) :
    ExitReady finish tid := by
  have pending := (readyAfterTimers ready before).phaseChanged enter
  exact readyAfterTimers ((readyAfterPacket pending packet).phaseChanged leave) after_

end ProvableZdr.Llama2c.Main.Exit

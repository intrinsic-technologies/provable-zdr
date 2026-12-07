import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotMain
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveEdge
import ProvableZdr.Gate.Proof.Sub.MTruncate.Issue
import ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrent

/-! The two exports with the child-slot invariant (`SlotMain`) plugged in.

`childPresentRouted` and `truncateGoneRouted` take the source facts (`MachineInv`,
`Extra.KernelStop`, the `CallSetup` and frame archives) through `Src`, init's empty signal table
(G5, a carried fact), and the routed premises of the slot invariant:

* `ChildSlotStep Src`, `BootSlotClear Src` and `ForkArmed Src`,
* `Pid1WaitBlockedKept` and `Pid1NoStaleWait`.

`Pid1PendingCurrent` is `PendingCurrent.of_prefix`, and `Pid1WaitExactResult` is
`wait_exact_result`. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser

/-- A pending PID-1 call holds the CPU. -/
theorem pendingCurrent : Pid1PendingCurrent :=
  fun inv machines found phase => KfFields.PendingCurrent.of_prefix inv machines found phase

/-- `Pid1WaitExactResult` from the source facts and the routed no-stale fact. -/
theorem waitExact {Src : List Edge → KernelState → Prop}
    (srcMachine : ∀ {h : List Edge} {s : KernelState}, Src h s → MachineInv s)
    (srcStop : ∀ {h : List Edge} {s : KernelState}, Src h s → Extra.KernelStop h s)
    (fresh : Pid1NoStaleWait) : Pid1WaitExactResult Src :=
  fun inv src step call pid nr arg flags big small res nonneg =>
    wait_exact_result inv (srcMachine src) (srcStop src) fresh step call pid nr arg flags big small res
      nonneg

/-- `WaitArgOutstanding` from the child-slot invariant (`pid1_wait4_arg_outstanding`). -/
theorem waitArgRouted {Src : List Edge → KernelState → Prop}
    (srcMachine : ∀ {h : List Edge} {s : KernelState}, Src h s → MachineInv s)
    (srcStop : ∀ {h : List Edge} {s : KernelState}, Src h s → Extra.KernelStop h s)
    (srcPrior : ∀ {h : List Edge} {s : KernelState}, Src h s → CallSetup.PriorTransfers h)
    (srcFrames : ∀ {h : List Edge} {s : KernelState}, Src h s → Census.Prov.FrameArchive h)
    (slot : ChildSlotStep Src) (boot : BootSlotClear Src) (armed : ForkArmed Src)
    (blocked : Pid1WaitBlockedKept) (fresh : Pid1NoStaleWait) : WaitArgOutstanding Src := by
  intro h s w inv src past k x c tid at_ call pid nr child clean
  refine pid1_wait4_arg_outstanding slot boot armed (waitExact srcMachine srcStop fresh) blocked
    pendingCurrent inv (srcPrior src) (srcFrames src) past k x c tid at_ call pid nr child ?_
  rintro ⟨m, y, c', n, got, call', pid', nr', res', neg, _⟩
  have mem : y ∈ h.take k := List.mem_of_getElem? got
  have := clean y mem c' n call' pid' nr' res'
  omega

/-- **Export.** The outstanding child's process is present while no PID-1 `wait4` has failed. -/
theorem childPresentRouted {Src : List Edge → KernelState → Prop}
    (srcMachine : ∀ {h : List Edge} {s : KernelState}, Src h s → MachineInv s)
    (srcStop : ∀ {h : List Edge} {s : KernelState}, Src h s → Extra.KernelStop h s)
    (srcPrior : ∀ {h : List Edge} {s : KernelState}, Src h s → CallSetup.PriorTransfers h)
    (srcFrames : ∀ {h : List Edge} {s : KernelState}, Src h s → Census.Prov.FrameArchive h)
    (initEmpty : ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      Survive.InitActionsEmpty s.external)
    (slot : ChildSlotStep Src) (boot : BootSlotClear Src) (armed : ForkArmed Src)
    (blocked : Pid1WaitBlockedKept) (fresh : Pid1NoStaleWait) : ChildPresentNoFailedWait Src :=
  childPresent srcMachine srcStop initEmpty
    (waitArgRouted srcMachine srcStop srcPrior srcFrames slot boot armed blocked fresh)

end ProvableZdr.Gate.Proof.Sub.MTruncate

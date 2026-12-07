import ProvableZdr.Gate.Proof.Machine.ProcessExitMemory
import ProvableZdr.Gate.LinuxLemmas.Futex

namespace ProvableZdr.Gate.Proof.Quiet.ExitCleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Walk
open Files.WriteActions Files.WriteActions.KernelKeeps KernelFrame

/-- Scalar memory stores and changes to the tasks selected by a futex wake are the
only effects of robust-list and child-TID cleanup. -/
class Operations (I : KernelData → Prop) : Prop where
  stores {k u} : I k → StoreEdits k u → I u
  wake {k : KernelData} (tid : Tid) : I k →
    I ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid)

variable {I : KernelData → Prop} [ops : Operations I]

omit ops in
private theorem read {α} {op : SysM α} (r : Reads op) : KernelKeeps I op :=
  fun h ran => r ran ▸ h

private theorem store (addr value) : KernelKeeps I (writeUser32 addr value) :=
  fun h ran => ops.stores h (Procs.MemoryFrame.scalar_edits (n := 4) ran)

omit ops in
private theorem getThen {α} {f : Context → SysM α}
    (rest : ∀ c, I c.kernel → KernelKeeps I (f c)) : KernelKeeps I (get >>= f) :=
  fun {c _ _} h ran => rest c h h (Transfers.run_get_bind ran)

omit ops in
private theorem put {u : KernelData} (good : I u) : KernelKeeps I (setKernel u) := by
  rintro _ _ _ _ ⟨⟩
  exact good

local macro "cleanup_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact read (Reads.read32 _)
  | with_reducible exact read (Reads.read64 _)
  | with_reducible apply store
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

omit ops in
/-- The waiter choice reads the answers only (`LinuxLemmas.Futex`). -/
private theorem waiterChoice (eligible : List Tid) (count : Nat) :
    KernelKeeps I (Futex.WaiterChoice.read eligible count) :=
  read (fun ran => LinuxLemmas.Futex.waiterChoice_kernel ran)

omit ops in
/-- The kernel wake's key-lookup choice reads the answers only (`LinuxLemmas.Futex`). -/
private theorem kernelWake : KernelKeeps I Futex.KernelWakeChoice.read :=
  read (fun ran => LinuxLemmas.Futex.kernelWakeChoice_kernel ran)

/-- A wake reads its waiters from the answers only (`LinuxLemmas.Futex`, lean-x86), then wakes them. -/
private theorem wake (key count bits) : KernelKeeps I (Futex.wake key count bits) := by
  have woken (selected : List Tid) : KernelKeeps I (modifyKernel fun k =>
      selected.foldl (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k) := by
    rintro ctx _ _ held ⟨⟩
    exact List.foldlRecOn (motive := I) selected _ held (fun _ ih tid _ => ops.wake tid ih)
  unfold Futex.wake
  repeat' first
    | with_reducible exact KernelKeeps.getState
    | with_reducible exact waiterChoice _ _
    | with_reducible exact woken _
    | cleanup_step

private theorem wakeAt (addr) :
    KernelKeeps I (Futex.wakeAt addr) := by
  unfold Futex.wakeAt
  repeat' first
    | with_reducible exact kernelWake
    | with_reducible apply put (ops.stores (by assumption) ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitMemory ProvableZdr.Gate.Proof.Procs.MemoryFrame.futexLookup) (by assumption)))
    | with_reducible apply read (Reads.futexBacking ..)
    | with_reducible apply wake
    | with_reducible apply getThen; intro c prior
    | cleanup_step

private theorem death (caller addr pi pending) :
    KernelKeeps I ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath)
      caller addr pi pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.handleDeath))))
  repeat' first | with_reducible apply wakeAt | cleanup_step

private theorem walk (caller head offset pending fuel word) :
    KernelKeeps I ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk)
      caller head offset pending fuel word) := by
  induction fuel generalizing word with
  | zero => exact KernelKeeps.ret _
  | succ n ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    repeat' first | with_reducible apply ih | with_reducible apply death | cleanup_step

/-- A successful cleanup preserves every observation closed under its two effects. -/
theorem cleanup (tid t shared) : KernelKeeps I (Exit.cleanup tid t shared) := by
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible apply walk
    | with_reducible apply death
    | with_reducible apply wakeAt
    | cleanup_step

end ProvableZdr.Gate.Proof.Quiet.ExitCleanup

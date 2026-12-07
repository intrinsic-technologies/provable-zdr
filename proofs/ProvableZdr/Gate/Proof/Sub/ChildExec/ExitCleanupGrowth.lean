import ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecNoGrowth
import ProvableZdr.Gate.Proof.Machine.ProcessExitMemory
import ProvableZdr.Gate.LinuxLemmas.UserMemory

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGrowth
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs
open KernelFrame
open Sub.IoRetry.GrewWalk Sub.ExecIsolation.ExecNoGrowthProof

local macro "unfold_priv " mod:ident name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes name.getId.eraseMacroScopes)))

private abbrev SelectedSpace (k : KernelData) (sp : AddressSpaceId) :=
  ∀ t, k.currentTask? = some t → t.space = sp

private theorem selected {k u sp} (atBase : SelectedSpace k sp) (trace : StoreEdits k u) :
    SelectedSpace u sp := by
  cases MemoryFrame.of_stores trace
  exact atBase

private theorem readBytes {k sp} (atBase : SelectedSpace k sp) (a : BitVec 64) (n : Nat) :
    Own sp (StoreEdits k) (readUserBytes a n) := by
  unfold readUserBytes
  repeat' first
    | with_reducible apply Own.access (fun h => selected atBase h)
    | with_reducible apply Own.space
    | own_packet

local macro "no_grow" : tactic => `(tactic| (try dsimp only) <;> first
  | exact Files.NoGrowth.answer | exact quiet_get | exact quiet_task
  | with_reducible apply Files.NoGrowth.pure
  | exact quiet_throw _ (fun _ _ _ _ h => by cases h)
  | exact quiet_modify _
  | (unfold modifyKernel setKernel; exact quiet_modify _)
  | (unfold setKernel; exact quiet_modify _)
  | with_reducible apply Files.NoGrowth.branch
  | with_reducible refine Files.NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Files.NoGrowth.bind ?_ (fun _ => ?_)
  | split)

private theorem scalar {k sp} (atBase : SelectedSpace k sp) (addr : BitVec 64) (value : BitVec 32) :
    Own sp (StoreEdits k) (writeUser32 addr value) := by
  refine ⟨fun prior ran => prior.trans (MemoryFrame.scalar_edits (n := 4) ran),?_⟩
  intro c sid a n rem held fail
  unfold writeUser32 at fail; unfold_writeUserScalar at fail
  rcases KWalk.run_bind_error fail with bad | ⟨_,mid,_,bad⟩
  · exact (Own.access (sp := sp) (S := StoreEdits k) (fun h => selected atBase h) ..).grew held bad
  · apply False.elim
    apply (show Files.NoGrowth _ from ?_) mid sid a n rem bad
    have fault (a : BitVec 64) (n : Nat) : Files.NoGrowth (failStore a n) := by
      unfold failStore modifyKernel setKernel; exact quiet_modify _
    have success : Files.NoGrowth (readSucceedsOr Errno.EFAULT) := by
      unfold readSucceedsOr
      repeat' no_grow
    repeat' first | with_reducible apply fault | with_reducible apply success | no_grow

private theorem wakeQuiet (a : BitVec 64) : Files.NoGrowth (Futex.wakeAt a) := by
  have chooseFrom (xs : List Tid) (n : Nat) : ∀ remaining selected distinct waiting full,
      Files.NoGrowth ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.WaiterChoice.readFrom)
        xs n remaining selected distinct waiting full) := by
    intro remaining
    induction remaining with
    | zero =>
      intro selected distinct waiting full
      unfold_priv LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.WaiterChoice.readFrom
      repeat' no_grow
    | succ remaining ih =>
      intro selected distinct waiting full
      unfold_priv LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.WaiterChoice.readFrom
      repeat' first | exact ih _ _ _ _ | no_grow
  have choose (xs : List Tid) (n : Nat) : Files.NoGrowth (Futex.WaiterChoice.read xs n) := by
    unfold Futex.WaiterChoice.read
    exact chooseFrom xs n _ _ _ _ _
  have kernelWake : Files.NoGrowth Futex.KernelWakeChoice.read := by
    unfold Futex.KernelWakeChoice.read
    repeat' no_grow
  have wake (key : FutexKey) (count : Nat) (bits : BitVec 32) : Files.NoGrowth (Futex.wake key count bits) := by
    unfold Futex.wake
    repeat' first | with_reducible exact choose _ _ | no_grow
  unfold Futex.wakeAt
  repeat' first
    | with_reducible exact kernelWake
    | with_reducible apply wake
    | (unfold_priv LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking; repeat' no_grow)
    | no_grow

private theorem wake {k sp} (waits : GateWaits k) (addr : BitVec 64) :
    Own sp (StoreEdits k) (Futex.wakeAt addr) :=
  .of_noGrowth ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitMemory
    ProvableZdr.Gate.Proof.Procs.MemoryFrame.wakeAt) waits addr) (wakeQuiet addr)

private theorem read32 {k sp} (atBase : SelectedSpace k sp) (addr : BitVec 64) :
    Own sp (StoreEdits k) (readUser32 addr) := by
  unfold readUser32; exact Own.bind (readBytes atBase addr 4) (fun _ => Own.ret _)

private theorem read64 {k sp} (atBase : SelectedSpace k sp) (addr : BitVec 64) :
    Own sp (StoreEdits k) (readUser64 addr) := by
  unfold readUser64; exact Own.bind (readBytes atBase addr 8) (fun _ => Own.ret _)

private theorem death {k sp} (atBase : SelectedSpace k sp) (waits : GateWaits k)
    (caller addr pi pending) :
    Own sp (StoreEdits k) ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath) caller addr pi pending) := by
  unfold_priv LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath
  repeat' first
    | with_reducible apply wake waits | with_reducible apply read32 atBase
    | with_reducible apply scalar atBase | own_packet

private theorem robustWalk {k sp} (atBase : SelectedSpace k sp) (waits : GateWaits k)
    (caller head offset pending fuel tagged) :
    Own sp (StoreEdits k) ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk)
      caller head offset pending fuel tagged) := by
  induction fuel generalizing tagged with
  | zero =>
    unfold_priv LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk
    exact Own.ret _
  | succ n ih =>
    unfold_priv LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk
    repeat' first
      | with_reducible apply ih | with_reducible apply death atBase waits
      | with_reducible apply read64 atBase | own_packet

/-- Every memory access made by robust-list cleanup or the clear-child-TID store
reports growth in the selected task's space. -/
theorem cleanup {k sp} (atBase : SelectedSpace k sp) (waits : GateWaits k) (tid task shared) :
    Own sp (StoreEdits k) (Exit.cleanup tid task shared) := by
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible apply robustWalk atBase waits | with_reducible apply death atBase waits
    | with_reducible apply wake waits | with_reducible apply read64 atBase
    | with_reducible apply scalar atBase | own_packet

/-- The startup TID store in the first queued cleanup stage uses the same space. -/
theorem startupStore {k sp} (atBase : SelectedSpace k sp) (addr value) :
    Own sp (StoreEdits k) (writeUser32 addr value) := scalar atBase addr value

end ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGrowth

import ProvableZdr.Gate.Proof.Files.CopyPacket
import ProvableZdr.Gate.Proof.Files.VsockReceive
import ProvableZdr.Gate.LinuxLemmas.UserMemory
import ProvableZdr.Gate.LinuxLemmas.Futex

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- A successful futex lookup can privately copy the file page, leaving the
filesystem, socket table and bounds on referenced file IDs intact. -/
theorem futex_lookup_frame {k next : KernelData} {task addr privateKey key}
    (found : Futex.lookup? k task addr privateKey = some (key,next)) : CopyFrame k next := by
  unfold Futex.lookup? at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at found
  obtain ⟨_,_,h⟩ := found
  cases privateKey with
  | true => cases h; exact .refl _
  | false =>
    simp only [Bool.false_eq_true,ite_false,Option.bind_eq_some_iff] at h
    obtain ⟨sp,_,mapping,_,_,_,_,_,h⟩ := h
    cases kind : mapping.kind <;> simp only [kind,Option.bind_eq_some_iff,Option.some.injEq] at h
    all_goals first
      | contradiction
      | (obtain ⟨_,_,eq⟩ := h; cases eq; exact .refl _)
      | skip
    split at h
    · split at h
      · rw [Option.bind_eq_some_iff] at h
        obtain ⟨u,copy,eq⟩ := h
        cases eq
        simpa [copy] using cow_page k task.space (addr.toNat / BackingStore.pageSize)
      · cases h; exact .refl _
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨_,_,eq⟩ := h; cases eq; exact .refl _

private theorem choose {α} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : CopyAction yes) (right : CopyAction no) : CopyAction (if c then yes else no) := by
  split <;> assumption

local macro "exit_mem_step" : tactic => `(tactic|
  first
  | dsimp only
  | exact CopyAction.getState
  | exact CopyAction.task
  | exact CopyAction.space
  | exact CopyAction.answer
  | apply CopyAction.access
  | apply CopyAction.succeeds
  | apply CopyAction.ret
  | apply CopyAction.stop
  | apply choose
  | refine CopyAction.seq ?_ (fun _ => ?_)
  | split)

private theorem bytes_frame (addr count) : CopyAction (readUserBytes addr count) := by
  unfold readUserBytes
  repeat' exit_mem_step

private theorem scalar_read32 (address) : CopyAction (readUser32 address) := by
  unfold readUser32
  exact CopyAction.seq (bytes_frame _ _) (fun _ => CopyAction.ret _)

private theorem scalar_read64 (address) : CopyAction (readUser64 address) := by
  unfold readUser64
  exact CopyAction.seq (bytes_frame _ _) (fun _ => CopyAction.ret _)

private theorem failed_store (addr n) : CopyAction (failStore addr n) := by
  rintro ctx next value ⟨⟩
  exact failed_store_frame ctx.kernel addr.toNat n

private theorem save {base u : KernelData} (frame : CopyFrame base u) : CopyFrom base (Syscalls.setKernel u) := by
  rintro _ _ _ _ ⟨⟩
  exact frame

theorem write_user32_frame (address value) : CopyAction (writeUser32 address value) := by
  intro ctx last val ran
  suffices act : CopyFrom ctx.kernel (writeUser32 address value) from act (.refl _) ran
  unfold writeUser32; unfold_writeUserScalar
  with_reducible refine CopyFrom.seq (CopyFrom.of_action (CopyAction.access .write address.toNat 4)) (fun _ => ?_)
  with_reducible apply CopyFrom.getContext
  intro mid prior
  dsimp only
  split
  · rename_i u copied
    split at copied <;> try contradiction
    repeat' first
      | with_reducible apply save (prior.trans (copy_frame (by assumption)))
      | with_reducible apply CopyFrom.of_action (failed_store address 4)
      | with_reducible apply CopyFrom.of_action (CopyAction.succeeds _)
      | with_reducible apply CopyFrom.of_action (CopyAction.ret _)
      | with_reducible apply CopyFrom.branch
      | with_reducible refine CopyFrom.seq ?_ (fun _ => ?_)
      | split
  · exact CopyFrom.seq (CopyFrom.of_action (failed_store address 4)) (fun _ => CopyFrom.of_action (CopyAction.ret _))

local macro "futexWakeWaiter" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))
local macro "futexCheck" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))

/-- The waiters a wake selects are read from the answers only (`LinuxLemmas.Futex`, lean-x86). -/
private theorem choice_frame (eligible n) : CopyAction (Futex.WaiterChoice.read eligible n) := by
  intro ctx next value ran
  rw [LinuxLemmas.Futex.waiterChoice_kernel ran]
  exact .refl _

private theorem kernel_wake_frame : CopyAction Futex.KernelWakeChoice.read := by
  intro ctx next value ran
  rw [LinuxLemmas.Futex.kernelWakeChoice_kernel ran]
  exact .refl _

private theorem wake_tasks_frame (ids : List Tid) :
    CopyAction (modifyKernel fun k => ids.foldl futexWakeWaiter k) := by
  rintro ctx next value ⟨⟩
  apply List.foldlRecOn (motive := CopyFrame ctx.kernel) _ _ (.refl _)
  intro u prev id _
  exact prev.trans (CopyFrame.modifyTask u id _)

private theorem wake_frame (key n bits) : CopyAction (Futex.wake key n bits) := by
  unfold Futex.wake
  repeat' first | with_reducible exact choice_frame _ _ | apply wake_tasks_frame | exit_mem_step

private theorem check_frame (sp a) : CopyAction (futexCheck sp a) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))))
  repeat' exit_mem_step

theorem futex_wake_at_frame (addr) : CopyAction (Futex.wakeAt addr) := by
  intro ctx last val ran
  suffices act : CopyFrom ctx.kernel (Futex.wakeAt addr) from act (.refl _) ran
  unfold Futex.wakeAt
  with_reducible refine CopyFrom.seq (CopyFrom.of_action kernel_wake_frame) (fun _ => ?_)
  split <;> try with_reducible apply CopyFrom.of_action (CopyAction.ret _)
  with_reducible apply CopyFrom.getContext
  intro mid prior
  repeat' first
    | with_reducible apply save (prior.trans (futex_lookup_frame (by assumption)))
    | with_reducible apply CopyFrom.of_action (check_frame _ _)
    | with_reducible apply CopyFrom.of_action (wake_frame _ _ _)
    | with_reducible apply CopyFrom.of_action CopyAction.task
    | with_reducible apply CopyFrom.of_action (CopyAction.ret _)
    | with_reducible apply CopyFrom.of_action (CopyAction.stop _)
    | with_reducible apply CopyFrom.branch
    | with_reducible refine CopyFrom.seq ?_ (fun _ => ?_)
    | dsimp only
    | split

local syntax "exitPrivate%" ident : term
local macro_rules
  | `(exitPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit (`LinuxUser.Syscalls.Exit ++ n.getId)))

set_option maxHeartbeats 2000000 in
private theorem handle_death_frame (caller addr pi pending) :
    CopyAction ((exitPrivate% handleDeath) caller addr pi pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.handleDeath))))
  repeat' first | with_reducible apply scalar_read32 | with_reducible apply write_user32_frame | with_reducible apply futex_wake_at_frame | with_reducible exit_mem_step

private theorem walk_frame (caller head offset pending fuel word) :
    CopyAction ((exitPrivate% walk) caller head offset pending fuel word) := by
  induction fuel generalizing word with
  | zero => exact CopyAction.ret _
  | succ n ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    repeat' first | with_reducible apply ih | with_reducible apply scalar_read64 | with_reducible apply handle_death_frame | with_reducible exit_mem_step

set_option maxHeartbeats 2000000 in
/-- File-backed futex COW, interrupted robust-list walks, and the
clear-child-TID store keep the filesystem, sockets and file-ID bound at exit and exec. -/
theorem exit_cleanup_frame (tid task shared) :
    CopyAction (Exit.cleanup tid task shared) := by
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible apply walk_frame
    | with_reducible apply handle_death_frame
    | with_reducible apply futex_wake_at_frame
    | with_reducible apply scalar_read64
    | with_reducible apply write_user32_frame
    | with_reducible exit_mem_step

theorem CopyAction.protocols {α} {act : SysM α} (frame : CopyAction act) : PreservesProtocols act := by
  intro ctx value next old ran id sock got
  exact old id sock (by simpa only [KernelData.socket?,(frame ran).sockets] using got)

theorem write_user32_protocols (address value) : PreservesProtocols (writeUser32 address value) :=
  CopyAction.protocols (write_user32_frame address value)

theorem exit_cleanup_protocols (tid task shared) : PreservesProtocols (Exit.cleanup tid task shared) :=
  CopyAction.protocols (exit_cleanup_frame tid task shared)

end ProvableZdr.Gate.Proof.Files

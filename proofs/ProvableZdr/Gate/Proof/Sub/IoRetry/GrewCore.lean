import ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
import ProvableZdr.Gate.Proof.Machine.PrefixDecisions
import ProvableZdr.Gate.Proof.Machine.PrefixResume
import ProvableZdr.Gate.Proof.Machine.ChildResume

/-! # Retried transfers: stack growth names the caller's own space

This module does not import `Machine.Extra`, so the history step (`InvariantExtra.stop_step`) can
use it; `Sub/IoRetry/Grew.lean` re-exports it under the same names.

`RetryGrowthOwn`: a `.grewStack` error of one attempt of the resume of a task blocked on a pipe or
VSOCK transfer names that task's own address space. The only throw of `.grewStack` is the stack
check of a user copy, which takes the current task at that moment; the retry body runs with the
resumed task current (or with no task current, after a fatal `SIGPIPE`), and that task keeps its
space (`GrewWalk.OwnState`). The bookkeeping after the body and the driver sweep never grow. -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

namespace GrewWalk

/-! ## Release after the body -/

/-- The checked release list fails only with a `.gap` (`LinuxLemmas.Close.releaseOpenFilesChecked`),
never with a growth, and keeps a kernel with only VSOCK sockets. -/
private theorem releaseList {sp : AddressSpaceId} {k : KernelData} (r : OnlyVsockSockets k)
    (files : List OpenFileId) :
    Own sp OnlyVsockSockets (setKernelAndEmit (k.releaseOpenFilesChecked files)) := by
  cases done_ : k.releaseOpenFilesChecked files with
  | error err =>
    have gap : ∃ reason, err = .gap reason := by
      unfold KernelData.releaseOpenFilesChecked at done_
      split at done_
      · cases done_
      · cases done_; exact ⟨_, rfl⟩
    obtain ⟨reason, rfl⟩ := gap
    unfold setKernelAndEmit
    constructor
    · rintro _ _ _ _ ⟨⟩
    · rintro _ _ _ _ _ _ h; cases h
  | ok pair =>
    obtain ⟨v, es⟩ := pair
    obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok done_
    have held : OnlyVsockSockets v := KernelData.releaseFold_rec OnlyVsockSockets r
      (fun g fd u h _ e => by
        subst e
        exact (Files.release_file_survivors g fd).protocols h) fold
    refine Own.of_noGrowth ?_ (by rintro _ _ _ _ _ ⟨⟩)
    rintro _ _ _ _ ⟨⟩; exact held

private theorem recordTask {sp : AddressSpaceId} (f : Task → Task) :
    Own sp OnlyVsockSockets (modifyCurrentTask f) :=
  Own.changeTask f (fun held _ => held)

private theorem vsockCurrent {k : KernelData} (held : OnlyVsockSockets k) (sel : Option Tid) :
    OnlyVsockSockets {k with current := sel} := held

/-- The release after the body (lean-x86): the checked releases of the wait's
descriptions, folded from the current kernel, then installed by `setReleased`. A successful fold
keeps only VSOCK sockets, and `setReleased` never asks for growth. -/
private theorem releasedOwn {sp : AddressSpaceId} {k released : KernelData} {files : List OpenFileId}
    (fold : files.foldlM (fun (current : KernelData) file => current.releaseOpenFileChecked file) k =
      .ok released)
    (r : OnlyVsockSockets k) : Own sp OnlyVsockSockets (setReleased released) := by
  have done_ : k.releaseOpenFilesChecked files =
      .ok (released, KernelData.releaseOutputs k released) := by
    unfold KernelData.releaseOpenFilesChecked
    rw [fold]
    try rfl
  obtain ⟨fold', -⟩ := KernelData.releaseOpenFilesChecked_ok done_
  have held : OnlyVsockSockets released := KernelData.releaseFold_rec OnlyVsockSockets r
    (fun g fd u h _ e => by
      subst e
      exact (Files.release_file_survivors g fd).protocols h) fold'
  refine Own.of_noGrowth ?_ ?_
  · intro c last v _ ran
    rw [setReleased_run] at ran
    cases ran
    exact held
  · intro c i a n rem fail
    rw [setReleased_run] at fail
    cases fail

/-- The interrupt check (lean-x86): `readIfNext .interrupt` peeks and reads at most one
answer, so it never asks for growth. -/
private theorem answeredInterrupt_own {sp : AddressSpaceId} (opt : Option (SysM Outcome)) :
    Own sp (fun _ => True) ((do
      let some body := opt | return none
      if !(← readIfNext .interrupt) then return none
      return some body) : SysM (Option (SysM Outcome))) := by
  have peek : Own sp (fun _ => True) (readIfNext .interrupt) := by
    unfold readIfNext peekAnswer?
    repeat' first
      | (with_reducible apply Own.ignoredResult; exact Own.answer)
      | with_reducible apply Own.answer
      | own_packet
  cases opt with
  | none => exact Own.ret _
  | some b =>
    try dsimp only
    exact Own.bind peek (fun _ => Own.branch _ _ _ (Own.ret _) (Own.ret _))

/-- The driver sweep after a completed call never asks for stack growth. -/
private theorem sweep (sp space : AddressSpaceId) : Own sp (fun _ => True) (Driver.releaseUnheld space) := by
  have read : Own sp (fun _ => True) LinuxUser.Kvm.ApicSlotDeletion.read := by
    unfold LinuxUser.Kvm.ApicSlotDeletion.read
    repeat' own_packet
  unfold Driver.releaseUnheld LinuxUser.Kvm.releaseUnheld
  repeat' first
    | with_reducible apply read
    | (apply Own.put; trivial)
    | own_buffer

/-! ## The resume step -/

/-- The body runs with the resumed task selected at its saved entry. -/
theorem start {k : KernelData} {tid : Tid} {task : Task} (entry : SyscallEntry)
    (found : k.task? tid = some task) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k) :
    OwnState task.space (Resume.started k tid task entry) := by
  let selected : KernelData := {k with current := some tid}
  have own : OwnState task.space selected := by
    refine ⟨?_, ⟨ready.root, ready.init, ready.actions⟩, sockets⟩
    intro t row
    change k.task? tid = some t at row
    cases Option.some.inj (found.symm.trans row)
    rfl
  exact own.setTask (i := tid) found _

/-- Every body a transfer wait can choose keeps `OwnState` of the caller's space. -/
theorem chosen {tid : Tid} {task : Task} {e : SyscallEntry} {w : Wait} {op : SysM Outcome}
    (transfer : TransferWait w) (pick : Resume.ChosenBody tid task e w op) :
    Own task.space (OwnState task.space) op := by
  rcases transfer with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases pick <;> rename_i eq <;> cases eq <;>
    first
      | apply OwnState.pipeResumeRead | apply OwnState.pipeInterruptRead
      | apply OwnState.pipeResumeWrite | apply OwnState.pipeInterruptWrite
      | apply OwnState.socketResumeTransfer

set_option hygiene false in
local macro "finish_retry" : tactic => `(tactic|
  (apply Own.grew (sp := task.space) (S := OnlyVsockSockets) (c := mid) _ post.sockets tail
   cases out <;> dsimp only
   all_goals repeat' first
     | with_reducible apply recordTask
     | with_reducible apply Own.task
     | (with_reducible apply releaseList; apply vsockCurrent; assumption)
     | (refine releasedOwn (by assumption) ?_; first | assumption | (apply vsockCurrent; assumption))
     | (with_reducible apply Own.inspect; intro current held)
     | own_packet))

set_option hygiene false in
local macro "retry_body" : tactic => `(tactic|
  (obtain ⟨_, tail⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
     ProvableZdr.Gate.Proof.PrefixResume.run_else_err) (by nofun) tail
   rcases KWalk.run_bind_error tail with fail | ⟨_, begin_, set_, tail⟩
   · cases fail
   have init : begin_.kernel = Resume.started ctx.kernel tid task entry := by cases set_; rfl
   have initial := init ▸ before
   rcases KWalk.run_bind_error tail with fail | ⟨out, mid, body, tail⟩
   · exact (chosen transfer picked).grew initial fail
   have post := (chosen transfer picked).ok initial body
   -- lean-x86: no message-batch continuation (`Socket.Msghdr.afterResume` is gone).
   finish_retry))

set_option maxHeartbeats 1600000 in
/-- The unwrapped resume step: a `.grewStack` error names the resumed task's space. -/
theorem step_grew {ctx : Context} {tid : Tid} {task entry wait sid a n rem}
    (ready : Files.DeliveryReady ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (found : ctx.kernel.task? tid = some task) (phase : task.phase = .blocked entry wait)
    (transfer : TransferWait wait)
    (failed : (resumeStep tid).run ctx = .error (.input (.grewStack sid a n rem))) :
    sid = task.space.val := by
  unfold resumeStep at failed
  simp only [StateT.run_bind, StateT.run_get, pure_bind, found, phase] at failed
  obtain ⟨_, tail⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
    ProvableZdr.Gate.Proof.PrefixResume.run_else_err) (by nofun) failed
  have before := start entry found ready sockets
  obtain ⟨_, kinds⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
    ProvableZdr.Gate.Proof.Resume.operationsReady) before.ready tid task entry transfer.gate
  rcases kinds with ⟨op, which, _, _⟩ | ⟨op, which, _, _⟩
  · rw [which] at tail; dsimp only at tail
    have picked := Resume.ChosenBody.signal which
    retry_body
  · rw [which] at tail; dsimp only at tail
    rcases KWalk.run_bind_error tail with failed | ⟨opt, mid, ans, tail⟩
    · exact (answeredInterrupt_own (sp := task.space) _).grew trivial failed
    have hit := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
      ProvableZdr.Gate.Proof.PrefixResume.answeredInterrupt_ok) ans
    cases opt with
    | none =>
      dsimp only at tail
      have picked := Resume.ChosenBody.retry which
      retry_body
    | some body =>
      dsimp only at tail
      have picked := Resume.ChosenBody.interrupt (hit body rfl)
      retry_body

private theorem get_error {α : Type} {f : Context → SysM α} {c : Context} {err : Stop}
    (ran : (get >>= f).run c = .error err) : (f c).run c = .error err := ran

end GrewWalk

open GrewWalk in
/-- One attempt of a transfer retry grows only the caller's own stack. -/
theorem retryGrowthOwn : RetryGrowthOwn := by
  intro tid c task entry wait sid a n rem found phase transfer ready sockets ran
  unfold withDriverReleaseOnCompletion at ran
  have body := get_error ran
  rw [found] at body
  dsimp only at body
  rcases KWalk.run_bind_error body with raw | ⟨_, mid, _, tail⟩
  · exact step_grew ready sockets found phase transfer raw
  have fin := get_error tail
  split at fin
  · rcases KWalk.run_bind_error fin with swept | ⟨_, _, _, bad⟩
    · exact (sweep task.space task.space).grew trivial swept
    · cases bad
  · cases fin

end ProvableZdr.Gate.Proof.Sub.IoRetry

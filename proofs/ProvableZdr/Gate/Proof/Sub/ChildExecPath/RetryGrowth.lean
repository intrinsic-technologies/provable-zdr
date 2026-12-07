import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentResume

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRetry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

/-- Driver and socket restrictions suffice to account for the release after
a successful retry body. Release either succeeds or reports a non-growth error. -/
private abbrev Resources (k : KernelData) := VM.NoKvm k ∧ OnlyVsockSockets k

/-- The checked release list fails only with a `.gap` (`LinuxLemmas.Close.releaseOpenFilesChecked`),
never with a growth, and keeps the driver and socket restrictions. -/
private theorem releaseList {k : KernelData} (r : Resources k) (files : List OpenFileId) :
    ParentAction Resources (setKernelAndEmit (k.releaseOpenFilesChecked files)) := by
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
    obtain ⟨v,es⟩ := pair
    obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok done_
    have held : Resources v := KernelData.releaseFold_rec Resources r
      (fun g fd u h _ e => by
        subst e
        have kept := release_file_pure g fd h.1 h.2
        exact ⟨kept.free, kept.sockets⟩) fold
    refine ParentAction.of_noGrowth ?_ (by rintro _ _ _ _ _ ⟨⟩)
    rintro _ _ _ _ ⟨⟩; exact held

private theorem recordTask (f : Task → Task) : ParentAction Resources (modifyCurrentTask f) :=
  ParentAction.changeTask f (fun held _ => ⟨⟨held.1.files,held.1.vms⟩,held.2⟩)

private theorem resourcesCurrent {k : KernelData} (held : Resources k) (sel : Option Tid) :
    Resources {k with current := sel} := ⟨⟨held.1.files,held.1.vms⟩,held.2⟩

/-- The release after the body (lean-x86): the checked releases of the wait's
descriptions, folded from the current kernel, then installed by `setReleased`. A successful fold
keeps the driver and socket restrictions, and `setReleased` never asks for growth. -/
private theorem releasedParent {k released : KernelData} {files : List OpenFileId}
    (fold : files.foldlM (fun (current : KernelData) file => current.releaseOpenFileChecked file) k =
      .ok released)
    (r : Resources k) : ParentAction Resources (setReleased released) := by
  have done_ : k.releaseOpenFilesChecked files =
      .ok (released, KernelData.releaseOutputs k released) := by
    unfold KernelData.releaseOpenFilesChecked
    rw [fold]
    try rfl
  obtain ⟨fold', -⟩ := KernelData.releaseOpenFilesChecked_ok done_
  have held : Resources released := KernelData.releaseFold_rec Resources r
    (fun g fd u h _ e => by
      subst e
      have kept := release_file_pure g fd h.1 h.2
      exact ⟨kept.free, kept.sockets⟩) fold'
  refine ParentAction.of_noGrowth ?_ ?_
  · intro c last v _ ran
    rw [setReleased_run] at ran
    cases ran
    exact held
  · intro c i a n rem fail
    rw [setReleased_run] at fail
    cases fail

private theorem ignored {S : KernelData → Prop} {α : Type} {op : SysM α} (h : ParentAction S op) :
    ParentAction S (discard op) :=
  ParentAction.bind h (fun _ => ParentAction.ret PUnit.unit)

/-- The interrupt check (lean-x86): `readIfNext .interrupt` peeks and reads at most one
answer, so it never asks for growth. -/
private theorem answeredInterrupt_parent (opt : Option (SysM Outcome)) :
    ParentAction (fun _ => True) ((do
      let some body := opt | return none
      if !(← readIfNext .interrupt) then return none
      return some body) : SysM (Option (SysM Outcome))) := by
  have peek : ParentAction (fun _ => True) (readIfNext .interrupt) := by
    unfold readIfNext peekAnswer?
    repeat' first
      | (with_reducible apply ignored; exact ParentAction.answer)
      | with_reducible apply ParentAction.answer
      | parent_packet
  cases opt with
  | none => exact ParentAction.ret _
  | some b =>
    try dsimp only
    exact ParentAction.bind peek (fun _ => ParentAction.branch _ _ _ (ParentAction.ret _) (ParentAction.ret _))

set_option hygiene false in
local macro "finish_retry" : tactic => `(tactic|
  (apply ParentAction.grew (S := Resources) (c := mid) _ ⟨post.free,post.sockets⟩ tail
   cases out <;> dsimp only
   all_goals repeat' first
     | with_reducible apply recordTask
     | with_reducible apply ParentAction.task
     | (with_reducible apply releaseList; apply resourcesCurrent; assumption)
     | (refine releasedParent (by assumption) ?_; first | assumption | (apply resourcesCurrent; assumption))
     | (with_reducible apply ParentAction.inspect; intro current held)
     | parent_packet))

set_option hygiene false in
local macro "retry_body" : tactic => `(tactic|
  (obtain ⟨_,tail⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
     ProvableZdr.Gate.Proof.PrefixResume.run_else_err) (by nofun) tail
   rcases KWalk.run_bind_error tail with fail | ⟨_,begin_,set_,tail⟩
   · cases fail
   have init : begin_.kernel = Resume.started ctx.kernel pid1 task entry := by cases set_; rfl
   have initial := init ▸ before
   rcases KWalk.run_bind_error tail with fail | ⟨out,mid,body,tail⟩
   · exact (chosen picked).grew initial fail
   have post := (chosen picked).ok initial body
   -- lean-x86: no message-batch continuation (`Socket.Msghdr.afterResume` is gone).
   finish_retry))

set_option maxHeartbeats 1600000 in
theorem step_grew {ctx : Context} {task entry wait sp a n rem}
    (alloc : PageAlloc ctx.kernel) (ready : Files.DeliveryReady ctx.kernel) (free : VM.NoKvm ctx.kernel)
    (sockets : OnlyVsockSockets ctx.kernel) (found : ctx.kernel.task? pid1 = some task) (space : task.space = ⟨0⟩)
    (phase : task.phase = .blocked entry wait) (gate : GateWait wait)
    (chosen : ∀ {op}, Resume.ChosenBody pid1 task entry wait op → ParentAction (ParentState ctx.kernel) op)
    (failed : (resumeStep pid1).run ctx = .error (.input (.grewStack sp a n rem))) : sp = 0 := by
  unfold resumeStep at failed
  simp only [StateT.run_bind,StateT.run_get,pure_bind,found,phase] at failed
  obtain ⟨_,tail⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume ProvableZdr.Gate.Proof.PrefixResume.run_else_err)
    (by nofun) failed
  have before := start entry (.refl ctx.kernel) alloc found space ready free sockets
  obtain ⟨_,kinds⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.operationsReady)
    before.ready pid1 task entry gate
  rcases kinds with ⟨op,which,_,_⟩ | ⟨op,which,_,_⟩
  · rw [which] at tail; dsimp only at tail
    have picked := Resume.ChosenBody.signal which
    retry_body
  · rw [which] at tail; dsimp only at tail
    rcases KWalk.run_bind_error tail with failed | ⟨opt,mid,ans,tail⟩
    · exact (answeredInterrupt_parent _).grew trivial failed
    have hit := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume ProvableZdr.Gate.Proof.PrefixResume.answeredInterrupt_ok) ans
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

private theorem wrapped_grew {c : Context} {task entry wait sp a n rem}
    (alloc : PageAlloc c.kernel) (ready : Files.DeliveryReady c.kernel) (free : VM.NoKvm c.kernel)
    (sockets : OnlyVsockSockets c.kernel) (found : c.kernel.task? pid1 = some task) (space : task.space = ⟨0⟩)
    (phase : task.phase = .blocked entry wait) (gate : GateWait wait)
    (chosen : ∀ {op}, Resume.ChosenBody pid1 task entry wait op → ParentAction (ParentState c.kernel) op)
    (ran : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run c =
      .error (.input (.grewStack sp a n rem))) : sp = 0 := by
  unfold withDriverReleaseOnCompletion at ran
  have body := get_error ran
  rw [found] at body
  dsimp only at body
  rcases KWalk.run_bind_error body with raw | ⟨_,mid,success,tail⟩
  · exact step_grew alloc ready free sockets found space phase gate chosen raw
  have noKvm := (unwrapped alloc ready free sockets found space phase gate chosen success).2
  have fin := get_error tail
  split at fin
  · rcases KWalk.run_bind_error fin with sweep | ⟨_,_,_,bad⟩
    · change Kvm.releaseUnheld _ mid = _ at sweep
      rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ noKvm.allKvmReferenced] at sweep
      cases sweep
    · cases bad
  · cases fin

/-- Across a complete accepted retry of PID 1, only its own address space can
grow. The chosen wait operation executes with PID 1 as its caller. -/
theorem growing {s u : KernelState} {task entry wait answers es}
    (mi : MachineInv s) (pk : PrefixData s.external) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry wait)
    (chosen : ∀ {k op}, Resume.ChosenBody pid1 task entry wait op → ParentAction (ParentState k) op)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : ParentMemory s.external u.external := by
  obtain ⟨result,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨val,last,body,eq⟩ := Resume.run_value ran
  change ParentMemory s.external result.kernel
  rw [eq]
  let Holds (k : KernelData) := ParentMemory s.external k ∧ k.task? pid1 = some task ∧
    Files.DeliveryReady k ∧ VM.NoKvm k ∧ OnlyVsockSockets k
  have initial : Holds s.external := ⟨.refl _,found,
    Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,mi.pid1.noKvm,mi.sockets⟩
  have gate := pk.waits _ _ _ _ found phase
  have space := pk.bssValid.pid1Space _ found
  unfold Syscalls.resume at body
  apply stack_retries_with (S := Holds) (Q := fun _ k => ParentMemory s.external k) initial _ _ body
  · intro c i a n rem region held failed upper
    obtain ⟨frame,row,ready,free,vsock⟩ := held
    have alloc := mi.peerPages.2.step (frame.pages mi.peerPages.2)
    cases wrapped_grew alloc ready free vsock row space phase gate chosen failed
    refine ⟨frame.trans (.grow upper) mi.peerPages.2,?_⟩
    unfold StackGrowth.grow; split <;> exact ⟨row,⟨ready.root,ready.init,ready.actions⟩,⟨free.files,free.vms⟩,vsock⟩
  · intro c d v held raw
    obtain ⟨frame,row,ready,free,vsock⟩ := held
    have alloc := mi.peerPages.2.step (frame.pages mi.peerPages.2)
    exact frame.trans (completed alloc ready free vsock row space phase gate chosen raw) mi.peerPages.2

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRetry

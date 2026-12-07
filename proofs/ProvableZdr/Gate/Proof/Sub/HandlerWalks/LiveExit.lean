import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveWalk
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscExec

/-! # Exit and exec keep `PipeFrame`; `execve` and `exit_group`

A departed task's release keeps the frame (`pf_releaseDeparted`, through the main proof's release fold:
each step releases a description, gives a socket write space, or drops tables). Every exit or exec
edit of `ExitP` (the copy of `Quiet.ExitEffects` whose image install keeps the pipes) keeps it
(`pf_of_edit`), so the exit stages, a group exit and the exec completion do. `execve` is then the
walk of `MiscExec`. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

theorem pf_releaseDeparted {k u : KernelData} {t es} (ran : k.releaseDepartedE [t] = .ok (u, es)) :
    PipeFrame k u := by
  apply KernelFrame.release_fold (A := PipeFrame k) (old := PipeFrame.refl k) (ran := ran)
  constructor
  · intro v h id f
    exact h.trans PipeFrame.same
  · rintro v h time last (rfl | rfl)
    · exact h.trans PipeFrame.same
    · exact h.trans PipeFrame.same
  · rintro v fd h ⟨last, events⟩ result
    exact h.trans (PipeFrame.releaseOpenFileChecked result)
  · rintro v fd h ⟨last, events⟩ result
    exact h.trans (PipeFrame.releaseOpenFile result)
  · intro v h task sp ft fs _ _ _
    exact h.trans PipeFrame.same

/-- Every exit or exec edit keeps the frame. -/
theorem pf_of_edit {k u : KernelData} (e : ExitEffects.Edit k u) : PipeFrame k u := by
  induction e with
  | tables eq =>
    simp only [ExitNotify.resources, Prod.mk.injEq] at eq
    obtain ⟨_, _, _, _, pipes, opened, _⟩ := eq
    exact PipeFrame.same pipes (by rw [opened])
  | stores h => exact PipeFrame.of_stores h
  | release ran => exact pf_releaseDeparted ran
  | install _ _ _ _ _ _ _ _ _ opened _ pipes => exact PipeFrame.same pipes (by rw [opened])
  | trans _ _ a b => exact a.trans b

theorem from_pfEdit {k : KernelData} {α : Type} {op : SysM α}
    (h : ∀ base, ExitEffects.Keeps base op) : From PipeFrame k op := by
  intro ctx last v prior ran
  exact prior.trans (pf_of_edit (h ctx.kernel (ctx := ctx) (.tables rfl) ran))

theorem act_pfEdit {α : Type} {op : SysM α} (h : ∀ base, ExitEffects.Keeps base op) :
    Walk.Act PipeFrame op :=
  fun ran => pf_of_edit (h _ (.tables rfl) ran)

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_pfEdit (fun b => ExitEffects.stages b _ _ _)
    | with_reducible exact from_pfEdit (fun b => ExitEffects.execComplete b _)
    | with_reducible exact from_pfEdit (fun b => ExitEffects.advance b _ _)
    | with_reducible exact from_pfEdit (fun b => ExitEffects.fatal b _ _)
    | with_reducible exact from_pfEdit (fun b => ExitEffects.group b _))

/-! ## The other threads' exit start, and the pending exec -/

theorem PipeFrame.foldPending {α : Type} (f : KernelData → α → KernelData)
    (hf : ∀ k a, ExitNotify.resources (f k a) = ExitNotify.resources k) (l : List α) (k : KernelData)
    (tid : Tid) (work : PendingExec) :
    PipeFrame k (let k' := l.foldl f k; { k' with pendingExecs := k'.pendingExecs.insert tid work }) := by
  have same := resources_foldl f hf l k
  simp only [ExitNotify.resources, Prod.mk.injEq] at same
  exact PipeFrame.same same.2.2.2.2.1 (by rw [same.2.2.2.2.2.1])

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| first
    | ((with_reducible show PipeFrame _ _);
        exact PipeFrame.foldPending _ (fun _ x => by rcases x with ⟨_, _⟩; exact ExitEffects.beginThread _ _ _ _ _) _ _ _ _))

/-! ## `execve` -/

set_option maxHeartbeats 4000000 in
theorem pf_runPeerSchedule c p :
    Walk.Act PipeFrame ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.runPeerSchedule) c p) :=
  Walk.Act.of_from fun _ => by repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pf_runPeerSchedule _ _))

set_option maxHeartbeats 8000000 in
theorem pf_execve a : Walk.Act PipeFrame (Execve.execute a) :=
  Walk.Act.of_from fun _ => by unfold Execve.execute; repeat' jwalk

/-! ## `exit_group` -/

theorem pf_exitGroup (a : BitVec 32) : Walk.Act PipeFrame (ExitGroup.execute a) :=
  act_pfEdit fun b => ExitEffects.group b a

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live

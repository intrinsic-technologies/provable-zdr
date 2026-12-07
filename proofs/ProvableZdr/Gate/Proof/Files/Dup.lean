import ProvableZdr.Gate.Proof.Files.CloseHistory

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

namespace Dup
/-- At most one descriptor is installed. After the update the handler may run a
checked open-file release. -/
def Placement (k u : KernelData) : Prop := u = k ∨ ∃ table fd entry,
  let installed := k.modifyFileTable table (·.insert fd entry)
  u = installed ∨ ∃ old es, installed.releaseOpenFileCheckedE old = .ok (u,es)

private theorem installed {k caller tab old replaced fd flag u es}
    (ran : @DescriptorReplacement.installE k caller tab old replaced fd flag = .ok (u,es)) :
    Placement k u := by
  refine .inr ⟨caller.fileTable,fd,⟨old.entry.openFileId,flag⟩,?_⟩
  cases replaced with
  | none => cases ran; exact .inl rfl
  | some desc => exact .inr ⟨desc.entry.openFileId,es,ran⟩

private theorem placed {k caller table limit shared old existing fd flag choice res es}
    (ran : @DescriptorReplacement.effectE k caller table limit shared old existing fd flag choice = .ok (res,es)) :
    Placement k res.kernel := by
  cases choice <;> simp only [DescriptorReplacement.effectE,bind,Except.bind] at ran
  all_goals first | (cases ran; exact .inl rfl) | skip
  all_goals
    cases stage : DescriptorReplacement.installE k caller old existing fd flag with
    | error err => rw [stage] at ran; contradiction
    | ok pair =>
      obtain ⟨u,ev⟩ := pair
      rw [stage] at ran; cases ran
      exact installed stage

private def Inspect {α : Type} (act : SysM α) := ∀ {ctx next val},
  act.run ctx = .ok (val,next) → next.kernel = ctx.kernel

private theorem ret {α} (v : α) : Inspect (pure v) := by rintro _ _ _ ⟨⟩; rfl
private theorem stop {α} (err : Stop) : Inspect (throw err : SysM α) := by rintro _ _ _ ⟨⟩
private theorem getState : Inspect (get : SysM Context) := by rintro _ _ _ ⟨⟩; rfl
private theorem answer : Inspect readAnswer := by
  rintro ⟨k,answers,events,f,cpu⟩ next v ok
  cases answers <;> cases ok; rfl
private theorem bindRead {α β} {m : SysM α} {f : α → SysM β} (old : Inspect m)
    (next : ∀ a, Inspect (f a)) : Inspect (m >>= f) := by
  intro _ _ _ ran
  obtain ⟨a,ctx,read,rest⟩ := sysm_bind_ok ran
  exact (next a rest).trans (old read)

local macro "read_checks" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState | with_reducible exact answer
  | with_reducible apply ret | with_reducible apply stop
  | with_reducible refine bindRead ?_ (fun _ => ?_) | split)

private theorem readsTable : Inspect getFileTable := by unfold getFileTable; repeat' read_checks
private theorem readsCurrent : Inspect getCurrent := by unfold getCurrent; repeat' read_checks
private theorem readsTask : Inspect getCurrentTask := by unfold getCurrentTask; repeat' read_checks
private theorem lookup (k table number) : Inspect (descriptorContext? k table number) := by
  unfold descriptorContext?; repeat' read_checks
private theorem readsLimit (r) : Inspect (resourceLimit r) := by
  unfold resourceLimit getProcess Recorded.require liftRequire
  repeat' read_checks
private theorem readsChoice (tab cap fd share) : Inspect (DescriptorReplacement.Choice.read tab cap fd share) := by
  unfold DescriptorReplacement.Choice.read
  repeat' read_checks

private def Places (origin : KernelData) {α : Type} (act : SysM α) := ∀ {ctx next val},
  ctx.kernel = origin → act.run ctx = .ok (val,next) → Placement origin next.kernel

private theorem before {k α β} {m : SysM α} {f : α → SysM β} (old : Inspect m)
    (next : ∀ a, Places k (f a)) : Places k (m >>= f) := by
  intro ctx last v initial ran
  obtain ⟨a,mid,read,rest⟩ := sysm_bind_ok ran
  exact next a ((old read).trans initial) rest

private theorem beginRead {k α} {f : Context → SysM α}
    (next : ∀ ctx, ctx.kernel = k → Places k (f ctx)) : Places k (get >>= f) :=
  fun {ctx _ _} eq ran => next ctx eq eq (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using ran)

private theorem quiet {α k} {act : SysM α} (reads : Inspect act) : Places k act :=
  fun eq ran => .inl ((reads ran).trans eq)

private theorem abort {α β k} (err : Stop) (next : α → SysM β) : Places k ((throw err : SysM α) >>= next) := by
  rintro _ _ _ _ ⟨⟩

private theorem effect {k caller table lim shared old existing fd flag choice}
    : Places k (do
      let (r, events) ← liftM (@DescriptorReplacement.effectE k caller table lim shared old existing fd flag choice)
      modify fun ctx => {ctx with events := ctx.events ++ events}
      applyEffect r) := by
  intro ctx last v eq ran
  cases h : @DescriptorReplacement.effectE k caller table lim shared old existing fd flag choice with
  | error err => rw [h] at ran; contradiction
  | ok pair =>
    obtain ⟨r,es⟩ := pair
    rw [h] at ran
    cases ran
    exact placed h

local macro "packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply quiet (ret _) | with_reducible apply quiet (stop _)
  | with_reducible refine before readsTable (fun _ => ?_)
  | with_reducible refine before readsTask (fun _ => ?_)
  | with_reducible refine before readsCurrent (fun _ => ?_)
  | with_reducible refine before (readsLimit _) (fun _ => ?_)
  | with_reducible refine before (lookup ..) (fun _ => ?_)
  | with_reducible refine before (readsChoice ..) (fun _ => ?_)
  | with_reducible apply effect | with_reducible apply abort | split)

private theorem replacement {k} (old new : Nat) (flag) : Places k (DescriptorReplacement.execute old new flag) := by
  rw [DescriptorReplacement.execute_eq]
  unfold DescriptorReplacement.executeE
  apply beginRead
  rintro ctx rfl
  repeat' packet

theorem body {ctx next : Context} {v} (args : Dup2.Arguments)
    (ran : (Dup2.execute args).run ctx = .ok (v,next)) : Placement ctx.kernel next.kernel := by
  suffices keeps : Places ctx.kernel (Dup2.execute args) from keeps rfl ran
  unfold Dup2.execute
  split
  · apply beginRead
    rintro initial eq
    repeat' packet
  · exact replacement args.oldDescriptor.toNat args.newDescriptor.toNat false

end Dup
end ProvableZdr.Gate.Proof.Files

import ProvableZdr.Gate.Contracts.Boot.OpenLookup
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.MachineProcsGroupExit
import ProvableZdr.Gate.LinuxLemmas.Fvpl

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame VM

/-- Credential projection through the same signal-retarget loop used for task masks in ProcFrames. -/
theorem retarget (k : KernelData) (tid q : Tid) (task : Task) (mask : BitVec 64) :
    ((k.retargetSignals tid task mask).task? q).map Task.credentials = (k.task? q).map Task.credentials := by
  apply Procs.retarget_invariant (fun v => (v.task? q).map Task.credentials = (k.task? q).map Task.credentials)
    _ _ _ _ _ rfl
  intro v id before
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst id
    cases row : v.task? q <;> simpa only [row,Option.map_none,Option.map_some] using before
  · exact before

theorem beginThread (k : KernelData) (tid q : Tid) (task : Task) (st : ExitStatus) (entered : Bool) :
    ((Exit.beginThread k tid task st entered).task? q).map Task.credentials =
      (k.task? q).map Task.credentials := by
  unfold Exit.beginThread
  simp only [Id.run]
  split
  · rfl
  · try dsimp only
    have changed (mid : KernelData) (work : Task.ExitWork) :
        ((mid.modifyTask tid (fun t => Rseq.clear {t with phase := .exiting work, pendingSignals := []})).task? q).map
          Task.credentials = (mid.task? q).map Task.credentials := by
      rw [LinuxUserProofs.task?_modifyTask]
      split
      · subst q; cases mid.task? tid <;> rfl
      · rfl
    repeat' split
    all_goals exact (changed _ _).trans (retarget k tid q task _)

theorem groupExit (k : KernelData) (pid : ProcessId) (proc : Process) (status : ExitStatus)
    (members : List (Tid × Task)) (q : Tid) :
    ((startGroupExitMembers k pid proc status members).task? q).map Task.credentials =
      (k.task? q).map Task.credentials := by
  let requested := proc.groupExit.getD status
  have fold (xs : List (Tid × Task)) (u : KernelData) :
      (((xs.foldl (fun v (id,t) => Exit.beginThread v id t requested false) u).task? q).map Task.credentials)
        = (u.task? q).map Task.credentials := by
    induction xs generalizing u with
    | nil => rfl
    | cons x xs ih => exact (ih _).trans (beginThread u x.1 q x.2 requested false)
  exact fold members _


def Kept (k u : KernelData) : Prop :=
  (u.task? pid1).map Task.credentials = (k.task? pid1).map Task.credentials

/-- Complete task credentials at an arbitrary observed TID, including its absence. -/
def KeptAt (q : Tid) (k u : KernelData) : Prop :=
  (u.task? q).map Task.credentials = (k.task? q).map Task.credentials

theorem setAt (q : Tid) {k : KernelData} {tid : Tid} {old fresh : Task}
    (row : k.task? tid = some old) (credentials : fresh.credentials = old.credentials) :
    KeptAt q k (k.setTask tid fresh) := by
  unfold KeptAt
  rw [task?_setTask]
  split
  · rename_i eq
    subst tid
    simp [row,credentials]
  · rfl

theorem modifiedAt (q : Tid) (k : KernelData) (tid : Tid) (f : Task → Task)
    (same : ∀ t, (f t).credentials = t.credentials) : KeptAt q k (k.modifyTask tid f) := by
  unfold KeptAt
  rw [task?_modifyTask]
  split
  · cases h : k.task? tid <;> simp_all
  · rfl

theorem runAt (q : Tid) {k u} (edits : RunEdits k u) : KeptAt q k u := by
  induction edits with
  | generated frame =>
    obtain ⟨b,eq | ⟨tid,t,trap,_,row,_,eq⟩⟩ := frame.changes
    · rw [eq]; rfl
    · rw [eq]; exact setAt q row rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    exact modifiedAt q _ _ _ (fun _ => rfl)
  | growth grow =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grow
    unfold StackGrowth.grow
    split <;> exact modifiedAt q _ _ _ (fun _ => rfl)
  | syscall caller entry => exact setAt q (TaskAt.lookup caller.toTaskAt) rfl
  | groupExit => exact groupExit ..
  | trans _ _ a b => exact Eq.trans b a

theorem networkAt (q : Tid) {s u : KernelState} {id ev es} (mi : MachineInv s) (edge : Engine.step P s (.network id ev) = .next u es) :
    KeptAt q s.external u.external := by
  obtain ⟨sock,_,_,rfl,_⟩ := KernelFrame.accepted mi edge
  exact LinuxLemmas.Fvpl.networkResult_preserves (P := KeptAt q s.external) _ _ _ rfl
    (fun _ _ _ h => h)

theorem modified (k : KernelData) (tid : Tid) (f : Task → Task)
    (same : ∀ t, (f t).credentials = t.credentials) : Kept k (k.modifyTask tid f) :=
  modifiedAt pid1 k tid f same

theorem run {k u} (edits : RunEdits k u) : Kept k u :=
  runAt pid1 edits

theorem network {s u : KernelState} {id ev es} (mi : MachineInv s) (edge : Engine.step P s (.network id ev) = .next u es) :
    Kept s.external u.external :=
  networkAt pid1 mi edge

end ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials

import ProvableZdr.Gate.Contracts.Boot.OpenLookup
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.MachineProcsGroupExit
import ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
import ProvableZdr.Gate.LinuxLemmas.Fvpl


namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.Kernel
open Sub.KfFields
open Sub.KfFields.Pid1Credentials (retarget beginThread groupExit)
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame VM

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

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.Kernel

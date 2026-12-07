import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPostRun

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup X86 X86.UserProcess X86Proofs

/-- The dynamic memory premises at a load, store and CALL refer to the
operand and stack of the selected child. -/
def PostBodyReady (s : KernelState) : Prop :=
  s.RIP.toNat ∈ postPcs ∧ s.RIP ≠ 0x4046b6 ∧
  (∀ site, postBody? s.RIP.toNat = some site → site.access.valid s) ∧
  ((postCall? s.RIP).isSome = true → (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit ∧
    Accessible .Memory_Write s.external (pushAddr s) 8)

private theorem stage_of_post {s tid p ph} (old : Holds rules tid p ph s)
    (ref : KernelData.UserExecution s.external tid) (gate : childExecutable s tid ≠ some 4)
    (body : s.RIP.toNat ∈ postPcs) : ph = .setup 3 := by
  have live := resume_live ref
  have clear : ∀ pc ∈ postPcs, (∀ row ∈ armRows, row.1 ≠ pc) ∧ pc ∉ failPcs ∧
      ∀ w ∈ failWrappers, pc ∉ w.pcs := by decide +kernel
  obtain ⟨arm,fail,wrappers⟩ := clear _ body
  cases ph with
  | setup j =>
    rcases old.1.1 _ live with ⟨_,row,member,eq,_⟩ | ⟨bad,_⟩ | ⟨stage,_⟩
    · exact (arm row member eq).elim
    · cases bad
    · exact congrArg Phase.setup (Fin.ext stage)
  | reporter j =>
    rcases old.1.1.1 _ live with ⟨_,inside⟩ | ⟨w,mem,_,_,_,⟨_,inside⟩ | ⟨bad,_⟩⟩
    · exact (fail inside).elim
    · exact (wrappers w mem inside).elim
    · cases bad
  | engine => exact (gate old.2).elim
  | retired => cases old.2.symm.trans (TaskAt.lookup ref.toTaskAt)
  | engineExit | reporterExit | killed | loaderDeath => cases old.2.symm.trans live

/-- A post-dup body instruction advances the fork's actual stage-three walk.
A taken error branch enters the reporter with the same channels. -/
theorem track_post_body {h s w u es tid i} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (other : tid ≠ pid1) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (gate : childExecutable s tid ≠ some 4)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (body : PostBodyReady s) (step : Engine.step P s (.run i) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.run i,u,es⟩]) u := by
  apply track_child_run inv mi machines past old other ref step
  intro pre f tail p ph v birth before mf ran walk
  obtain rfl := stage_of_post walk.last ref gate body.1
  obtain ⟨v,ph,run,_,change,target,_⟩ := post_body_run walk.last ref user image i ready body.1
    ⟨body.2.2.1,body.2.2.2,fun eq => (body.2.1 eq).elim⟩
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (run.symm.trans step)
  exact ⟨ph,change,target⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack

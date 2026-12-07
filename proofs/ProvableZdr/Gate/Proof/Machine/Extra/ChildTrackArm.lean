import ProvableZdr.Gate.Proof.Machine.Extra.ChildArm
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackStep

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup X86 X86.UserProcess X86Proofs

/-- A run by a non-parent task leaves the child index fixed. The same
archived fork and channel witness supply the source row for the instruction. -/
theorem track_child_run {h s w u es tid i} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (other : tid ≠ pid1) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es)
    (advance : ∀ {pre f tail p ph v}, Birth pre f tid p → Invariant installed pre f.before v →
      MachineInv f.before → Engine.step P f.before f.decision = .next f.after f.events →
      Walk rules tid p f.after tail ph s → ∃ next, Changes tid ph ⟨s,.run i,u,es⟩ next ∧ Holds rules tid p next u) :
    ChildTrack rules (h ++ [⟨s,.run i,u,es⟩]) u := by
  apply track_child_event (d := .run i) inv mi machines past old other
    (TaskBound.of_domain inv.endpoint.refined.lifetime.domain tid ref.task other (TaskAt.lookup ref.toTaskAt)) _ _ step advance
  · exact fun _ _ parent => other (Option.some.inj (ref.selected.symm.trans parent.1))
  · intro c impossible
    change none = some c at impossible
    cases impossible

/-- The fork/dup instructions whose guards follow entirely from their existing
setup row and the selected task's executable view. The CALL, status branch,
flag store and syscall issue have additional source operands on the paths that use them. -/
def ordinaryArm (s : KernelState) : Prop :=
  let pc := s.RIP.toNat
  (∃ row ∈ armRows, row.1 = pc) ∧ pc ≠ 0x404444 ∧ pc ≠ 0x400190 ∧
    ∀ k : DupCall, pc ≠ k.pc.toNat ∧ (pc = k.signPc.toNat → (s.regValue .rax).msb = false)

private theorem setup_of_arm {s tid ph p} (held : Holds rules tid p ph s)
    (ref : KernelData.UserExecution s.external tid) (gate : childExecutable s tid ≠ some 4)
    (atRow : ∃ row ∈ armRows, row.1 = s.RIP.toNat) : ∃ j, ph = .setup j := by
  have saved := resume_live ref
  cases ph with
  | setup j => exact ⟨j,rfl⟩
  | reporter j =>
    obtain ⟨row,mem,pc⟩ := atRow
    have apart : ∀ r ∈ armRows, r.1 ∉ failPcs ∧ ∀ w ∈ failWrappers, r.1 ∉ w.pcs := by decide +kernel
    obtain ⟨body,wrappers⟩ := apart _ mem
    rcases held.1.1.1 _ saved with ⟨_,inside⟩ | ⟨w,member,_,_,_,⟨_,inside⟩ | ⟨bad,_⟩⟩
    · exact (body (pc ▸ inside)).elim
    · exact (wrappers _ member (pc ▸ inside)).elim
    · cases bad
  | engine => exact (gate held.2).elim
  | retired => cases held.2.symm.trans (TaskAt.lookup ref.toTaskAt)
  | engineExit | killed | loaderDeath | reporterExit => cases held.2.symm.trans saved

/-- Advance the outstanding incarnation on an ordinary instruction of the
fork/dup arm. A run does not observe a fork or collect a child, and PID 1
cannot execute the boot ingress while this child is selected. -/
theorem track_ordinary_arm {h s w u es tid i} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (other : tid ≠ pid1) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (gate : childExecutable s tid ≠ some 4)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (ordinary : ordinaryArm s) (step : Engine.step P s (.run i) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.run i,u,es⟩]) u := by
  apply track_child_run inv mi machines past old other ref step
  intro pre f tail p ph v birth before mf ran walk
  obtain ⟨j,rfl⟩ := setup_of_arm walk.last ref gate ordinary.1
  obtain ⟨v,next,ran,change,row,_⟩ := fork_dup_run walk.last ref user image i ready
    (fun ip => (ordinary.2.2.1 (congrArg BitVec.toNat ip)).elim)
    (fun ip => (ordinary.2.1 (congrArg BitVec.toNat ip)).elim)
    (fun k ip => ((ordinary.2.2.2 k).1 (congrArg BitVec.toNat ip)).elim)
    (fun k ip negative => by rw [(ordinary.2.2.2 k).2 (congrArg BitVec.toNat ip)] at negative; contradiction) ordinary.1
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  exact ⟨next,change,row⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack

import ProvableZdr.Gate.Proof.Machine.Extra.ChildRun
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExit

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The operands at this instruction belong to the child and channels of
one continuously outstanding, archived fork. -/
def RunOperandsAt (h : List Edge) (s : KernelState) (tid : Tid) : Prop :=
  ∃ pre f tail p ph, h = pre ++ f :: tail ∧ Birth pre f tid p ∧
    (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid) ∧
    Walk rules tid p f.after tail ph s ∧ PreExecRunFacts s tid p

/-- The concrete saved operands and the walk refer to the same birth and channel record. -/
def SavedAt (h : List Edge) (s : KernelState) (tid : Tid) (ph : Phase) : Prop :=
  ∃ pre f tail p, h = pre ++ f :: tail ∧ Birth pre f tid p ∧
    (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid) ∧
    Walk rules tid p f.after tail ph s ∧ SavedOperands s tid p

theorem SavedAt.record {h s tid ph} (facts : SavedAt h s tid ph) : RecordedPhase h s tid ph := by
  obtain ⟨pre,f,tail,p,cut,birth,live,walk,_⟩ := facts
  exact ⟨pre,f,tail,p,cut,birth,live,walk⟩

/-- With the physical operands at its current row, the selected child has
an accepted instruction at every one of the 185 setup and reporter PCs. -/
theorem prepared_run_saved {h s w tid i} (inv : Invariant installed h s w) (machines : ∀ e ∈ h, MachineInv e.before)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (gate : childExecutable s tid ≠ some 4) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (operands : RunOperandsAt h s tid) :
    ∃ u ph, Engine.step P s (.run i) = .next u [] ∧ SavedAt (h ++ [⟨s,.run i,u,[]⟩]) u tid ph := by
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk,facts⟩ := operands
  have phase : PreExecPhase ph := by
    cases ph with
    | setup j => exact .setup j
    | reporter j => exact .reporter j
    | engine => exact (gate walk.last.2).elim
    | retired => cases walk.last.2.symm.trans (TaskAt.lookup ref.toTaskAt)
    | engineExit | reporterExit | loaderDeath | killed => cases walk.last.2.symm.trans (resume_live ref)
  have atFork : (pre ++ f :: tail)[pre.length]? = some f := by simp
  obtain ⟨v,atSource⟩ := inv.prefix pre.length f (cut ▸ atFork)
  have before : Invariant installed pre f.before v := by simpa [cut] using atSource
  have machine := machines f (by simp [cut])
  obtain ⟨u,next,run,change,target,saved⟩ := preexec_run phase walk.last ref user image i ready facts
    (birth.statusFd_bounds before machine (last_segment (cut ▸ inv.reached)).1).2
  let e : Edge := ⟨s,.run i,u,[]⟩
  have record : RecordedPhase h s tid ph := ⟨pre,f,tail,p,cut,birth,live,walk⟩
  have index : outstandingChild (h ++ [e]) = some tid := (outstandingChild_snoc h e).trans record.index
  refine ⟨u,next,run,pre,f,tail ++ [e],p,by simp [cut,e],birth,?_,walk.step run change target,saved⟩
  intro n bound
  by_cases early : n ≤ tail.length
  · simpa only [List.take_append_of_le_length early] using live n early
  · have whole : n = (tail ++ [e]).length := by simp at bound ⊢; omega
    rw [whole,List.take_length]
    simpa [cut] using index

theorem prepared_run {h s w tid i} (inv : Invariant installed h s w) (machines : ∀ e ∈ h, MachineInv e.before)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (gate : childExecutable s tid ≠ some 4) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (operands : RunOperandsAt h s tid) :
    ∃ u ph, Engine.step P s (.run i) = .next u [] ∧ RecordedPhase (h ++ [⟨s,.run i,u,[]⟩]) u tid ph := by
  obtain ⟨u,ph,run,saved⟩ := prepared_run_saved inv machines ref user gate image ready operands
  exact ⟨u,ph,run,saved.record⟩

/-- Attach the known physical run to the pre-existing header fact. -/
theorem track_prepared_run {h s w tid i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (ref : KernelData.UserExecution s.external tid) (other : tid ≠ pid1) (user : s.external.userExecution? tid = some ref)
    (gate : childExecutable s tid ≠ some 4) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (operands : RunOperandsAt h s tid)
    (step : Engine.step P s (.run i) = .next u es) : ChildTrack rules (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨_,_,ran,record⟩ := prepared_run inv machines ref user gate image ready operands
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  exact record.childTrack (headerNoChild_step_of_run inv mi machines past old.1
    (fun _ _ on => (other (Option.some.inj (ref.selected.symm.trans on.1))).elim) step)

end ProvableZdr.Gate.Proof.Extra.ChildTrack

import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

private theorem same {k u : KernelData} (task : u.tasks = k.tasks := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) (contexts : u.fsContexts = k.fsContexts := by rfl)
    (files : u.openFiles = k.openFiles := by rfl) : MarkerResources k u :=
  ⟨tables,contexts,fun _ => by simp only [KernelData.task?,task],fun _ _ _ hit _ => files ▸ hit⟩

private theorem modify (k : KernelData) (id : Tid) (f : Task → Task)
    (keep : ∀ t, ((f t).fileTable,(f t).fsContext) = (t.fileTable,t.fsContext)) :
    MarkerResources k (k.modifyTask id f) := by
  refine ⟨rfl,rfl,?_,fun _ _ _ hit _ => hit⟩
  intro who
  rw [task?_modifyTask]
  split
  · subst who; cases k.task? id <;> simp [keep]
  · rfl

theorem setTask {k : KernelData} {id t} (row : k.task? id = some t) (next : Task)
    (keep : (next.fileTable,next.fsContext) = (t.fileTable,t.fsContext)) : MarkerResources k (k.setTask id next) := by
  refine ⟨rfl,rfl,?_,fun _ _ _ hit _ => hit⟩
  intro who
  rw [task?_setTask]
  split <;> first | rfl | subst who; simp [row,keep]

private theorem beginThread (k : KernelData) (id : Tid) (t : Task) (status : ExitStatus) :
    MarkerResources k (Syscalls.Exit.beginThread k id t status false) := by
  have retarget := Procs.retarget_invariant (MarkerResources k)
    (fun u who prior => prior.trans (modify u who _ (fun _ => rfl))) k id t (~~~t.blockedSignals) (.refl _)
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · exact same
  · have marked (w : Task.ExitWork) := retarget.trans (modify _ id
        (fun t => Rseq.clear {t with phase := .exiting w, pendingSignals := []}) (fun _ => rfl))
    repeat' split
    all_goals first | exact marked _ | exact (marked _).trans same

theorem groupExit (k : KernelData) (pid : ProcessId) (p : Process) (status : ExitStatus) (xs : List (Tid × Task)) :
    MarkerResources k (VM.startGroupExitMembers k pid p status xs) := by
  have fold (code : ExitStatus) (xs : List (Tid × Task)) (u : KernelData) :
      MarkerResources u (xs.foldl (fun v (id,t) => Syscalls.Exit.beginThread v id t code false) u) := by
    induction xs generalizing u with
    | nil => exact .refl _
    | cons item rest ih => exact (beginThread u item.1 item.2 code).trans (ih _)
  unfold VM.startGroupExitMembers
  dsimp only
  let prepared := {k with pendingExecs := k.pendingExecs.filter fun t _ => !( (k.task? t).any (fun (member : Task) => member.process == pid))}
  let code := p.groupExit.getD status
  let marked := prepared.modifyProcess pid fun g => {g with groupExit := some code}
  exact ((show MarkerResources k marked from same).trans (fold code xs marked)).trans same

private theorem scan {k u} (steps : Scan k u) : MarkerResources k u := by
  induction steps with
  | refl => exact .refl _
  | clearWake => exact modify _ _ _ (fun _ => rfl)
  | @dequeue k id t _ row info =>
    unfold Files.dequeueSignal
    split
    · apply (setTask row {t with pendingSignals := t.pendingSignals.erase info} rfl).trans
      exact modify _ _ _ (fun _ => rfl)
    · apply (show MarkerResources k (k.modifyProcess t.process fun p => {p with sharedPending := p.sharedPending.erase info}) from same).trans
      exact modify _ _ _ (fun _ => rfl)
  | fatal ready ran =>
    obtain ⟨p,_,_,eq⟩ := KernelFrame.fatal_group ready ran
    rw [eq]; exact groupExit ..
  | trans _ _ a b => exact a.trans b

/-- Delivering default signals and clearing an unregistered rseq notification
preserves every task's cwd and descriptor table, including during group exit. -/
theorem delivery {s u : KernelState} {platform tid es out intr growth}
    (ready : Files.DeliveryReady s.external) (inactive : ∀ t, s.external.task? tid = some t → t.rseq = none)
    (ran : Engine.deliverSignals platform s tid es intr growth = .next u out) : MarkerResources s.external u.external := by
  obtain ⟨v,events,steps,refresh⟩ := delivery_end ready ran
  apply (scan steps).trans
  cases row : v.external.task? tid with
  | some t =>
    rcases Files.unregistered_user_return row (steps.unregistered tid inactive _ row) refresh with eq | eq
    · rw [eq]; exact .refl _
    · rw [eq]; exact modify _ _ _ (fun _ => rfl)
  | none =>
    simp [Rseq.onUserReturn,Rseq.refreshIfNotified,row] at refresh
    obtain ⟨rfl,_⟩ := refresh
    exact .refl _

end ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources

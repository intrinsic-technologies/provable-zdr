import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentRows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ResourceDelivery
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildParentCall
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentReturnRows

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath SealSite.ChildGate KernelFrame

private theorem completeObservation {s u : KernelState} {tid r es} {obs : ParentRows.Observations}
    (other : tid ≠ pid1) (saved : ParentRows.Rows obs tid r.kernel) (ready : Files.DeliveryReady r.kernel)
    (inactive : ∀ t, r.kernel.task? pid1 = some t → t.rseq = none)
    (noRestore : ∀ c fp, r.outcome ≠ .restores c fp) (noExec : ∀ ip sp, r.outcome ≠ .executes ip sp)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    ParentRows.Rows obs tid u.external ∧ u.external.current ≠ some tid ∧ MarkerResources r.kernel u.external := by
  cases out : r.outcome with
  | returns v =>
    obtain ⟨c,delivery⟩ := returning_delivery out done_
    obtain ⟨cur,found,_⟩ := pendingSyscall_lookup c
    let state := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry v)
    have row : ParentRows.Rows obs tid state.external := saved.set _ (fun eq => (other eq.symm).elim)
    have good : Files.DeliveryReady state.external :=
      (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Schedule ProvableZdr.Gate.Proof.Extra.KernelStop.ready_set) ready found rfl
    have noRseq (t : Task) (hit : state.external.task? pid1 = some t) : t.rseq = none := by
      change (r.kernel.setTask pid1 {c.task with phase := .user}).task? pid1 = some t at hit
      simp only [task?_setTask,ite_true,Option.some.injEq] at hit
      cases hit; exact inactive c.task found
    obtain ⟨ph,pick⟩ := PhaseFrame.delivery good noRseq delivery
    refine ⟨row.atFrame ph,?_,(MarkerResources.setTask found {c.task with phase := .user} rfl).trans (MarkerResources.delivery good noRseq delivery)⟩
    intro selected
    rcases pick with eq | eq
    · exact other (Option.some.inj (selected.symm.trans (eq.trans cur)))
    · cases selected.symm.trans eq
  | restores c fp => exact (noRestore c fp out).elim
  | executes ip sp => exact (noExec ip sp out).elim
  | blocked =>
    have refreshed : ParentRows.Rows obs tid (Rseq.scheduleRefreshFor r.kernel pid1) :=
      saved.atFrame (PhaseFrame.modify _ pid1 Rseq.scheduleRefresh (fun _ _ => rfl))
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
    repeat' first | contradiction | (cases done_; first
      | exact ⟨saved,nofun,.refl _⟩ | exact ⟨refreshed,nofun,(MarkerResources.refl _).park pid1⟩
      | exact ⟨saved,nofun,⟨rfl,rfl,fun _ => rfl, fun _ _ _ hit _ => hit⟩⟩) | split at done_
  | exits =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    rename_i no
    cases done_
    refine ⟨saved,?_,.refl _⟩
    cases cur : r.kernel.current with
    | none => exact nofun
    | some id => simp [cur] at no

/-- The parent's handler and its return never supply a new saved child context.
Its completion may deliver a signal and still keeps the child's descriptor rows. -/
theorem parent_reply_context {h s w u tid a es r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    (∀ q, taskResume? u tid = some q → taskResume? s tid = some q) ∧ MarkerResources r.kernel u.external := by
  have raw := ParentRows.stored_parent_call inv src index other (exactObservations_start s tid) call ran
  obtain ⟨⟨_,ready,restores⟩,executes⟩ := KernelFrame.handlerKept src.machine pending ran
  obtain ⟨obs,off,rows⟩ := completeObservation other raw ready (handler_unregistered src.machine call ran pid1) restores (executes rfl) done_
  refine ⟨?_,rows⟩
  intro q shown
  obtain ⟨t,hit⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) shown
  exact exactObservations_target hit obs (fun _ cur => (off cur).elim) shown

end ProvableZdr.Gate.Proof.Sub.ChildSetup

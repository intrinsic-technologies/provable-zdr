import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.DeliveryWait
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.LinuxLemmas.Syscall
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem returnIngress {s u : KernelState} {tid es value} {r : Syscalls.Result}
    (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .returns value)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    (∃ caller, r.kernel.pendingSyscall? tid = some caller) ∧ WaitFree tid u.external := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
  split at done_ <;> try contradiction
  -- lean-x86: a returned restart code ends at one of two gaps.
  split at done_
  · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases hit : r.kernel.pendingSyscall? tid with
  | none => simp [hit] at done_
  | some caller =>
    simp only [hit] at done_
    refine ⟨⟨caller,rfl⟩,?_⟩
    let resumed := Engine.resumeSyscall {s with external := r.kernel} caller
      (Engine.returnFromSyscall caller.entry value)
    have live : Files.DeliveryReady resumed.external := by
      refine ⟨ready.root, ?_, ready.actions⟩
      change ((r.kernel.setTask tid {caller.task with phase := .user}).task? pid1).map _ = _
      rw [task?_setTask]
      split
      · subst tid
        have was := ready.init
        rw [show r.kernel.task? pid1 = some caller.task from Option.get_mem caller.present] at was
        exact was
      · exact ready.init
    apply WaitFree.delivery (s := resumed) _ live done_
    intro t row
    change (r.kernel.setTask tid {caller.task with phase := .user}).task? tid = some t at row
    simp only [task?_setTask,ite_true] at row
    cases row
    trivial

theorem recordedExecWait {h j w i q run joint} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (rec : Recorded h i q run joint) : WaitFree run.tid joint.external := by
  obtain ⟨⟨s,d,u,es⟩,pos,hit,eq⟩ := exec_of_projection rec.projection rec.started
  change u = joint at eq
  subst u
  cases d <;> try solve | simp [executed] at hit
  rename_i answers
  let n := projectionExecIndex (history h) q run.tid
  change h[n]? = some ⟨s,.reply answers,joint,es⟩ at pos
  obtain ⟨_,atExec⟩ := inv.prefix n _ pos
  obtain ⟨lt,get⟩ := List.getElem?_eq_some_iff.mp pos
  have split := (List.take_append_drop n h).symm
  rw [List.drop_eq_getElem_cons lt,get] at split
  have src0 := Sub.Pid1FdSources.src_at src split
  have step := Cleanup.reached_member_step inv.reached (List.mem_of_getElem? pos)
  obtain ⟨_,found⟩ := Sub.ChildExec.ImageParts.executed_present hit
  obtain ⟨call,r,ip,sp,_,nr,ran,out,done_⟩ := KernelFrame.executed_handler src0.machine step hit found
  have rows := Sub.KfFields.TaskPhases.iff_rows.mp (Sub.KfFields.TaskPhases.of_source atExec src0)
  rw [call.selected] at rows
  have peers := Sub.KfFields.TaskPhases.exec src0.machine rows.peers call nr ran
  have ready := (KernelFrame.childExecveFilesFilters src0.machine call nr ran).1.1.ready
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
  split at done_ <;> try contradiction
  split at done_ <;> try contradiction
  rename_i actor a old cur get _
  split at done_ <;> try contradiction
  have row : r.kernel.task? actor = some a := by simpa [KernelData.currentTask?,cur] using get
  have user : a.phase = .user := Procs.user_of_isUser (by rename_i hg; exact (show a.process = old.process ∧ a.phase.isUser = true by simpa using hg).2)
  have same : actor = run.tid := by
    apply Classical.byContradiction
    intro away
    have inactive := peers actor away a row
    simp [Sub.KfFields.TaskPhases.Allowed,user] at inactive
  apply WaitFree.delivery _ ready done_
  intro b atB
  change r.kernel.task? run.tid = some b at atB
  rw [←same,row] at atB
  cases atB
  simp [user,WaitFreePhase]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

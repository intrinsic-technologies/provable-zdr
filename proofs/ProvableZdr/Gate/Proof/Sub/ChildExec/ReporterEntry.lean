import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterPosition
import ProvableZdr.Gate.Proof.Sub.ChildExec.SetupDecision

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

theorem setup_place {s tid p j r} (held : Holds rules tid p (.setup j) s)
    (shown : taskResume? s tid = some r) : place r.pc = .beforeWrite := by
  rcases held.1.1 r shown with ⟨_,row,mem,pc,_⟩ | ⟨_,_,_,pc,_⟩ | ⟨_,region⟩
  · exact pc ▸ (by decide +kernel : ∀ row ∈ armRows, place row.1 = .beforeWrite) row mem
  · rw [pc]; decide
  · rcases region with ⟨_,body⟩ | ⟨w,mem,_,_,_,⟨_,pos⟩ | ⟨_,pc,_⟩⟩
    · exact (by decide +kernel : ∀ a ∈ postPcs, place a = .beforeWrite) _ body
    · exact (by decide +kernel : ∀ w ∈ postWrappers, ∀ a ∈ w.pcs, place a = .beforeWrite) w mem _ pos
    · rw [pc]; exact (by decide +kernel : ∀ w ∈ postWrappers, place (w.sys + 2) = .beforeWrite) w mem

private theorem setup_run_place {s u tid p j i es} (frame : SetupFrame s tid p)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) {r} (shown : taskResume? u tid = some r) :
    place r.pc = .beforeWrite := by
  obtain ⟨base,word⟩ := frame.session _ (resume_live ref)
  have facts := frame.path.setup_run_facts held ref base word frame.saved.dupNumber frame.saved.serviceNumbers
  have image := (frame.path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  have user := user_execution_lookup ref
  have ready := frame.path.cpu.ready ref i
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,mem,pc,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · obtain ⟨_,_,ran,_,_,_,dest⟩ := fork_dup_run_position held ref user image i ready (fun pc =>
      ⟨facts.syscallSetup _ List.mem_cons_self (congrArg BitVec.toNat pc),facts.dupNumber pc⟩)
      facts.flagWrite facts.dupPush facts.dupFailure ⟨row,mem,pc⟩
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    exact (by decide +kernel : ∀ a ∈ forkDestinations, place a = .beforeWrite) _ (dest _ shown)
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    rcases region with ⟨_,body⟩ | ⟨w,mem,_,_,_,⟨_,atPc⟩ | ⟨bad,_⟩⟩
    · obtain ⟨_,_,ran,_,_,_,_,dest⟩ := post_body_run_position held ref user image i ready body facts.post
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
      exact (by decide +kernel : ∀ a ∈ postDestinations, place a = .beforeWrite) _ (dest _ shown)
    · obtain ⟨svc,side,rfl⟩ := wrapper_service .post mem
      have old : Holds rules tid p (svc.region.phase (3 : Fin 4)) s := by rw [side]; exact held
      have setup := facts.syscallSetup _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨svc,svc.listed,rfl⟩))
      obtain ⟨_,ran,_,next,_⟩ := service_run svc old facts.serviceNumbers facts.reporterFd facts.reporterReturn
        ref user image i ready atPc setup
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
      rw [side] at next
      exact setup_place next shown
    · cases bad

/-- The first edge leaving setup can reach only instructions preceding the
reporter's result test, including the failure destinations of the dup and post-dup jumps. -/
theorem entry_place {h s w u tid p j d es r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid) (next : ¬ Outside u tid)
    (frame : SetupFrame s tid p) (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (held : Holds rules tid p (.setup j) s) (step : Engine.step P s d = .next u es)
    (shown : taskResume? u tid = some r) : place r.pc = .beforeWrite := by
  cases setup_action inv src other index inside next ⟨r,shown⟩ frame held step with
  | child i eq ref => subst d; exact setup_run_place frame held ref step shown
  | kept same _ => exact setup_place held (same.symm.trans shown)
  | kernel _ ker =>
    cases ker.context r shown with
    | saved old => exact setup_place held old
    | completed e v old => exact setup_place (r := entryView e) held old
    | restarted t en code got ph => exact (clean t en code got ph).elim

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit

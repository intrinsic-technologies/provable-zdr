import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssueRoutes
import ProvableZdr.Gate.Contracts.CallSetup.VisibleChild
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup CryptoBridge

/-- Recover the archived successor of an edge, including the final edge of a trace. -/
theorem attest_after_edge {pre e tail s w} (inv : Invariant installed (pre ++ e :: tail) s w) :
    ∃ v, Invariant installed (pre ++ [e]) e.after v := by
  have path := (last_segment (e := e) inv.reached).2
  cases path with
  | nil => exact ⟨w,inv⟩
  | @cons _ d u es rest _ _ _ _ =>
    let next : Edge := ⟨e.after,d,u,es⟩
    let front := pre ++ [e]
    have arch : Invariant installed (front ++ next :: rest) s w := by simpa [front,next] using inv
    obtain ⟨v,snap⟩ := arch.prefix front.length next (by simp)
    exact ⟨v,by simpa only [List.take_left] using snap⟩

/-- At the unique dispatcher CALL there can be no live child. Visibility
through the entire measured prelude keeps that fact up to the saved issue. -/
theorem attest_draw_issue_child_free {h issue} (origin : WrapperIssuePrefix getrandomPrelude h issue) :
    outstandingChild h = none := by
  cases origin with
  | @push pre s i u body c j split src sel _ direct encoded _ visible _ _ _ _ _ =>
    obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length direct
    have listed := relative_source_listed (atRow ▸ row.control.1) (atRow ▸ row.control.2.1)
      (by decide) (by decide) encoded
    have pc : s.RIP = 0x401453 := BitVec.toNat_inj.mp (List.mem_singleton.mp (wrapper_issue_callers.2.1 ▸ listed))
    have seen : ∀ e ∈ (⟨s,.run i,u,[]⟩ : Edge) :: body, ∃ ip, parentAt e.before ip := by
      intro e mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨_,_,Control.activeContext sel.1 sel.2,rfl⟩
      · exact visible e later
    rw [split,outstanding_visible_suffix seen]
    cases child : outstandingChild pre with
    | none => rfl
    | some tid =>
      have window := src.endpoint.refined.lifetime.parent tid child sel.1 sel.2
      rw [pc] at window
      exact False.elim ((by decide : ¬ChildWindow 0x401453) window)

/-- A pending PID 1 syscall excludes every resume edge before its first
reply. None of the remaining decisions can introduce or reap a child in
the syscall transcript. -/
theorem attest_pending_child {s tail t task entry} (path : DispatcherPath s tail t)
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry)
    (wait : ∀ e ∈ tail, ∀ a, e.decision ≠ .reply a) (old : Option Tid) :
    tail.foldl childAfter old = old := by
  induction path with
  | nil => rfl
  | @cons a d b es rest t step _ _ ih =>
    let e : Edge := ⟨a,d,b,es⟩
    have off : ∀ ans, d ≠ .reply ans := wait e List.mem_cons_self
    have silent : e.call = none := by
      cases d <;> try rfl
      case reply => exact (off _ rfl).elim
      case resume =>
        rw [VM.engine_resume_pending _ _ current found phase] at step
        contradiction
    obtain ⟨cur,lookup,_⟩ := pending_nonreply_frame current found phase off step
    simp only [List.foldl_cons]
    change rest.foldl childAfter (childAfter old e) = old
    rw [show childAfter old e = old by simp [childAfter,silent]]
    exact ih cur lookup (fun x mem => wait x (List.mem_cons_of_mem e mem))

end ProvableZdr.Gate.Proof.Receive

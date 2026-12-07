import ProvableZdr.Gate.Proof.Sub.KfProvenance.WriterStep
import ProvableZdr.Gate.Contracts.Attempt.InputClose
import ProvableZdr.Gate.Contracts.Launch.ExecPipes

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The restoring edge in a recorded attempt must allocate that exact numeric identity again. -/
theorem restoration_allocation {h s w} {n : Nat} {e : Edge} {p : PipeId}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (atN : h[n]? = some e)
    (was : e.before.external.pipeHasWriter p = false) (back : e.after.external.pipeHasWriter p = true) :
    ∃ a, ∃ (ref : KernelData.PendingSyscall e.before.external pid1) (which : Launch.Pipe2Which),
      e.decision = .reply a ∧ e.before.external.pendingSyscall? pid1 = some ref ∧
      Engine.syscallNumber ref.entry.context = 293 ∧ Launch.PendingPipe2 which.fildes which.retPC e.before ∧
      which.priorMon (h.take n) e.before ∧ p = e.before.external.freshPipe ∧
      HandlerWalks.SoleWriter e.after.external p := by
  obtain ⟨v,prior⟩ := inv.prefix n e atN
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp atN
  have split : h = h.take n ++ e :: h.drop (n+1) := by
    conv => lhs; rw [← List.take_append_drop n h,List.drop_eq_getElem_cons bound,eq]
  have mem := List.mem_of_getElem? atN
  rcases writers_from_or_new_pipe (p := p) prior (src.earlier split)
    (reached_edge_step inv.reached mem) (inv.edges e mem).permitted with keep | new
  · obtain ⟨id,f,hit,target,writable⟩ := ExecPipes.openFile_of_writer back
    obtain ⟨g,old,kind,write⟩ := keep id ⟨f,hit,target,writable⟩
    exact Bool.noConfusion (was.symm.trans (ExecPipes.writer_of_openFile (state := e.before) old kind write))
  · exact new

/-- The last writer disappeared on an actual PID-1 close inside this attempt, strictly
before a PID-1 pipe2 reused its numeric identity. -/
theorem restoration_window {h s w} {i : Nat} {q : Attempt} {p : PipeId} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (row : (monAt installed h).attempts[i]? = some q) (first : q.pipes[0]? = some p)
    (closed : q.inputClosed = true) (had : s.external.pipeHasWriter p = true) :
    ∃ (k : Nat) (a : Edge) (c : Call) (n : Nat) (e : Edge) (answers : List Syscalls.Answer)
      (which : Launch.Pipe2Which), q.beginAt ≤ k ∧ h[k]? = some a ∧ a.call = some c ∧
      c.tid = pid1 ∧ c.nr = 3 ∧ c.result = some 0 ∧ a.before.external.pipeHasWriter p = true ∧
      a.after.external.pipeHasWriter p = false ∧ k < n ∧ h[n]? = some e ∧ e.decision = .reply answers ∧
      Launch.PendingPipe2 which.fildes which.retPC e.before ∧ which.priorMon (h.take n) e.before ∧
      p = e.before.external.freshPipe ∧ HandlerWalks.SoleWriter e.after.external p := by
  obtain ⟨_,k,a,c,actual,lo,_,atK,seen,who,nr,result,before,gone⟩ :=
    ((Contracts.Attempt.closeAt_monitor installed (history h)).wit i q row).closeWindow closed
  cases Option.some.inj (actual.symm.trans first)
  apply Classical.byContradiction
  intro no
  have absent := ExecPipes.carry_to_end inv.reached (fun t => t.external.pipeHasWriter p = false) atK gone (by
    intro n e later atN was
    cases back : e.after.external.pipeHasWriter p with
    | false => rfl
    | true =>
      obtain ⟨answers,_,which,dec,_,_,pending,prior,same,sole⟩ := restoration_allocation inv src atN was back
      exact (no ⟨k,a,c,n,e,answers,which,lo,atK,seen,who,nr,result,before,gone,later,atN,dec,
        pending,prior,same,sole⟩).elim)
  exact Bool.noConfusion (absent.symm.trans had)

end ProvableZdr.Gate.Proof.Sub.KfProvenance

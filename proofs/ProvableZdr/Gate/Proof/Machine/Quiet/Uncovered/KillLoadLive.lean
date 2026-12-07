import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillWaitClear
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillLoadGuard
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSlotLive

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open Sub.MTruncate Sub.ChildReadEnds Sub.Pid1FdSources Sub.Kept CallSetup Census Census.Prov

private theorem read_zero {h s} (mc : Control.MachineControl h s) (sel : Control.selected s)
    (zero : SlotZero s) : memLoad s.external 0x451098 64 = 0 := by
  apply storedByte_injective (by decide)
  intro j lt
  have read := Receive.weights_bss_word_byte mc sel 0x451098 (memLoad s.external 0x451098 64) rfl j lt
    (by change 0x408000 ≤ 0x451098 + j; omega) (by change 0x451098 + j < 0x554728; omega)
  have byte : ∀ k : Fin 8, storedByte (0 : BitVec 64) k.val = 0 := by decide
  exact (Option.some.inj (read.symm.trans (zero j lt))).trans (byte ⟨j,lt⟩).symm

theorem SlotLane.live_load (l : SlotLane) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = l.move) :
    ∃ pre x post v i tid, h = pre ++ x :: post ∧ Invariant installed pre x.before v ∧
      Control.selected x.before ∧ x.decision = .run i ∧ x.before.RIP.toNat = l.load ∧
      s.regValue l.reg = memLoad x.before.external 0x451098 64 ∧ Live pre tid ∧
      OnlyCalls [] (x :: post) := by
  obtain ⟨pre,x,post,v,i,split,prior,sel,dec,ip,word,quiet⟩ := l.load_source inv src on pc
  rcases zero_or_live_of_wait wait_slot_zero prior (src_at src split) with zero | ⟨tid,live⟩
  · exact (l.nonzero inv src on pc (word.trans (read_zero prior.endpoint.refined.machine sel zero))).elim
  refine ⟨pre,x,post,v,i,tid,split,prior,sel,dec,ip,word,live,?_⟩
  intro e mem c call pid
  rcases List.mem_cons.mp mem with rfl | inner
  · simp [Edge.call,dec] at call
  · exact (quiet e inner c call pid).elim

/-- The global cleanup and pre-fork failure moves cannot execute with a nonzero PID:
their loads lie outside the live child's fork/wait region. -/
theorem outside_load (l : SlotLane) (other : l = .cleanup ∨ l = .failure) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = l.move) : False := by
  obtain ⟨pre,x,_,_,_,_,split,prior,sel,_,ip,_,live,_⟩ := l.live_load inv src on pc
  obtain ⟨span,listed,lo,hi,_⟩ := region_before_failed_wait prior (src_at src split) live _ (here_capture sel)
  have off : ∀ p ∈ forkWaitSpans, ¬ (p.lo ≤ l.load ∧ l.load ≤ p.hi) := by
    rcases other with rfl | rfl <;> decide
  exact off _ listed ⟨Nat.le_trans lo (Nat.le_of_eq ip),Nat.le_trans (Nat.le_of_eq ip.symm) hi⟩

private theorem live_tail {pre post : List Edge} {tid} (live : Live pre tid) (quiet : OnlyCalls [] post) :
    Live (pre ++ post) tid := by
  obtain ⟨out,clean⟩ := live
  refine ⟨?_,?_⟩
  · suffices ∀ a, post.foldl childAfter a = a by simpa only [outstandingChild,List.foldl_append,this] using out
    intro a
    induction post generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih (fun y mem => quiet y (List.mem_cons_of_mem _ mem))]
      exact childAfter_quiet (fun c hit pid => (List.not_mem_nil (quiet _ List.mem_cons_self c hit pid)).elim) _
  · rintro ⟨k,x,c,n,found,call,pid,nr,res,neg,arg⟩
    by_cases early : k < pre.length
    · rw [List.getElem?_append_left early] at found
      exact clean ⟨k,x,c,n,found,call,pid,nr,res,neg,arg⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt early)] at found
      exact List.not_mem_nil (quiet x (List.mem_of_getElem? found) c call pid)

/-- At the request cleanup move R14 equals the tracked PID, and its wait has not failed. -/
theorem request_live {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400417) :
    ∃ tid, Live h tid ∧ s.regValue .r14 = tidV tid := by
  obtain ⟨pre,x,post,_,_,tid,split,prior,sel,_,ip,word,live,quiet⟩ := SlotLane.request.live_load inv src on pc
  have mem := mem40040e_of_source (SlotLoose.childSlotStep_of_spill_src Pid1Prov.outputSpill)
    prior (src_at src split) live sel (BitVec.eq_of_toNat_eq ip)
  exact ⟨tid,split ▸ live_tail live quiet,word.trans (slot_word prior.endpoint.refined.machine sel mem)⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentKill

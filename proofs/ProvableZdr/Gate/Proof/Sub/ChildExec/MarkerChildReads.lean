import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildOutcome
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.Writer
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalReporter

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Contracts.Attempt Sub.PhaseWindows

/-- Every later walk for this child has already passed the scalar write.
Its reporter, engine and exit phases all exclude a second exec. -/
private theorem no_exec_past_write {h s w} {idx i j : Nat} {q : Attempt} {tid : Tid}
    {prior suffix : List Edge} {fork write e : Edge} {c wr : Call}
    (inv : Invariant installed h s w) (row : (monAt installed h).attempts[idx]? = some q)
    (child : q.child = some tid) (cut : attemptEdges ⟨h,none⟩ q = prior ++ fork :: suffix)
    (seen : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (writeAt : suffix[i]? = some write)
    (wrote : write.call = some wr) (writer : wr.tid = tid) (scalar : wr.nr = 1)
    (lt : i < j) (found : suffix[j]? = some e) : executed e tid = false := by
  have src := inv.sourceFacts
  obtain ⟨lo,_,_⟩ := (inv.endpoint.refined.attempts.processes idx q row).child tid child
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  obtain ⟨_,_,hist,_,_,_⟩ := KfSigkill.site inv row cut seen who nr result (by omega)
  obtain ⟨_,edgeSrc,_⟩ := KfSigkill.facts_at inv src (KfSigkill.split_at hist found)
  obtain ⟨_,writerSrc,_⟩ := KfSigkill.facts_at inv src (KfSigkill.split_at hist writeAt)
  apply KfSigkill.not_executed_of (fun t ht => ChildCases.noExecPhase edgeSrc.machine ht)
  intro pending hp
  obtain ⟨_,task,_⟩ := pendingSyscall_lookup pending
  obtain ⟨_,ph,walk⟩ := KfSigkill.walk_at inv src row child cut seen who nr result found task
  have decomp : suffix.take j = (suffix.take i ++ [write]) ++ (suffix.drop (i+1)).take (j-(i+1)) := by
    conv => lhs; rw [show j = (i+1)+(j-(i+1)) by omega]
    rw [List.take_add,List.take_add_one,writeAt]
    rfl
  rw [decomp] at walk
  have late := KfSigkill.late_of_prefix
    (fun _ _ w => KfSigkill.late_after_write writerSrc.machine other wrote writer scalar w) _ _ rfl walk
  exact KfSigkill.no_execve_late edgeSrc.machine other walk late pending hp

private theorem gate_read_excluded {e : Edge} {d : Call} (mi : MachineInv e.before)
    (call : e.call = some d) (other : d.tid ≠ pid1) (nr : d.nr = 0 ∨ d.nr = 19)
    (preexec : (Extra.taskResume? e.before d.tid).isSome = true → childExecutable e.before d.tid ≠ some 4) :
    False := by
  have forbidden : d.nr ∉ childGateNumbers := by rcases nr with h | h <;> rw [h] <;> decide
  apply forbidden
  cases dec : e.decision with
  | reply a =>
    obtain ⟨ref,_,num,_,_⟩ := call_reply dec call
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup ref
    exact num ▸ (mi.childCalls.gate.pending d.tid other ref
      (preexec (by simp [Extra.taskResume?,found,phase]))).allowed
  | resume t a =>
    obtain ⟨eq,task,entry,wait,found,phase,num,_,_⟩ := call_resume dec call
    rw [eq] at other preexec
    exact num ▸ (mi.childCalls.gate.waiting t task entry other found (.inl ⟨wait,phase⟩)
      (preexec (by simp [Extra.taskResume?,found,phase]))).allowed
  | _ => simp [Edge.call,dec] at call

/-- Between the first marker write and the recorded read, only PID 1 can issue
a scalar or vectored read. The surviving child is still running the gate. -/
theorem markerSpan_read_caller : MarkerSpan fun _ e => ∀ d : Call, e.call = some d →
    (d.nr = 0 ∨ d.nr = 19) → d.tid = pid1 := by
  intro h s w idx q tid id prior fork suffix c inv row _ child pipe cut seen who nr result
  intro early write later cutW first wr file wrote writer scalar count opened target one r read bytes
    beforeR atR finish marker set n e beforeN lt found d called readNr
  have inside := Sub.PhaseWindows.in_attempt (q := q) (K := n) (by omega)
    (fun f eq => Nat.le_trans (Nat.le_of_lt lt) (finish f eq)) found
  rw [cut,List.getElem?_append_right (by omega)] at inside
  let k := n-q.beginAt-1-prior.length-1
  rw [show n-q.beginAt-1-prior.length = k+1 by dsimp [k]; omega,List.getElem?_cons_succ] at inside
  have src := inv.sourceFacts
  obtain ⟨t,atTask⟩ := Sub.PhaseWindows.call_task called
  have dom := KfSigkill.domain_at inv src row child cut seen who nr result inside
  by_cases off : d.tid = pid1
  · exact off
  exfalso
  have same := Option.some.inj ((dom.task d.tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (Option.isSome_of_eq_some atTask))).resolve_left off)
  obtain ⟨_,_,⟨_,edgeInv⟩,_,_⟩ := Sub.PhaseWindows.edge_facts inv found
  apply gate_read_excluded edgeInv.sourceFacts.machine called off readNr
  rw [same]
  apply KfSigkill.gate_at inv src row child cut seen who nr result inside
  intro j x _ atX
  have atW : suffix[early.length]? = some write := by simp [cutW]
  rcases Nat.lt_trichotomy j early.length with pre | eq | post
  · rw [cutW,List.getElem?_append_left pre] at atX
    cases ex : executed x tid with
    | false => rfl
    | true =>
      have pending := first x (List.mem_of_getElem? atX)
      rw [preExecObservation_of_exec ex] at pending
      cases pending
  · cases eq
    cases Option.some.inj (atX.symm.trans atW)
    exact Sub.PhaseWindows.write_not_executed wrote scalar
  · exact no_exec_past_write inv row child cut seen who nr result atW wrote writer scalar post atX

end ProvableZdr.Gate.Proof.Sub.ChildExec

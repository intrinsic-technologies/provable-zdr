import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.BeforeForkCut
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Description
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.UniqueReader

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Pid1OpenSites.Launch

theorem projectionTid {tr q run} (proj : childProjection tr q = some run) : q.child = some run.tid := by
  unfold childProjection at proj
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at proj
  obtain ⟨tid,child,_,_,_,_,h⟩ := proj
  split at h
  · simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨_,_,rfl⟩ := h; exact child
  · cases h; exact child

/-- Resolve the descriptor actually held at a read, including the original
descriptor when the edge resumes a blocked call. -/
theorem slotAtRead {h w e i q c n id bs r} (input : OutputInput h w e i q c n id bs)
    (key : callFileId e c = some r) {f} (atFile : e.callFile c = some f) (target : f.target = .pipe id) :
    ∃ fd, PipeSlot e.before fd r id f.status := by
  obtain ⟨s,d,u,es⟩ := e
  have call := input.cs.call
  cases d with
  | reply a =>
    exact ⟨_,PipeSlot.of_lookup (by simpa only [callFileId,input.cs.tid] using key)
      (by simpa only [Edge.callFile,input.cs.tid] using atFile) target rfl⟩
  | resume t a =>
    have who := (Contracts.Attempt.call_resume rfl call).1
    cases who.symm.trans input.cs.tid
    obtain ⟨_,task,entry,wait,found,phase,number,_,_⟩ := Contracts.Attempt.call_resume
      (e := ⟨s,.resume pid1 a,u,es⟩) rfl call
    have ref : wait.references.head? = some r := by
      simpa only [callFileId,found,Task.heldWait,phase,Option.bind_eq_bind,Option.bind_some] using key
    have opened : s.external.openFiles.openFiles.get? r = some f := by
      simpa only [Edge.callFile,found,Task.heldWait,phase,ref,Option.bind_eq_bind,Option.bind_some] using atFile
    obtain ⟨tbl,fd,ent,tab,slot,eq⟩ := Quiet.Handlers.PipeWaitSlots.parentHeads
      descriptorFrame input.invariant input.invariant.sourceFacts found phase
      (.inl (BitVec.eq_of_toNat_eq (number.symm.trans input.nr))) ref
    exact ⟨fd,task,tbl,ent,f,found,tab,slot,eq,opened,target,rfl⟩
  | _ => cases call

/-- The original output reader is held on every earlier pre-wait turn used by
the projection. The same numbered descriptor works for every turn. -/
theorem interleavingReaderSlot {h w e i q c n id bs run r} (input : OutputInput h w e i q c n id bs)
    (proj : childProjection (history h) q = some run) (old : AttemptDrain (history h) q run r) :
    ∃ fd, ∀ z, beforeChild (history h) q run.tid z →
      PipeSlot z.before fd r run.sink 0 ∧ ¬ Pid1FdSources.PipeLifetime.Closed fd z := by
  have inv := input.invariant
  have active := input.cs.active
  have child := projectionTid proj
  have sink := Option.some.inj ((projectionSink proj).symm.trans input.sink)
  obtain ⟨key,f,atF,access⟩ := outputReadDescription input proj old
  obtain ⟨g,atG,target⟩ := input.read.file
  cases Option.some.inj (atF.symm.trans atG)
  obtain ⟨fd,slot⟩ := slotAtRead input key atF target
  obtain ⟨_,_,fork,member,call,seen,pid,nr,result⟩ := (inv.endpoint.refined.attempts.processes i q active.2).child _ child
  obtain ⟨pre,suffix,split⟩ := List.append_of_mem member
  have zero := (slotModes inv slot).resolve_right (fun one => by
    have readable : (Llama2c.pipeFile id 1).Readable := ChildReadEnds.readable_of_status one.symm access
    exact (by decide : ¬ (Llama2c.pipeFile 0 1).Readable) readable)
  have held := slotAndNoCloseAfterFork inv active child input.sink slot split seen pid nr result
  refine ⟨fd,?_⟩
  intro z turn
  obtain ⟨l,mid,next,rest,where_,_⟩ := beforeChildAfterFork inv active child split seen pid nr result turn
  have here := held z (by rw [where_]; simp)
  exact ⟨sink ▸ zero ▸ here.1,here.2⟩

theorem interleavingReader {h w e i q c n id bs run r} (input : OutputInput h w e i q c n id bs)
    (proj : childProjection (history h) q = some run) (old : AttemptDrain (history h) q run r) :
    ∃ fd, ∀ z, beforeChild (history h) q run.tid z →
      descriptorId z.before pid1 fd = some r ∧ ∃ f, z.before.external.openFiles.openFiles.get? r = some f ∧
        f.target = .pipe run.sink ∧ f.Readable := by
  obtain ⟨fd,slot⟩ := interleavingReaderSlot input proj old
  refine ⟨fd,?_⟩
  intro z turn
  have here := (slot z turn).1
  obtain ⟨file,_,lookup,tg,flags⟩ := here.resolve
  exact ⟨here.key,file,lookup,tg,ChildReadEnds.readable_of_status flags (by
    exact (by decide : (Llama2c.pipeFile 0 0).Readable))⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts

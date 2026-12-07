import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadAccess
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.RetryCopy

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Pid1OpenSites.Launch

/-- The source descriptor and number for this scalar read, including its
original slot when a blocked read resumes. -/
theorem scalarReadSource {h w e i q c n id bs f} (input : ScalarInput h w e i q c n id bs)
    (atFile : e.callFile c = some f) (target : f.target = .pipe id) :
    ∃ fd k, PipeSlot e.before fd k id f.status ∧ callFileId e c = some k ∧ f.Readable := by
  have inv := input.invariant
  obtain ⟨s,d,u,es⟩ := e
  have call := input.cs.call
  cases d with
  | reply a =>
    have access := (scalarEffectReply input atFile target).1
    have look : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some f := by
      simpa only [Edge.callFile,input.cs.tid] using atFile
    obtain ⟨k,slot⟩ := slotOfFile look target rfl
    exact ⟨_,k,slot,by simpa only [callFileId,input.cs.tid] using slot.key,access⟩
  | resume t a =>
    have who := (Contracts.Attempt.call_resume rfl call).1
    cases who.symm.trans input.cs.tid
    obtain ⟨_,task,entry,wait,found,phase,number,_,_⟩ := Contracts.Attempt.call_resume
      (e := ⟨s,.resume pid1 a,u,es⟩) rfl call
    have held : ∃ k, wait.references.head? = some k ∧ s.external.openFiles.openFiles.get? k = some f := by
      simpa [Edge.callFile,found,Task.heldWait,phase,Option.bind_eq_some_iff] using atFile
    obtain ⟨k,head,opened⟩ := held
    have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (number.symm.trans input.nr)
    have access := parkedReadAccess inv found phase zero head opened
    obtain ⟨tbl,fd,ent,tab,slot,eq⟩ := Quiet.Handlers.PipeWaitSlots.parentHeads
      descriptorFrame inv inv.sourceFacts found phase (.inl zero) head
    have heldSlot : PipeSlot s fd k id f.status := ⟨task,tbl,ent,f,found,tab,slot,eq,opened,target,rfl⟩
    exact ⟨fd,k,heldSlot,by simp [callFileId,found,Task.heldWait,phase,head],access⟩
  | _ => cases call

/-- Both an issued read and a resumed read use the description created for the
forked attempt's output pipe. A resumed read keeps its original access mode. -/
theorem outputReadDescription : OutputReadDescription := by
  intro h w e i q c n id bs input run reader proj old
  have inv := input.invariant
  have active := input.cs.active
  have sink := Option.some.inj ((projectionSink proj).symm.trans input.sink)
  obtain ⟨tid,child⟩ : ∃ tid, q.child = some tid := by
    cases child : q.child with
    | none => simp [childProjection,child] at proj
    | some tid => exact ⟨_,rfl⟩
  obtain ⟨f,atFile,target⟩ := input.read.file
  obtain ⟨_,_,slot,key,access⟩ := scalarReadSource input.scalar atFile target
  have same := readerSlotAgrees inv active child (sink ▸ old.origin) slot
    (ChildReadEnds.readable_of_status (show (Llama2c.pipeFile id f.status).status = f.status from rfl) access)
  exact ⟨same ▸ key,f,atFile,access⟩

/-- Only the queue between observed reads and the parent's pre-wait turns remain
to be supplied for the successful read transport. -/
theorem sinkReadAttempts_of_history (suffix : OutputUnreadSuffix) (frames : OutputBeforeWait) :
    SinkReadAttempts := sinkReadAttempts_of outputReadDescription suffix outputReadCopy frames

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts

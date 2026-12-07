import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingReader
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingLive

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Pid1OpenSites.Launch Pid1FdSources.PipeLifetime

/-- A parent close cannot name the reader held throughout the fork suffix. If
it names that pipe, its slot has the other access mode installed by pipe2. -/
theorem interleavingClose_of (pipes : ParentCloseSite) {h w e i q c n id bs run r}
    (input : OutputInput h w e i q c n id bs) (proj : childProjection (history h) q = some run)
    (old : AttemptDrain (history h) q run r) {z} (turn : beforeChild (history h) q run.tid z)
    {close file} (seen : z.call = some close) (pid : close.tid = pid1) (nr : close.nr = 3)
    (atF : z.callFile close = some file) :
    (∃ p, file.target = .pipe p) ∧ callFileId z close ≠ some r ∧ (file.target = .pipe run.sink → file.Writable) := by
  obtain ⟨fd,«slots»⟩ := interleavingReaderSlot input proj old
  obtain ⟨readSlot,noClose⟩ := «slots» z turn
  obtain ⟨_,_,_,_,before,out,t,has⟩ := interleavingLive input.invariant input.cs.active (projectionTid proj) turn
  have site := ChildReadEnds.liveChild_header ChildReadEnds.ForkSlot.cleanupNonzeroBranch before before.sourceFacts out has
  obtain ⟨owner,num,args,val⟩ := close
  dsimp only at pid nr
  subst owner num
  let c : Call := ⟨pid1,3,args,val⟩
  change z.call = some c at seen
  change z.callFile c = some file at atF
  cases dec : z.decision with
  | reply a =>
    obtain ⟨ref,pending,number,regs,_⟩ := Contracts.Attempt.call_reply dec seen
    change z.before.external.pendingSyscall? pid1 = some ref at pending
    have three : Engine.syscallNumber ref.entry.context = 3 := BitVec.eq_of_toNat_eq number.symm
    obtain ⟨found,ph,_⟩ := Contracts.Attempt.ref_task ref
    have desc : descriptorFile? z.before pid1 (args.arg1.setWidth 32).toNat = some file := by
      simpa only [Edge.callFile,dec,c] using atF
    have pipe := pipes before ⟨site.1,found,.inl ph,number.symm⟩
      (by intro prep; exact (by decide : (0x4037a5 : BitVec 64) ≠ 0x400eb5) (Option.some.inj (site.2.symm.trans prep)))
      file (by simpa only [savedFile,ph,← regs,c] using desc)
    obtain ⟨p,tgt⟩ := pipe
    obtain ⟨key,slot⟩ := slotOfFile desc tgt rfl
    have distinct : (args.arg1.setWidth 32).toNat ≠ fd :=
      fun eq => noClose ⟨a,ref,dec,pending,three,by simpa only [←regs,c] using eq⟩
    have writer (sink : file.target = .pipe run.sink) : file.status = 1 := by
      have same := OpenTarget.pipe.inj (tgt.symm.trans sink)
      have atSink : PipeSlot z.before _ key run.sink file.status := same ▸ slot
      exact (slotModes before atSink).resolve_left (fun zero =>
        distinct (uniqueReaderNumber before (zero ▸ atSink) readSlot))
    refine ⟨⟨p,tgt⟩,?_,?_⟩
    · intro eq
      change callFileId z c = some r at eq
      have same := Option.some.inj (slot.key.symm.trans (by simpa only [callFileId,dec,c] using eq))
      obtain ⟨reader,_,lookup,target,zero⟩ := readSlot.resolve
      obtain ⟨f,atCurrent,atKey,_,_⟩ := slot.resolve
      cases Option.some.inj (desc.symm.trans atCurrent)
      cases Option.some.inj ((same ▸ atKey).symm.trans lookup)
      have one := writer target
      rw [zero] at one; contradiction
    · intro sink
      simp [OpenFile.Writable,OpenFile.hasFlag,writer sink] <;> decide
  | resume who a =>
    obtain ⟨whoEq,task,en,wait,found,ph,number,_⟩ := Contracts.Attempt.call_resume dec seen
    change pid1 = who at whoEq
    subst who
    exact ((Pid1FdSources.fdCallsAt before before.sourceFacts).notBlocked _ _ _ found ph (by rw [←number]; exact (by decide : 3 ∈ [2,3,41,293]))).elim
  | _ => simp [Edge.call,dec] at seen

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts

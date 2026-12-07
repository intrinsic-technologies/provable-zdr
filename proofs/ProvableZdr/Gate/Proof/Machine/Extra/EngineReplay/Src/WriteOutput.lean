import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteExecute
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- A completed early write leaves the two source queues intact. -/
private theorem earlyOutput {run : ChildRun} {j s jt st e answers finish next events call value}
    (site : ChildSyscallSite run j s jt st e) (layout : SinkLayoutAgree run j s)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (left : EarlyWrite (Engine.syscallArguments e.context) call
      (descriptorFile? j run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat) value)
    (right : EarlyWrite (Engine.syscallArguments e.context) call
      (descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat) value)
    (joint : Engine.step P j (.reply answers) = .next finish events)
    (solo : Engine.step P s (.reply answers) = .next next events) : SinkLayoutAgree run finish next := by
  obtain ⟨_,_,_,ja,sb,_⟩ := site.related.ext.pages
  have le := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteEarly
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.earlyExecute) site.joint site.related.ext.extra.jointFds
    (Option.isSome_of_eq_some ja) left answers
  have re := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteEarly
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.earlyExecute) site.solo site.related.ext.extra.soloFds
    (Option.isSome_of_eq_some sb) right answers
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  obtain ⟨res,ran,guard⟩ := je.accepted joint
  rw [number,le] at ran
  split at ran
  next empty =>
    cases Except.ok.inj ran
    have sink := site.related.ext.sink
    obtain ⟨_,other,_,_,_,_,hj,hs⟩ := pair_returned_call site.joint site.solo
      (by simpa only [number,ite_eq_left empty] using le) guard (by simpa only [number,ite_eq_left empty] using re)
      (areasKept_of_memory rfl rfl) rfl rfl rfl rfl sink sink joint
    cases (Step.Result.next.inj (other.symm.trans solo)).1
    rw [hj,hs]
    exact fun _ _ _ => layout jt site.joint.found (by simp [Task.exitWork,site.joint.phase])
  next => contradiction

private theorem sinkFd {k : KernelState} {raw : RawArguments} {tid t e f id}
    (pending : StartupCall.Pending k tid t e) (space : k.external.currentSpace?.isSome = true)
    (found : descriptorFile? k tid (raw.arg1.setWidth 32).toNat = some f)
    (writable : f.Writable) (target : f.target = .pipe id) :
    ∃ x : SinkWriteFile k.external raw id, x.desc.openFile = f := by
  obtain ⟨sp,atSp⟩ := Option.isSome_iff_exists.mp space
  simp only [descriptorFile?,pending.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tr,entry,slot,opened⟩ := found
  exact ⟨⟨table,sp,⟨_,entry,f,slot,opened⟩,by simp [KernelData.currentFileTable?,KernelData.currentTask?,
    pending.current,pending.found,tr],atSp,rfl,writable,target⟩,rfl⟩

/-- Both file lookups are classified by H0 and the stdout descriptor lifetime.
The status flags, writev bound and scalar access-range cases come from the syscall site. -/
theorem writeOutputAt {run : ChildRun} {j s jt st e answers finish next events past}
    (source : NextSource run past j s) (site : ChildSyscallSite run j s jt st e) (call : WriteCall)
    (nr : (Engine.syscallNumber e.context).toNat = call.number.toNat)
    {jf sf : OpenFile}
    (jl : descriptorFile? j run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some jf)
    (sl : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some sf)
    (targetJ : jf.target = .pipe run.sink) (targetS : sf.target = .pipe soloPorts.sink)
    (joint : Engine.step P j (.reply answers) = .next finish events)
    (out : ReplyOutcome run j s finish next answers events) : SinkLayoutAgree run finish next := by
  have number := (privconst% ProvableZdr.Gate.TraceProofs.ChildReplyHandlers ProvableZdr.Gate.FrameProofs.number_mask)
    (m := call.number) rfl nr
  have status : jf.status = sf.status := by
    simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff] at jl sl
    obtain ⟨ja,jtbl,je,jrow,jfile⟩ := jl
    obtain ⟨sb,stbl,se,srow,sfile⟩ := sl
    exact (site.files.agree site.joint.found site.solo.found jtbl stbl jrow srow jfile sfile).2
  have wr : jf.Writable ↔ sf.Writable := by simp only [OpenFile.Writable,OpenFile.hasFlag,status]
  by_cases write : jf.Writable
  · obtain ⟨_,_,_,ja,sb,_⟩ := site.related.ext.pages
    obtain ⟨a,fa⟩ := sinkFd site.joint (Option.isSome_of_eq_some ja) jl write targetJ
    obtain ⟨b,fb⟩ := sinkFd site.solo (Option.isSome_of_eq_some sb) sl (wr.mp write) targetS
    by_cases range : call = .scalar → AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
        (Engine.syscallArguments e.context).arg3.toNat = true
    · apply WriteCopy.acceptedWriteOutput site call number a b source.output
        (by simp only [fa,fb,OpenFile.hasFlag,status]) range _ joint out.solo
      rintro rfl
      have args := site.call.args
      rw [nr] at args
      change (_ && decide ((Engine.syscallArguments e.context).arg3.toNat ≤ 2)) = true at args
      rw [BitVec.toNat_setWidth]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp args).2) (by decide))
    · obtain ⟨rfl,bad⟩ := Classical.not_imp.mp range
      apply earlyOutput (value := Errno.EFAULT.result) site source.output number _ _ joint out.solo
      · rw [jl]; exact .badRange targetJ write (Bool.eq_false_iff.mpr bad)
      · rw [sl]; exact .badRange targetS (wr.mp write) (Bool.eq_false_iff.mpr bad)
  · apply earlyOutput (value := Errno.EBADF.result) site source.output number _ _ joint out.solo
    · rw [jl]; exact .readonly _ _ (by simp [OpenFile.writable?,write])
    · rw [sl]; exact .readonly _ _ (by simp [OpenFile.writable?,mt wr.mpr write])

/-- A comparison of the selected descriptor, including absence, suffices for both calls.
The reachable solo file policy also covers a read-only model or tokenizer description. -/
theorem writeOutputOfTarget {run : ChildRun} {j s jt st e answers finish next events past loaded}
    (source : NextSource run past j s) (site : ChildSyscallSite run j s jt st e) (call : WriteCall)
    (nr : (Engine.syscallNumber e.context).toNat = call.number.toNat)
    (hist : AdmittedEdges loaded past s) (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (translate : OpenTarget → OpenTarget) (sink : translate (.pipe soloPorts.sink) = .pipe run.sink)
    (target : (descriptorFile? j run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat).map OpenFile.target =
      (descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat).map (fun f => translate f.target))
    (joint : Engine.step P j (.reply answers) = .next finish events)
    (out : ReplyOutcome run j s finish next answers events) : SinkLayoutAgree run finish next := by
  let fd := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
  change (descriptorFile? j run.tid fd).map _ = (descriptorFile? s run.tid fd).map _ at target
  have number := (privconst% ProvableZdr.Gate.TraceProofs.ChildReplyHandlers ProvableZdr.Gate.FrameProofs.number_mask)
    (m := call.number) rfl nr
  cases sl : descriptorFile? s run.tid fd with
  | none =>
    rw [sl,Option.map_none] at target
    have jl := Option.map_eq_none_iff.mp target
    apply earlyOutput (value := Errno.EBADF.result) site source.output number _ _ joint out.solo
    · rw [show descriptorFile? j run.tid fd = none from jl]; exact .missing _
    · rw [sl]; exact .missing _
  | some sf =>
    rw [sl,Option.map_some] at target
    obtain ⟨jf,jl,eq⟩ := Option.map_eq_some_iff.mp target
    have live := source.live jt site.joint.found (by simp [Task.exitWork,site.joint.phase])
    have atSolo := (extend_solo_prefix hist live []).1
    simp only [List.append_nil,Ladder.trace] at atSolo
    have now := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision))
    rw [atSolo] at now
    rcases now.opened fd sf sl with ⟨zero,_⟩ | ⟨_,pipe⟩ | ⟨_,readOnly⟩
    · have args := site.call.args
      rw [nr] at args
      have allowed : Llama2c.fdIn (Engine.syscallArguments e.context).arg1 [1,2] = true := by
        cases call
        · exact args
        · exact (Bool.and_eq_true_iff.mp args).1
      have stdio : (Engine.syscallArguments e.context).arg1 = 1 ∨ (Engine.syscallArguments e.context).arg1 = 2 := by
        simpa [Llama2c.fdIn] using allowed
      rcases stdio with one | two
      · simp [fd,one] at zero
      · simp [fd,two] at zero
    · exact writeOutputAt source site call nr jl sl (by simpa only [pipe,sink] using eq) pipe joint out
    · have status : jf.status = sf.status := by
        simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,
          Option.bind_eq_some_iff] at jl sl
        obtain ⟨ja,jtbl,je,jrow,jfile⟩ := jl
        obtain ⟨sb,stbl,se,srow,sfile⟩ := sl
        exact (site.files.agree site.joint.found site.solo.found jtbl stbl jrow srow jfile sfile).2
      apply earlyOutput (value := Errno.EBADF.result) site source.output number _ _ joint out.solo
      · rw [jl]; exact .readonly _ _ (by simp [OpenFile.writable?,OpenFile.Writable,status,readOnly])
      · rw [sl]; exact .readonly _ _ (by simp [OpenFile.writable?,OpenFile.Writable,readOnly])

/-- The already recorded pending site and its descriptor comparison are the recorded site's inputs to the `write` handler. -/
def WriteOutputSites : Prop :=
  ∀ {h j w i q run joint b req weights loaded past s t e}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid → runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.current = some run.tid → j.external.task? run.tid = some t → t.phase = .syscall e →
    ((Engine.syscallNumber e.context).toNat = Llama2c.SYS_write ∨
      (Engine.syscallNumber e.context).toNat = Llama2c.SYS_writev) →
    ∃ st, ChildSyscallSite run j s t st e ∧ ∃ translate : OpenTarget → OpenTarget,
      translate (.pipe soloPorts.sink) = .pipe run.sink ∧
      (descriptorFile? j run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat).map OpenFile.target =
      (descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat).map (fun f => translate f.target)

theorem writeOutputOfSites (safe : Llama2c.PrefixConfined engineElf) (sites : WriteOutputSites) : WriteOutputSrc := by
  intro h j w answers finish events i q run joint b req weights loaded past s t e next inv src rec cur launch
    pre source current found phase number _ step out
  obtain ⟨st,site,translate,sink,targets⟩ := sites inv src rec cur launch pre source current found phase number
  rcases number with scalar | vector
  · exact writeOutputOfTarget source site .scalar scalar pre.history.admitted (safe _ _ _ _ _ _ _ _ launch.2.1)
      translate sink targets step out
  · exact writeOutputOfTarget source site .vector vector pre.history.admitted (safe _ _ _ _ _ _ _ _ launch.2.1)
      translate sink targets step out

/-- The reached-site constructor supplies the exact descriptor comparison used by the `write` handler. -/
theorem writeOutputOfH0 (safe : Llama2c.PrefixConfined engineElf)
    (h0 : ∀ {run loaded j s t e}, RecordedReplySource run loaded j s →
      j.external.current = some run.tid → j.external.task? run.tid = some t → t.phase = .syscall e →
      ∃ st, ChildSyscallSiteSrc run loaded j s t st e) : WriteOutputSrc := by
  apply writeOutputOfSites safe
  intro h j w i q run joint b req weights loaded past s t e inv src rec cur launch pre source current found phase number
  obtain ⟨st,site⟩ := h0 ⟨h,w,i,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩ current found phase
  let fd := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
  have args := site.call.args
  have allowed : Llama2c.fdIn (Engine.syscallArguments e.context).arg1 [1,2] = true := by
    rcases number with scalar | vector
    · rw [scalar] at args; exact args
    · rw [vector] at args; exact (Bool.and_eq_true_iff.mp args).1
  have which : (Engine.syscallArguments e.context).arg1 = 1 ∨ (Engine.syscallArguments e.context).arg1 = 2 := by
    simpa [Llama2c.fdIn] using allowed
  refine ⟨st,site.toChildSyscallSite,jointTarget run,?_,site.targets fd ?_⟩
  · simp [jointTarget,soloPorts]
  · rcases which with one | two
    · simp [fd,one]
    · simp [fd,two]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

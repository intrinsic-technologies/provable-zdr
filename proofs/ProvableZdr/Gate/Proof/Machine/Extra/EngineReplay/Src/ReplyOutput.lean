import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkRowFrame
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Path
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.WiredSrc

/-! # The stdout pipe row across a reply that is not an output call

`NextSource.output` relates the joint and the standalone stdout pipe: equal queue layout and a
reader on each side. A paired reply to `read`, `open`, `close`, `lseek`, `mmap`, `mprotect`,
`munmap`, `brk`, `ioctl`, `readv`, `arch_prctl` or `set_tid_address` leaves each kernel's row as
it was, so the relation carries over.

The frame is one statement about one kernel (`sinkRowFrame`), used on both. Its inputs are the
pending-call facts of the H0 site and two descriptor facts (`SinkCallSite`), supplied here on the
joint kernel from the machine invariant and on the standalone kernel from the prefix theorem. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- The joint launch gives the engine distinct input and stdout pipes: its descriptor 1 is a
write end of the stdout pipe, and the input pipe has no writer. -/
theorem sourceNeSink {b req weights} {run : ChildRun} {loaded joint}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint) :
    run.source ≠ run.sink := by
  have start := launch.2.2
  simp only [started] at start
  obtain ⟨start,_,_,_,_,_,out,_,quiet,_⟩ := start
  intro same
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at out
  obtain ⟨_,_,_,_,entry,_,opened⟩ := out
  rw [same,KernelData.pipeHasWriter,List.any_eq_false] at quiet
  have bad := quiet (entry.openFileId,Llama2c.pipeFile run.sink 1)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr opened)
  have writable : (Llama2c.pipeFile run.sink 1).Writable := by
    simp only [OpenFile.Writable,OpenFile.hasFlag,Llama2c.pipeFile]; decide
  simp [Llama2c.pipeFile,OpenTarget.testPipe] at bad
  exact decide_eq_false_iff_not.mp bad writable

/-- The standalone half of an H0 site, from the prefix theorem's descriptor census. -/
theorem soloSinkSite {run : ChildRun} {loaded j s jt st e past}
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (history : AdmittedEdges loaded past s)
    (prior : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none) :
    SinkCallSite s run.tid st e soloPorts.sink := by
  have cut := (extend_solo_prefix history prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  refine ⟨site.solo,site.call,fun fd f seen => ?_,fun fd mem f seen eq => ?_⟩
  · rcases opened _ _ seen with ⟨_,pipe⟩ | ⟨_,pipe⟩ | ⟨file | file,_⟩
    all_goals first | exact .inl ⟨_,pipe⟩ | exact .inr ⟨_,file⟩
  · rcases opened _ _ seen with ⟨_,pipe⟩ | ⟨out,_⟩ | ⟨file | file,_⟩
    · exact absurd (OpenTarget.pipe.inj (pipe.symm.trans eq)) (by decide)
    · rcases out with rfl | rfl <;> simp at mem
    · rw [file] at eq; cases eq
    · rw [file] at eq; cases eq

/-- The joint half of an H0 site: the machine invariant classifies the engine's descriptors, and
descriptor 0 names the input pipe, which is not the stdout pipe. -/
theorem jointSinkSite {h j w i q run joint b req weights loaded s jt st e past}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (history : AdmittedEdges loaded past s)
    (prior : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none) :
    SinkCallSite j run.tid jt e run.sink := by
  have other : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg Tid.val eq)
  have live : jt.exitWork = none := by simp [Task.exitWork,site.joint.phase]
  have image := currentImageFromSource (sourceImageFrameOf execPathSrc) inv src rec cur
    site.joint.found live
  have files := fun fd f => src.machine.childFds.engine run.tid fd f other image
  have cut := (extend_solo_prefix history prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  refine ⟨site.joint,site.call,fun fd f seen => ?_,fun fd mem f seen eq => ?_⟩
  · rcases files fd f seen with stdio | ⟨_,file | file,_⟩
    · exact .inl stdio.pipe
    · exact .inr ⟨_,file⟩
    · exact .inr ⟨_,file⟩
  · rcases files fd f seen with (⟨zero,_,_⟩ | ⟨out,_,_⟩) | ⟨_,file | file,_⟩
    · subst zero
      have paired := site.targets 0 (by simp)
      rw [seen,Option.map_some] at paired
      obtain ⟨sf,solo,target⟩ := Option.map_eq_some_iff.mp paired.symm
      rcases opened _ _ solo with ⟨_,pipe⟩ | ⟨bad,_⟩ | ⟨file | file,_⟩
      · rw [pipe] at target
        have input : f.target = .pipe run.source := by rw [← target]; simp [jointTarget]
        exact sourceNeSink launch rec.started (OpenTarget.pipe.inj (input.symm.trans eq))
      · simp at bad
      · rw [file] at target; rw [← target] at eq; simp [jointTarget] at eq
      · rw [file] at target; rw [← target] at eq; simp [jointTarget] at eq
    · rcases out with rfl | rfl <;> simp at mem
    · rw [file] at eq; cases eq
    · rw [file] at eq; cases eq

/-- The stdout pipe relation across a paired reply that is not an output call, from the H0
site. -/
theorem replyOutputKeptOfH0 (safe : Llama2c.PrefixConfined engineElf)
    (h0 : ∀ {run loaded j s t e}, RecordedReplySource run loaded j s →
      j.external.current = some run.tid → j.external.task? run.tid = some t → t.phase = .syscall e →
      ∃ st, ChildSyscallSiteSrc run loaded j s t st e) : ReplyOutputKeptSrc := by
  intro h j w answers finish events i q run joint b req weights loaded past s t saved next
    inv src rec cur launch pre source current found phase scalar vector leave _ step out _ _ _
  obtain ⟨st,site⟩ := h0 ⟨h,w,i,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩
    current found phase
  have live : t.exitWork = none := by simp [Task.exitWork,phase]
  obtain ⟨p,r,jp,sp,chunks,cache,jr,sr⟩ := source.output t found live
  have prefixSafe := safe _ _ _ _ _ _ _ _ launch.2.1
  have prior := source.live t found live
  have J := sinkRowFrame
    (jointSinkSite inv src rec cur launch site prefixSafe pre.history.admitted prior)
    scalar vector leave ⟨jp,jr⟩ step
  have S := sinkRowFrame (soloSinkSite site prefixSafe pre.history.admitted prior)
    scalar vector leave ⟨sp,sr⟩ out.solo
  exact ⟨p,r,J.1,S.1,chunks,cache,J.2,S.2⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

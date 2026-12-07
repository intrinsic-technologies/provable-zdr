import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteTransfer

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.EngineProjection LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem mappedAllocated {sp : AddressSpace} {store : BackingStore} (pages : PtesAllocated sp store) :
    MappedPagesAllocated sp store := by
  intro v m id mapped backed
  simp only [AddressSpace.mapping?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at mapped
  obtain ⟨pte,atPage,⟨⟨off,region⟩,_,rfl⟩⟩ := mapped
  exact decide_eq_true (pages v pte id atPage backed)

private theorem sourcePair {run : ChildRun} {j s jt st e} (site : ChildSyscallSite run j s jt st e) :
    Nonempty (PipePass.SourcePair j.external s.external) := by
  obtain ⟨a,b,rho,ja,sb,related⟩ := site.related.ext.pages
  have jspace : j.external.space? jt.space = some a := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,site.joint.current,site.joint.found] using ja
  have sspace : s.external.space? st.space = some b := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,site.solo.current,site.solo.found] using sb
  have alloc := site.related.ext.extra.repair.selected jt st a b site.joint.found site.solo.found jspace sspace
  exact ⟨.ofChildSpace related (mappedAllocated alloc.2.1) (mappedAllocated alloc.2.2.1) ja sb⟩

private theorem flags {run : ChildRun} {j s jt st e fd ja sb}
    (site : ChildSyscallSite run j s jt st e)
    (a : DescriptorContext j.external ja) (b : DescriptorContext s.external sb)
    (jtbl : j.external.currentFileTable? = some ja) (stbl : s.external.currentFileTable? = some sb)
    (jfd : fd = a.descriptor) (sfd : fd = b.descriptor) :
    a.openFile.hasFlag OpenFlags.O_NONBLOCK = b.openFile.hasFlag OpenFlags.O_NONBLOCK := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,site.joint.current,site.joint.found,
    Option.bind_some] at jtbl
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,site.solo.current,site.solo.found,
    Option.bind_some] at stbl
  have h := (site.files.agree site.joint.found site.solo.found jtbl stbl
    (jfd ▸ a.descriptorPresent) (sfd ▸ b.descriptorPresent) a.openFilePresent b.openFilePresent).2
  simp only [OpenFile.hasFlag,h]

/-- Early returns, a writable pipe with paired copy checks, or an already reflected wait. -/
inductive WriteReplyCase (run : ChildRun) (j s : KernelState) (e : SyscallEntry)
    (answers : List Answer) (finish : KernelState) (events : List Event) : WriteCall → Prop where
  | early {call value} (joint : EarlyWrite (Engine.syscallArguments e.context) call
        (descriptorFile? j run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat) value)
      (solo : EarlyWrite (Engine.syscallArguments e.context) call
        (descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat) value) :
      WriteReplyCase run j s e answers finish events call
  | pipe {call} (a : SinkWriteFile j.external (Engine.syscallArguments e.context) run.sink)
      (b : SinkWriteFile s.external (Engine.syscallArguments e.context) soloPorts.sink)
      (access : CheckedWrite j.external s.external (Engine.syscallArguments e.context) call) :
      WriteReplyCase run j s e answers finish events call
  | waiting {call next t} (step : Engine.step P s (.reply answers) = .next next events)
      (joint : finish.external.task? run.tid = some t) (held : ChildWaiting t.phase e)
      (waits : ∀ task entry, finish.external.task? run.tid = some task → ChildWaiting task.phase entry →
        ∃ st, next.external.task? run.tid = some st ∧ ChildWaiting st.phase entry) :
      WriteReplyCase run j s e answers finish events call

/-- The `write` handler at a classified site, with the proposed reached-state output fact. -/
theorem writeReplyWithOutputAt {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events call}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (pastRun : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e) (output : SinkLayoutAgree run j s)
    (nr : (Engine.syscallNumber e.context).toNat = call.number.toNat)
    (cases : WriteReplyCase run j s e answers finish events call)
    (actual : Engine.step P j (.reply answers) = .next finish events) : WriteReplyWithOutput run j s finish answers events := by
  have number := (privconst% ProvableZdr.Gate.TraceProofs.ChildReplyHandlers ProvableZdr.Gate.FrameProofs.number_mask)
    (m := call.number) rfl nr
  cases cases with
  | early jrow srow =>
    apply earlyWritePairWith launch ready pastRun live site number jrow srow (SinkLayoutAgree run) _ actual
    obtain ⟨p,q,pj,qs,bufs,cache,jr,sr⟩ := output jt site.joint.found (by simp [Task.exitWork,site.joint.phase])
    exact fun _ _ _ => ⟨p,q,pj,qs,bufs,cache,jr,sr⟩
  | pipe a b access =>
    obtain ⟨src⟩ := sourcePair site
    apply checkedWriteReply launch ready safe pastRun live site number output src a b
      (flags site a.desc b.desc a.selectedTable b.selectedTable a.number b.number) access _ actual
    rintro rfl
    have args := site.call.args
    rw [nr] at args
    change (_ && decide ((Engine.syscallArguments e.context).arg3.toNat ≤ 2)) = true at args
    rw [BitVec.toNat_setWidth]
    exact Nat.le_trans (Nat.mod_le _ _)
      (Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp args).2) (by decide))
  | waiting step row held waits => exact (noJointWriteWait safe pastRun live step waits row held).elim

theorem writeReplyAt {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events call}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (pastRun : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e) (output : SinkLayoutAgree run j s)
    (nr : (Engine.syscallNumber e.context).toNat = call.number.toNat)
    (cases : WriteReplyCase run j s e answers finish events call)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  exact (writeReplyWithOutputAt launch ready safe pastRun live site output nr cases actual).pair

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

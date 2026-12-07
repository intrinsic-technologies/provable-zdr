import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnEvent
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

inductive WriteCall where
  | scalar | vector

def WriteCall.number : WriteCall → BitVec 64
  | .scalar => Write.number
  | .vector => Writev.number

def WriteCall.body (call : WriteCall) (raw : RawArguments) : SysM Outcome :=
  match call with
  | .scalar => Write.execute (Write.Arguments.decode raw)
  | .vector => Writev.execute (Writev.Arguments.decode raw)

/-- Returns decided before the pipe's reader, buffers or page cache are consulted. -/
inductive EarlyWrite (raw : RawArguments) : WriteCall → Option OpenFile → BitVec 64 → Prop where
  | missing (call) : EarlyWrite raw call none Errno.EBADF.result
  | readonly (call f) (ro : f.writable? = none) : EarlyWrite raw call (some f) Errno.EBADF.result
  | badRange {f id} (pipe : f.target = .pipe id) (wr : f.Writable)
      (bad : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = false) :
      EarlyWrite raw .scalar (some f) Errno.EFAULT.result
  | zero {f id} (pipe : f.target = .pipe id) (wr : f.Writable)
      (range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true) (empty : raw.arg3 = 0) :
      EarlyWrite raw .scalar (some f) 0
  | noIovecs {f id} (pipe : f.target = .pipe id) (wr : f.Writable) (empty : raw.arg3.setWidth 32 = 0) :
      EarlyWrite raw .vector (some f) 0

private theorem earlyBody {k : KernelData} {tab : FileTable} {sp : AddressSpace} {raw : RawArguments}
    (ctx : Context) (kernel : ctx.kernel = k) (files : k.currentFileTable? = some tab)
    (mapped : k.currentSpace? = some sp) {d : Option (DescriptorContext k tab)}
    (lookup : (descriptorContext? k tab (raw.arg1.setWidth 32).toNat).run ctx = .ok (d,ctx))
    (fd : ∀ x, d = some x → x.descriptor = (raw.arg1.setWidth 32).toNat)
    {call value} (early : EarlyWrite raw call (d.map (·.openFile)) value) :
    (call.body raw).run ctx = .ok (.returns value,ctx) := by
  subst k
  cases d with
  | none =>
    cases early with
    | missing call =>
      cases call <;> simp only [WriteCall.body, Write.execute, Writev.execute, Write.Arguments.decode,
        Writev.Arguments.decode, getFileTable, getAddressSpace, StateT.run_bind, StateT.run_get,
        pure_bind, files, mapped, StateT.run_pure, lookup] <;> rfl
  | some d =>
    obtain number := (fd d rfl).symm
    change EarlyWrite raw call (some d.openFile) value at early
    cases early with
    | readonly call _ ro =>
      cases call <;> simp only [WriteCall.body, Write.execute, Writev.execute, Write.Arguments.decode,
        Writev.Arguments.decode, getFileTable, getAddressSpace, StateT.run_bind, StateT.run_get,
        pure_bind, files, mapped, StateT.run_pure, lookup, PipePass.ok_bind, checkWrite, checkWriteVector,
        ro] <;> rfl
    | badRange pipe wr bad =>
      simp only [WriteCall.body, Write.execute, Write.Arguments.decode, getFileTable, getAddressSpace,
        StateT.run_bind, StateT.run_get, pure_bind, files, mapped, StateT.run_pure, lookup, PipePass.ok_bind]
      simp [checkWrite, OpenFile.writable?, wr, transferSupport, pipe, bad]
      rfl
    | zero pipe wr range empty =>
      rw [WriteCall.body, write_pipe ctx d _ number files mapped pipe wr range, PipePass.write_eq]
      simp [Write.Arguments.decode, empty]
      rfl
    | noIovecs pipe wr empty =>
      rw [WriteCall.body, LinuxUserProofs.EngineProjection.PipeVector.writev_pipe ctx d _ number files mapped pipe wr,
        PipePass.vector_eq]
      simp [Writev.Arguments.decode, empty, importUserIovecs]
      rfl

private theorem earlyExecute {k : KernelState} {t tid e raw call value}
    (pending : StartupCall.Pending k tid t e) (rows : ChildFdRows tid k.external)
    (mapped : k.external.currentSpace?.isSome = true)
    (early : EarlyWrite raw call (descriptorFile? k tid (raw.arg1.setWidth 32).toNat) value)
    (answers : List Answer) :
    Syscalls.execute k.external call.number raw answers profileCpu =
      if answers = [] then .ok ⟨.returns value,k.external,[]⟩ else .error (.input .extra) := by
  obtain ⟨_, tab, found, atTab, _⟩ := rows
  cases Option.some.inj (pending.found.symm.trans found)
  have files : k.external.currentFileTable? = some tab := by
    simp [KernelData.currentFileTable?, KernelData.currentTask?, pending.current, pending.found, atTab]
  obtain ⟨sp, atSpace⟩ := Option.isSome_iff_exists.mp mapped
  let ctx : Context := ⟨k.external, answers, [], none, profileCpu⟩
  let checking := {ctx with failedGrowths := some []}
  let fd := (raw.arg1.setWidth 32).toNat
  change EarlyWrite raw call (descriptorFile? k tid fd) value at early
  have checked : (call.body raw).run checking = .ok (.returns value,checking) := by
    cases slot : tab.descriptors.get? fd with
    | none =>
      apply earlyBody (raw := raw) (call := call) (value := value) checking rfl files atSpace (descriptorContext_run_none _ _ _ _ slot) (by simp)
      simpa only [descriptorFile?, pending.found, Option.bind_eq_bind, Option.bind_some, atTab, slot, Option.bind_none, Option.map_none] using early
    | some entry =>
      cases opened : k.external.openFiles.openFiles.get? entry.openFileId with
      | none =>
        apply earlyBody (raw := raw) (call := call) (value := value) checking rfl files atSpace (descriptorContext_run_dangling _ _ _ _ _ slot opened) (by simp)
        simpa only [descriptorFile?, pending.found, Option.bind_eq_bind, Option.bind_some, atTab, slot, opened, Option.map_some, Option.map_none] using early
      | some file =>
        apply earlyBody (raw := raw) (call := call) (value := value) checking rfl files atSpace (descriptorContext_run _ _ _ _ _ _ slot opened) (by simp [fd])
        simpa only [descriptorFile?, pending.found, Option.bind_eq_bind, Option.bind_some, atTab, slot, opened, Option.map_some, Option.map_none] using early
  have wraps : Syscalls.execute k.external call.number raw answers profileCpu =
      runOutcome k.external answers (withDriverReleaseOnReturn (growingStacks (call.body raw))) profileCpu := by
    cases call <;> rfl
  exact wraps.trans (runOutcome_release_rest _ _ answers answers _ _
    (growingStacks_run_ok _ ctx _ _ checked) pending.kvm.allKvmReferenced
    (by simp [KernelData.currentTask?, pending.current, pending.found]))

/-- The event latch from the standalone return of a call that returns on both machines. The
joint run only shows that the value is not a restart code. -/
theorem eventOfReturnedCall {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events value kj ks}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSite run j s jt st e) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (joint : Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok ⟨.returns value,kj,[]⟩)
    (solo : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok ⟨.returns value,ks,[]⟩)
    (areas : Rseq.areasKept s.external ks = true)
    (current : ks.current = s.external.current) (tasks : ks.tasks = s.external.tasks)
    (actual : Engine.step P j (.reply answers) = .next finish events) : j.Current_Event = .No_Event := by
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  have cur : ks.current = some run.tid := current.trans site.solo.current
  have found : ks.task? run.tid = some st := by simpa only [KernelData.task?,tasks] using site.solo.found
  exact eventOfReturn launch ready site hist live cur
    (engine_reply_returns _ _ _ _ _ _ _ _ _ site.solo.current site.solo.found site.solo.phase site.solo.filters
      solo rfl (accepted_return_normal je joint actual) cur found site.solo.phase site.solo.quiet site.solo.refresh
      areas)

/-- Pair the whole reply when the descriptor or the request settles both writes early.
The two descriptor identities may differ and the pipe queues may have different layouts. -/
theorem earlyWritePairWith {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events call value}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (hist : AdmittedEdges loaded past s) (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (joint : EarlyWrite (Engine.syscallArguments e.context) call
      (descriptorFile? j run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat) value)
    (solo : EarlyWrite (Engine.syscallArguments e.context) call
      (descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat) value)
    (Q : KernelState → KernelState → Prop)
    (keep : Q (replyAfter j run.tid j.external jt e value) (replyAfter s run.tid s.external st e value))
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ∃ next, Engine.step P s (.reply answers) = .next next events ∧
      SameChildStep run.tid run.sink soloPorts.sink ⟨j,.reply answers,finish,events⟩ ⟨s,.reply answers,next,events⟩ ∧
      runSem run (engineSocketView finish) next ∧ Q finish next := by
  obtain ⟨_, _, _, ja, sb, _⟩ := site.related.ext.pages
  have le := earlyExecute site.joint site.related.ext.extra.jointFds (Option.isSome_of_eq_some ja) joint answers
  have re := earlyExecute site.solo site.related.ext.extra.soloFds (Option.isSome_of_eq_some sb) solo answers
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  obtain ⟨out, ran, guard⟩ := je.accepted actual
  rw [number, le] at ran
  split at ran
  next empty =>
    obtain rfl := Except.ok.inj ran
    have sameSink := site.related.ext.sink
    have event := eventOfReturnedCall launch ready site hist live
      (by simpa only [number, ite_eq_left empty] using le) (by simpa only [number, ite_eq_left empty] using re)
      (areasKept_of_memory rfl rfl) rfl rfl actual
    obtain ⟨next, step, same, _, _, _, hj, hs⟩ := pair_returned_call site.joint site.solo
      (by simpa only [number, ite_eq_left empty] using le) guard (by simpa only [number, ite_eq_left empty] using re)
      (areasKept_of_memory rfl rfl) rfl rfl rfl rfl sameSink sameSink actual
    refine ⟨next, step, same, ?_, hj ▸ hs ▸ keep⟩
    rw [hj, hs]
    exact returned_live site.related site.related.ext site.joint.found site.solo.found event site.files
  next => contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

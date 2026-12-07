import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteChunks
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteEarly
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteReturn

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection LinuxUserProofs.EngineProjection.PipeVector

/-- A returning reply and the live output agreement needed by the next source. -/
def WriteReplyWithOutput (run : ChildRun) (j s finish : KernelState)
    (answers : List Answer) (events : List Event) : Prop :=
  ∃ next, Engine.step P s (.reply answers) = .next next events ∧
    SameChildStep run.tid run.sink soloPorts.sink ⟨j,.reply answers,finish,events⟩ ⟨s,.reply answers,next,events⟩ ∧
    runSem run (engineSocketView finish) next ∧ SinkLayoutAgree run finish next

theorem WriteReplyWithOutput.pair {run j s finish answers events} (h : WriteReplyWithOutput run j s finish answers events) :
    ReplyPair run j s finish answers events := by
  obtain ⟨next,step,same,sem,_⟩ := h
  exact ⟨next,step,same,sem⟩

private inductive WritePost (run : ChildRun) (j s : KernelState) (e : SyscallEntry) :
    Outcome → KernelData → KernelData → Prop where
  | returned (v : BitVec 64) (a b : PipeWriteChoice)
      (sink : Llama2c.pipeBytes {j with external := a.kernel j.external run.sink} run.sink =
        Llama2c.pipeBytes {s with external := b.kernel s.external soloPorts.sink} soloPorts.sink)
      (queues : WriteChunks.QueueAfter j.external s.external run.sink soloPorts.sink
        (a.kernel j.external run.sink) (b.kernel s.external soloPorts.sink)) :
      WritePost run j s e (.returns v) (a.kernel j.external run.sink) (b.kernel s.external soloPorts.sink)
  | waited (kj ks : KernelData) (st : Task) (sw : Wait) (sc : ks.current = some run.tid)
      (sf : ks.task? run.tid = some st) (sp : st.phase = .blocked e sw) : WritePost run j s e .blocked kj ks

private theorem WritePost.ofPass {run : ChildRun} {j s : KernelState} {e out kj ks}
    (pass : WriteChunks.PairedPass j.external s.external run.sink soloPorts.sink run.tid e out kj ks) :
    WritePost run j s e out kj ks := by
  have queues := pass.queues
  cases pass with
  | returned value p q bufs cache =>
    refine .returned value (some (.written p 0)) (some (.written q 0)) ?_ queues
    simp [Llama2c.pipeBytes,PipeWriteChoice.kernel,PipePass.Choice.kernel,KernelData.pipe?,
      KernelData.notifyPipeReaders,bufs]
  | waited kj ks jt st jw sw jc sc jf sf jp sp _ => exact .waited _ _ _ _ sc sf sp

private theorem blockedRest {k k' : KernelData} {answers rest cpu} (body : SysM Outcome)
    (ran : body.run ⟨k,answers,[],some [],cpu⟩ = .ok (.blocked,⟨k',rest,[],some [],cpu⟩)) :
    runOutcome k answers (withDriverReleaseOnReturn (growingStacks body)) cpu =
      if rest = [] then .ok ⟨.blocked,k',[]⟩ else .error (.input .extra) := by
  have h := growingStacks_run_ok body ⟨k,answers,[],none,cpu⟩ _ _ ran
  unfold runOutcome withDriverReleaseOnReturn
  simp only [StateT.run_bind,h,PipePass.ok_bind]
  cases rest <;> rfl

private theorem executeBody (call : WriteCall) (k raw answers cpu) :
    Syscalls.execute k call.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (growingStacks (call.body raw))) cpu := by
  cases call <;> rfl

private theorem transferReply {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    {call : WriteCall}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (layout : SinkLayoutAgree run j s) (number : e.context.get .rax &&& 0xffffffff = call.number)
    (sim : PipePass.Sim (some []) (Engine.cpuInfo P) (WritePost run j s e)
      ((call.body (Engine.syscallArguments e.context)).run ⟨j.external,answers,[],some [],Engine.cpuInfo P⟩)
      ((call.body (Engine.syscallArguments e.context)).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩) ∨
      (call.body (Engine.syscallArguments e.context)).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ =
        .error PipePass.directGap)
    (actual : Engine.step P j (.reply answers) = .next finish events) : WriteReplyWithOutput run j s finish answers events := by
  let body := call.body (Engine.syscallArguments e.context)
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  -- A solo-only `O_DIRECT` packet gap (lean-x86) would be a gap on this reply at the
  -- admitted solo prefix, which prefix safety excludes.
  replace sim := sim.resolve_right (by
    intro gapped
    have grown := growingStacks_run_error body ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ _ gapped
      (fun _ _ _ _ eq => by unfold PipePass.directGap at eq; cases eq)
    have handler : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
        answers (Engine.cpuInfo P) = .error PipePass.directGap := by
      rw [number,executeBody]
      exact runOutcome_release_error _ _ _ _ grown
    obtain ⟨ref,pending,task,entry⟩ := LinuxUserProofs.pendingSyscall?_of se.current se.found se.phase
    apply no_gap_after_prefix safe hist live (.reply answers)
      (.feature "a pipe write that queues a packet buffer (O_DIRECT)")
    simp only [Engine.step,se.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
      Engine.replySyscall,Engine.seccompVerdict,task,se.filters,entry,syscallNumber_eq,handler]
    rfl)
  obtain ⟨result,ran,guard⟩ := je.accepted actual
  have accepted := ran
  rw [number,executeBody] at accepted
  change PipePass.Sim _ _ _ (body.run _) (body.run _) at sim
  generalize hj : body.run ⟨j.external,answers,[],some [],Engine.cpuInfo P⟩ = a at sim
  generalize hs : body.run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = b at sim
  cases sim with
  | refused stop other quiet =>
    have h := growingStacks_run_error body ⟨j.external,answers,[],none,Engine.cpuInfo P⟩ stop hj quiet
    rw [runOutcome_release_error _ _ _ _ h] at accepted
    contradiction
  | both out kj ks rest post =>
    cases post with
    | returned v a b sink queues =>
      have jf := a.kept site.joint.kvm run.sink
      have sf := b.kept site.solo.kvm soloPorts.sink
      have present {k k' : KernelData} {t : Task} (cur : k.current = some run.tid) (row : k.task? run.tid = some t)
          (same : k'.current = k.current) (tasks : k'.tasks = k.tasks) : k'.currentTask?.isSome = true := by
        have row' : k'.task? run.tid = some t := by simpa only [KernelData.task?,tasks] using row
        simp [KernelData.currentTask?,same,cur,row']
      have left := runOutcome_release_rest _ _ _ rest _ v (growingStacks_run_ok body
        ⟨j.external,answers,[],none,Engine.cpuInfo P⟩ _ _ hj) jf.2.2.2.2.allKvmReferenced
        (present site.joint.current site.joint.found jf.1 jf.2.1)
      have right := runOutcome_release_rest _ _ _ rest _ v (growingStacks_run_ok body
        ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ _ _ hs) sf.2.2.2.2.allKvmReferenced
        (present site.solo.current site.solo.found sf.1 sf.2.1)
      change runOutcome _ _ (withDriverReleaseOnReturn (growingStacks body)) _ = _ at accepted
      rw [accepted] at left
      cases rest with
      | cons => contradiction
      | nil =>
        obtain rfl := Except.ok.inj left
        have event := eventOfReturnedCall launch ready site hist live ran
          (by simpa only [number,executeBody,ite_true] using right)
          (areasKept_of_memory sf.2.2.1 sf.2.2.2.1) sf.1 sf.2.1 actual
        obtain ⟨next,step,same,_,_,_,afterJ,afterS⟩ := pair_returned_call site.joint site.solo ran guard
          (by simpa only [number,executeBody,ite_true] using right)
          (areasKept_of_memory sf.2.2.1 sf.2.2.2.1) jf.1 jf.2.1 sf.1 sf.2.1 site.related.ext.sink sink actual
        refine ⟨next,step,same,?_,?_⟩
        · subst finish
          exact writeChoicesLive site event a b same afterS
        · obtain ⟨p,q,jq,sq,bufs,cache,jr,sr⟩ := queues
          obtain ⟨_,_,_,_,_,_,left,right⟩ := layout jt site.joint.found (by simp [Task.exitWork,site.joint.phase])
          subst finish
          subst next
          exact fun _ _ _ => ⟨p,q,jq,sq,bufs,cache,jr.trans left,sr.trans right⟩
    | waited kj ks t w cur row phase =>
      have left := blockedRest body hj
      have right := blockedRest body hs
      change runOutcome _ _ (withDriverReleaseOnReturn (growingStacks body)) _ = _ at accepted
      rw [accepted] at left
      cases rest with
      | cons => contradiction
      | nil =>
        exact (noSoloBlockingWrite safe hist live se
          (by simpa only [number,executeBody,ite_true] using right) cur row phase).elim

/-- Descriptor and selected memory at a successful VFS lookup for either sink write. -/
structure SinkWriteFile (k : KernelData) (raw : RawArguments) (sink : PipeId) where
  table : FileTable
  space : AddressSpace
  desc : DescriptorContext k table
  selectedTable : k.currentFileTable? = some table
  selectedSpace : k.currentSpace? = some space
  number : (raw.arg1.setWidth 32).toNat = desc.descriptor
  writable : desc.openFile.Writable
  target : desc.openFile.target = .pipe sink

/-- Only the successfully imported iterator reaches the pipe. For every such import
the supplied checks cover the pieces of that iterator in the current address space. -/
def ImportedReadable (k : KernelData) (raw : RawArguments) : Prop :=
  ∀ answers rest g cpu (iter : ImportedIovecs),
    (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run ⟨k,answers,[],g,cpu⟩ =
      .ok (.imported iter,⟨k,rest,[],g,cpu⟩) → PipePass.Readable k iter.buffers

/-- `PipePass.Sim.bind` when the continuation's solo run may alone stop at the `O_DIRECT` packet gap. -/
private theorem simBindGap {g cpu} {α β : Type} {Q : α → KernelData → KernelData → Prop}
    {R : β → KernelData → KernelData → Prop} {mj ms : SysM α} {fj fs : α → SysM β} {cj cs : Context}
    (first : PipePass.Sim g cpu Q (mj.run cj) (ms.run cs))
    (next : ∀ x kj ks rest, Q x kj ks →
      PipePass.Sim g cpu R ((fj x).run ⟨kj,rest,[],g,cpu⟩) ((fs x).run ⟨ks,rest,[],g,cpu⟩) ∨
        (fs x).run ⟨ks,rest,[],g,cpu⟩ = .error PipePass.directGap) :
    PipePass.Sim g cpu R ((mj >>= fj).run cj) ((ms >>= fs).run cs) ∨
      (ms >>= fs).run cs = .error PipePass.directGap := by
  simp only [StateT.run_bind]
  generalize mj.run cj = l at first ⊢
  generalize ms.run cs = r at first ⊢
  cases first with
  | refused stop other quiet => exact .inl (.refused stop _ quiet)
  | both x kj ks rest post => exact next x kj ks rest post

/-- A reachable scalar or vector pipe write with checked copies; neither variant bounds
the write by available capacity or compares inode metadata. -/
inductive CheckedWrite (j s : KernelData) (raw : RawArguments) : WriteCall → Prop where
  | scalar (range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
      (joint : PipePass.Readable j [⟨raw.arg2.toNat,min raw.arg3.toNat maxRwCount⟩])
      (solo : PipePass.Readable s [⟨raw.arg2.toNat,min raw.arg3.toNat maxRwCount⟩]) :
      CheckedWrite j s raw .scalar
  | vector (array : IovecArrayPair j s raw.arg2 (raw.arg3.setWidth 32).toNat)
      (joint : ImportedReadable j raw) (solo : ImportedReadable s raw) : CheckedWrite j s raw .vector

/-- Pending write/writev, including partial writes and matched blocking, with per-copy access checks. -/
theorem checkedWriteReply {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    {call : WriteCall}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (layout : SinkLayoutAgree run j s) (src : PipePass.SourcePair j.external s.external)
    (a : SinkWriteFile j.external (Engine.syscallArguments e.context) run.sink)
    (b : SinkWriteFile s.external (Engine.syscallArguments e.context) soloPorts.sink)
    (flags : a.desc.openFile.hasFlag OpenFlags.O_NONBLOCK = b.desc.openFile.hasFlag OpenFlags.O_NONBLOCK)
    (access : CheckedWrite j.external s.external (Engine.syscallArguments e.context) call)
    (small : call = .vector → ((Engine.syscallArguments e.context).arg3.setWidth 32).toNat ≤ fastIovCount)
    (actual : Engine.step P j (.reply answers) = .next finish events) : WriteReplyWithOutput run j s finish answers events := by
  apply transferReply launch ready safe hist live site layout number _ actual
  let raw := Engine.syscallArguments e.context
  let cpu := Engine.cpuInfo P
  obtain ⟨p,q,pj,qs,bufs,cache,jr,sr⟩ := layout jt site.joint.found (by simp [Task.exitWork,site.joint.phase])
  have pass (buf : List UserBuffer) (n : Nat) (ans : List Answer)
      (rj : PipePass.Readable j.external buf) (rs : PipePass.Readable s.external buf) :=
    (WriteChunks.writePass_pair (g := some []) (cpu := cpu) (fileJ := a.desc.entry.openFileId)
      (fileS := b.desc.entry.openFileId) src buf p q bufs cache n ans pj qs jr sr rj rs flags
      site.joint.current site.solo.current site.joint.found site.solo.found site.joint.phase site.solo.phase
      site.joint.quiet site.solo.quiet).imp (fun sim => sim.weaken (fun _ _ _ h => WritePost.ofPass (run := run) h)) id
  have plain (v : BitVec 64) := WritePost.returned (run := run) (j := j) (s := s) (e := e) v none none site.related.ext.sink
    ⟨p,q,pj,qs,bufs,cache,rfl,rfl⟩
  cases access with
  | scalar range rj rs =>
    rw [WriteCall.body,write_pipe ⟨j.external,answers,[],some [],cpu⟩ a.desc _ a.number a.selectedTable a.selectedSpace
        a.target a.writable range,write_pipe ⟨s.external,answers,[],some [],cpu⟩ b.desc _ b.number b.selectedTable b.selectedSpace
        b.target b.writable range,PipePass.write_eq,PipePass.write_eq]
    change PipePass.Sim _ _ _ (StateT.run (if (min raw.arg3.toNat maxRwCount == 0) = true then _ else _) _)
      (StateT.run (if (min raw.arg3.toNat maxRwCount == 0) = true then _ else _) _) ∨
      StateT.run (if (min raw.arg3.toNat maxRwCount == 0) = true then _ else _) _ = _
    cases (min raw.arg3.toNat maxRwCount == 0) with
    | true => exact .inl (.both _ _ _ _ (plain 0))
    | false => exact pass _ _ _ rj rs
  | vector array readJ readS =>
    rw [WriteCall.body,writev_pipe ⟨j.external,answers,[],some [],cpu⟩ a.desc _ a.number a.selectedTable a.selectedSpace a.target
        a.writable,
      writev_pipe ⟨s.external,answers,[],some [],cpu⟩ b.desc _ b.number b.selectedTable b.selectedSpace b.target
        b.writable, PipePass.vector_eq, PipePass.vector_eq]
    apply simBindGap (Q := fun r kj ks => kj = j.external ∧ ks = s.external ∧
      ∀ other, r = .imported other → PipePass.Readable j.external other.buffers ∧ PipePass.Readable s.external other.buffers)
    · have both := array.imported (small rfl) answers (some []) cpu
      change PipePass.Sim _ _ _
        ((importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run ⟨j.external,answers,[],some [],cpu⟩)
        ((importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run ⟨s.external,answers,[],some [],cpu⟩)
      generalize lhs : (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run ⟨j.external,answers,[],some [],cpu⟩ = x at both ⊢
      generalize rhs : (importUserIovecs raw.arg2 (raw.arg3.setWidth 32).toNat).run ⟨s.external,answers,[],some [],cpu⟩ = y at both ⊢
      cases both with
      | missing => exact .refused _ _ (fun _ _ _ _ => nofun)
      | invalid => exact .refused _ _ (fun _ _ _ _ => nofun)
      | parsed result rest =>
        refine .both _ _ _ _ ⟨rfl, rfl, ?_⟩
        rintro other rfl
        exact ⟨readJ _ _ _ _ _ lhs, readS _ _ _ _ _ rhs⟩
    · rintro result kj ks rest ⟨rfl, rfl, decoded⟩
      cases result with
      | failed error => exact .inl (.both _ _ _ _ (plain error.result))
      | empty => exact .inl (.both _ _ _ _ (plain 0))
      | imported other =>
        obtain ⟨rj,rs⟩ := decoded other rfl
        exact pass other.buffers other.request rest rj rs

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

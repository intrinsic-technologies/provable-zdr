import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteIovec

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

private def MemoryOnly (before after : KernelData) : Prop :=
  ∃ spaces backing, after = {before with spaces,backing}

private theorem MemoryOnly.grow {k0 k : KernelData} (before : MemoryOnly k0 k)
    (id start count perms kind) : MemoryOnly k0 (StackGrowth.grow k id start count perms kind) := by
  obtain ⟨spaces,back,rfl⟩ := before
  unfold StackGrowth.grow
  split <;> exact ⟨_,_,rfl⟩

private theorem allocatedAfter {k : KernelData} {id sp} (found : k.space? id = some sp)
    (alloc : PtesAllocated sp k.backing) (start count perms kind) :
    let u := StackGrowth.grow k id start count perms kind
    ∃ newSpace, u.space? id = some newSpace ∧ PtesAllocated newSpace u.backing := by
  by_cases zero : count = 0
  · subst count; exact ⟨_,found,alloc⟩
  · obtain ⟨atSpace,back⟩ :=
      (privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.growSpace)
        found start count perms kind zero
    refine ⟨_,atSpace,?_⟩
    rw [back]
    exact alloc.mapFresh start count perms kind true

private theorem mapped {sp : AddressSpace} {store : BackingStore} (h : PtesAllocated sp store) :
    MappedPagesAllocated sp store := by
  intro v m id hit page
  simp only [AddressSpace.mapping?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨pte,row,⟨⟨off,region⟩,_,rfl⟩⟩ := hit
  exact decide_eq_true (h v pte id row page)

private structure RoundMemory (j0 s0 : KernelData) (ji si : AddressSpaceId) (j s : KernelData) : Prop where
  left : MemoryOnly j0 j
  right : MemoryOnly s0 s
  memory : ∃ a b rho, j.space? ji = some a ∧ s.space? si = some b ∧
    ChildSpace rho a b j.backing s.backing ∧ PtesAllocated a j.backing ∧ PtesAllocated b s.backing

private theorem RoundMemory.install {j0 s0 j s ji si} (h : RoundMemory j0 s0 ji si j s)
    (start count : Nat) {m : AddressSpace.Mapping}
    (atTop : j.mappingAt? ji ((start+count)*BackingStore.pageSize) = some m) :
    ∃ n, s.mappingAt? si ((start+count)*BackingStore.pageSize) = some n ∧
      RoundMemory j0 s0 ji si (StackGrowth.grow j ji start count m.permissions m.kind)
        (StackGrowth.grow s si start count n.permissions n.kind) := by
  obtain ⟨a,b,rho,ja,sb,related,jalloc,salloc⟩ := h.memory
  obtain ⟨n,next,perm,kind,rho',x,y,jx,sy,now⟩ := pairedInstallation related ja sb jalloc salloc start count atTop
  obtain ⟨x',left,la⟩ := allocatedAfter ja jalloc start count m.permissions m.kind
  obtain ⟨y',right,ra⟩ := allocatedAfter sb salloc start count n.permissions n.kind
  cases Option.some.inj (jx.symm.trans left)
  cases Option.some.inj (sy.symm.trans right)
  exact ⟨n,next,h.left.grow _ _ _ _ _,h.right.grow _ _ _ _ _,x,y,rho',jx,sy,now,la,ra⟩

private def fileAfter {k raw id} (a : SinkWriteFile k raw id) (spaces backing)
    (sp : AddressSpace) (atSpace : ({k with spaces,backing} : KernelData).currentSpace? = some sp) :
    SinkWriteFile {k with spaces,backing} raw id where
  table := a.table
  space := sp
  desc := ⟨a.desc.descriptor,a.desc.entry,a.desc.openFile,a.desc.descriptorPresent,a.desc.openFilePresent⟩
  selectedTable := a.selectedTable
  selectedSpace := atSpace
  number := a.number
  writable := a.writable
  target := a.target

/-- All outcomes retain the output relation. A returning call has the facts for the driver's
release pass; a block bypasses release. -/
private inductive ExecutedPost (j s : KernelData) (jid sid : PipeId) :
    Outcome → KernelData → KernelData → Prop where
  | returned (v : BitVec 64) (kj ks) (qs : WriteChunks.QueueAfter j s jid sid kj ks)
      (jno : NoKvm kj) (sno : NoKvm ks) (jc : kj.currentTask?.isSome = true) (sc : ks.currentTask?.isSome = true)
      (jcur : kj.current = j.current) (jts : kj.tasks = j.tasks) (scur : ks.current = s.current) (sts : ks.tasks = s.tasks) :
      ExecutedPost j s jid sid (.returns v) kj ks
  | waited (kj ks) (qs : WriteChunks.QueueAfter j s jid sid kj ks) :
      ExecutedPost j s jid sid .blocked kj ks

private theorem outputBody {j0 s0 ji si j s raw jid sid tid jt st entry p q}
    (state : RoundMemory j0 s0 ji si j s) (jidSq : jt.space = ji) (sidSq : st.space = si)
    (a : SinkWriteFile j0 raw jid) (b : SinkWriteFile s0 raw sid) (call : WriteCall)
    (jc : j0.current = some tid) (sc : s0.current = some tid) (jf : j0.task? tid = some jt)
    (sf : s0.task? tid = some st) (jp : jt.phase = .syscall entry) (sp : st.phase = .syscall entry)
    (quietJ : jt.signalPending = false) (quietS : st.signalPending = false)
    (jq : j0.pipe? jid = some p) (sq : s0.pipe? sid = some q) (bufs : p.buffers = q.buffers)
    (cache : p.cachedPages = q.cachedPages) (jr : j0.pipeHasReader jid = true) (sr : s0.pipeHasReader sid = true)
    (flags : a.desc.openFile.hasFlag OpenFlags.O_NONBLOCK = b.desc.openFile.hasFlag OpenFlags.O_NONBLOCK)
    (limits : (j0.limits? jt).getD {} = (s0.limits? st).getD {}) (minimum : j0.mmapMinAddrAtLeast = s0.mmapMinAddrAtLeast)
    (gap : j0.stackGuardGap = s0.stackGuardGap) (jno : NoKvm j0) (sno : NoKvm s0)
    (range : call = .scalar → AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
    (small : call = .vector → (raw.arg3.setWidth 32).toNat ≤ fastIovCount) (answers : List Answer) (cpu : CpuInfo) :
    Step ji si cpu (fun x y kj ks => x = y ∧ ExecutedPost j0 s0 jid sid x kj ks)
      ((call.body raw).run ⟨j,answers,[],failures ji [],cpu⟩)
      ((call.body raw).run ⟨s,answers,[],failures si [],cpu⟩) := by
  subst ji; subst si
  obtain ⟨⟨jspaces,jback,rfl⟩,⟨sspaces,sback,rfl⟩,ja,sa,rho,jspace,sspace,rel,jalloc,salloc⟩ := state
  let kj : KernelData := {j0 with spaces := jspaces,backing := jback}
  let ks : KernelData := {s0 with spaces := sspaces,backing := sback}
  have jtask : kj.currentTask? = some jt := by change j0.currentTask? = _; simp [KernelData.currentTask?,jc,jf]
  have stask : ks.currentTask? = some st := by change s0.currentTask? = _; simp [KernelData.currentTask?,sc,sf]
  have js : kj.currentSpace? = some ja := by simpa only [KernelData.currentSpace?,jtask,Option.bind_some] using jspace
  have ss : ks.currentSpace? = some sa := by simpa only [KernelData.currentSpace?,stask,Option.bind_some] using sspace
  have lj : NoKvm kj := ⟨jno.files,jno.vms⟩
  have ls : NoKvm ks := ⟨sno.files,sno.vms⟩
  let src := PipePass.SourcePair.ofChildSpace rel (mapped jalloc) (mapped salloc) js ss
  have check : Checks kj ks jt.space st.space cpu := fun address length answers «ends» =>
    checkUserAccess_at rel jspace sspace jtask stask (mapped jalloc) (mapped salloc)
      limits minimum gap .read address length answers «ends» cpu
  have rawStep := writeBody_step call (fileAfter a jspaces jback ja js) (fileAfter b sspaces sback sa ss)
    src check p q jq sq bufs cache jr sr flags jc sc jf sf jp sp quietJ quietS range small answers []
  apply Step.mapPost rawStep
  rintro x y left right ⟨rfl,h⟩
  refine ⟨rfl,?_⟩
  cases h with
  | plain v =>
    exact .returned v kj ks ⟨p,q,jq,sq,bufs,cache,rfl,rfl⟩ lj ls
      (Option.isSome_of_eq_some jtask) (Option.isSome_of_eq_some stask) rfl rfl rfl rfl
  | pass pass =>
    have queues := pass.queues
    cases pass with
    | returned v p q bufs cache =>
      have lf := (PipePass.Choice.written p 0).kept lj jid
      have rf := (PipePass.Choice.written q 0).kept ls sid
      exact .returned _ _ _ queues lf.2.2.2.2 rf.2.2.2.2 (Option.isSome_of_eq_some jtask) (Option.isSome_of_eq_some stask) rfl rfl rfl rfl
    | waited => exact .waited _ _ queues


private theorem executeBody (call : WriteCall) (k raw answers cpu) :
    Syscalls.execute k call.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (growingStacks (call.body raw))) cpu := by
  cases call <;> rfl

private theorem blockedRest {k k' : KernelData} {answers rest cpu} (body : SysM Outcome)
    (ran : body.run ⟨k,answers,[],none,cpu⟩ = .ok (.blocked,⟨k',rest,[],none,cpu⟩)) :
    runOutcome k answers (withDriverReleaseOnReturn body) cpu =
      if rest = [] then .ok ⟨.blocked,k',[]⟩ else .error (.input .extra) := by
  simp only [runOutcome,withDriverReleaseOnReturn,StateT.run_bind,ran,PipePass.ok_bind]
  cases rest <;> rfl

/-- The two accepted syscall packets, through every actual grow/retry and the driver's
release pass, leave equal sink buffers and cached-page counts and preserve both readers. -/
theorem executeQueues {run : ChildRun} {j s jt st entry}
    (site : ChildSyscallSite run j s jt st entry) (call : WriteCall)
    (a : SinkWriteFile j.external (Engine.syscallArguments entry.context) run.sink)
    (b : SinkWriteFile s.external (Engine.syscallArguments entry.context) soloPorts.sink)
    (layout : SinkLayoutAgree run j s)
    (flags : a.desc.openFile.hasFlag OpenFlags.O_NONBLOCK = b.desc.openFile.hasFlag OpenFlags.O_NONBLOCK)
    (range : call = .scalar → AddressSpace.isUserRange (Engine.syscallArguments entry.context).arg2.toNat
      (Engine.syscallArguments entry.context).arg3.toNat = true)
    (small : call = .vector → ((Engine.syscallArguments entry.context).arg3.setWidth 32).toNat ≤ fastIovCount)
    {answers cpu jres sres}
    (joint : Syscalls.execute j.external call.number (Engine.syscallArguments entry.context) answers cpu = .ok jres)
    (solo : Syscalls.execute s.external call.number (Engine.syscallArguments entry.context) answers cpu = .ok sres) :
    jres.outcome = sres.outcome ∧ (jres.outcome = .blocked ∨ ∃ v, jres.outcome = .returns v) ∧
    jres.events = [] ∧ sres.events = [] ∧ WriteChunks.QueueAfter j.external s.external run.sink soloPorts.sink
      jres.kernel sres.kernel ∧ (∀ v, jres.outcome = .returns v →
        jres.kernel.current = j.external.current ∧ jres.kernel.tasks = j.external.tasks ∧
        sres.kernel.current = s.external.current ∧ sres.kernel.tasks = s.external.tasks) := by
  obtain ⟨x,y,rho,js,ss,rel⟩ := site.related.ext.pages
  have jspace : j.external.space? jt.space = some x := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,site.joint.current,site.joint.found] using js
  have sspace : s.external.space? st.space = some y := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,site.solo.current,site.solo.found] using ss
  have repair := site.related.ext.extra.repair
  obtain ⟨_,jalloc,salloc,limits⟩ := repair.selected _ _ _ _ site.joint.found site.solo.found jspace sspace
  have init : RoundMemory j.external s.external jt.space st.space j.external s.external :=
    ⟨⟨_,_,rfl⟩,⟨_,_,rfl⟩,x,y,rho,jspace,sspace,rel,jalloc,salloc⟩
  obtain ⟨p,q,jq,sq,bufs,cache,jr,sr⟩ := layout jt site.joint.found (by simp [Task.exitWork,site.joint.phase])
  let body := call.body (Engine.syscallArguments entry.context)
  have finished := growingStacks_pair (ji := jt.space) (si := st.space) (cpu := cpu) body body
    (RoundMemory j.external s.external jt.space st.space)
    (fun x y kj ks => x = y ∧ ExecutedPost j.external s.external run.sink soloPorts.sink x kj ks)
    (fun _ _ ans mem => outputBody mem rfl rfl a b call site.joint.current site.solo.current site.joint.found
      site.solo.found site.joint.phase site.solo.phase site.joint.quiet site.solo.quiet jq sq bufs cache jr sr flags
      limits repair.minimum repair.guardGap site.joint.kvm site.solo.kvm range small ans cpu)
    (fun _ _ start count _ _ _ mem _ found => mem.install start count found) _ _ answers init
  generalize left : (growingStacks body).run ⟨j.external,answers,[],none,cpu⟩ = l at finished
  generalize right : (growingStacks body).run ⟨s.external,answers,[],none,cpu⟩ = r at finished
  rw [executeBody] at joint solo
  change runOutcome _ _ (withDriverReleaseOnReturn (growingStacks body)) _ = _ at joint solo
  cases finished with
  | refused stop other =>
    rw [runOutcome_release_error _ _ _ _ left] at joint
    contradiction
  | soloFileEnd other =>
    rw [runOutcome_release_error _ _ _ _ right] at solo
    contradiction
  | both x y kj ks rest ok =>
    obtain ⟨rfl,post⟩ := ok
    cases post with
    | returned v kj ks qs jno sno jc sc jcur jts scur sts =>
      rw [runOutcome_release_rest _ _ _ rest _ _ left jno.allKvmReferenced jc] at joint
      rw [runOutcome_release_rest _ _ _ rest _ _ right sno.allKvmReferenced sc] at solo
      cases rest with
      | cons => contradiction
      | nil =>
        cases Except.ok.inj joint
        cases Except.ok.inj solo
        exact ⟨rfl,.inr ⟨v,rfl⟩,rfl,rfl,qs,fun _ _ => ⟨jcur,jts,scur,sts⟩⟩
    | waited kj ks qs =>
      rw [blockedRest _ left] at joint
      rw [blockedRest _ right] at solo
      cases rest with
      | cons => contradiction
      | nil =>
        cases Except.ok.inj joint
        cases Except.ok.inj solo
        exact ⟨rfl,.inl rfl,rfl,rfl,qs,fun _ h => by cases h⟩


private theorem blockTables {s u : KernelState} {tid t e answers k es}
    (site : PendingEntry s tid t e) (ran : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) = .ok ⟨.blocked,k,[]⟩)
    (step : Engine.step P s (.reply answers) = .next u es) :
    u.external.pipes = k.pipes ∧ u.external.openFiles = k.openFiles := by
  obtain ⟨ref,pending,row,entry⟩ := pendingSyscall?_of site.current site.found site.phase
  simp only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
    pending,Engine.replySyscall,Engine.seccompVerdict,row,site.filters,entry,syscallNumber_eq,ran,
    Engine.completeSyscall,Rseq.guardTransition] at step
  repeat' first | split at step | contradiction | (cases step; exact ⟨rfl,rfl⟩)

/-- The accepted pipe replies provide the canonical successor output. The copy may
successfully grow the stack several times, end early, fill the pipe or block. -/
theorem acceptedWriteOutput {run : ChildRun} {j s jt st e answers finish next events}
    (site : ChildSyscallSite run j s jt st e) (call : WriteCall)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (a : SinkWriteFile j.external (Engine.syscallArguments e.context) run.sink)
    (b : SinkWriteFile s.external (Engine.syscallArguments e.context) soloPorts.sink)
    (layout : SinkLayoutAgree run j s)
    (flags : a.desc.openFile.hasFlag OpenFlags.O_NONBLOCK = b.desc.openFile.hasFlag OpenFlags.O_NONBLOCK)
    (range : call = .scalar → AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
      (Engine.syscallArguments e.context).arg3.toNat = true)
    (small : call = .vector → ((Engine.syscallArguments e.context).arg3.setWidth 32).toNat ≤ fastIovCount)
    (joint : Engine.step P j (.reply answers) = .next finish events)
    (solo : Engine.step P s (.reply answers) = .next next events) :
    SinkLayoutAgree run finish next := by
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  obtain ⟨⟨out,kj,evj⟩,left,areaJ⟩ := je.accepted joint
  obtain ⟨⟨other,ks,evs⟩,right,areaS⟩ := se.accepted solo
  obtain ⟨rfl,kind,rfl,rfl,qs,returned⟩ := executeQueues site call a b layout flags range small
    (by simpa only [← number] using left) (by simpa only [← number] using right)
  obtain ⟨p,q,jq,sq,bufs,cache,jr,sr⟩ := qs
  obtain ⟨_,_,_,_,_,_,beforeJ,beforeS⟩ := layout jt site.joint.found (by simp [Task.exitWork,site.joint.phase])
  obtain blocked | ⟨v,value⟩ := kind
  · cases blocked
    obtain ⟨jp,jf⟩ := blockTables je left joint
    obtain ⟨sp,sf⟩ := blockTables se right solo
    exact fun _ _ _ => ⟨p,q,by simpa only [KernelData.pipe?,jp] using jq,by simpa only [KernelData.pipe?,sp] using sq,
      -- lean-x86: `pipeHasReader` also counts the pipe row's outside readers.
      bufs,cache,by simpa only [KernelData.pipeHasReader,KernelData.pipe?,jf,jp] using jr.trans beforeJ,
      by simpa only [KernelData.pipeHasReader,KernelData.pipe?,sf,sp] using sr.trans beforeS⟩
  · cases value
    obtain ⟨jcur,jtasks,scur,stasks⟩ := returned v rfl
    have sink : Llama2c.pipeBytes {j with external := kj} run.sink =
        Llama2c.pipeBytes {s with external := ks} soloPorts.sink := by simp [Llama2c.pipeBytes,jq,sq,bufs]
    obtain ⟨n,otherStep,_,_,_,_,hj,hs⟩ := pair_returned_call site.joint site.solo left areaJ right areaS
      jcur jtasks scur stasks site.related.ext.sink sink joint
    cases (Step.Result.next.inj (otherStep.symm.trans solo)).1
    rw [hj,hs]
    exact fun _ _ _ => ⟨p,q,jq,sq,bufs,cache,jr.trans beforeJ,sr.trans beforeS⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy

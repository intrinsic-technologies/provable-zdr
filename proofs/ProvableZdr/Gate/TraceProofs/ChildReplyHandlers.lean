import ProvableZdr.Gate.TraceProofs.ChildReplySite
import ProvableZdr.Gate.TraceProofs.StartupReply
import ProvableZdr.Gate.TraceProofs.MunmapReply
import ProvableZdr.Gate.TraceProofs.MprotectReply
import ProvableZdr.Gate.TraceProofs.RegularSeek
import ProvableZdr.Gate.TraceProofs.RegularRead
import ProvableZdr.Gate.TraceProofs.RegularReadvDispatch
import ProvableZdr.Gate.TraceProofs.RegularWriteReply
import ProvableZdr.Gate.TraceProofs.MmapReply
import ProvableZdr.Gate.TraceProofs.RegularClose
import LinuxUserProofs.VM.OpenFresh

/-! # Reply handlers that return to `childSem`'s user mode

Generic transfer of the `LiveFiles` extras through task updates that keep the address space and
the descriptor table, and the two musl startup calls (`set_tid_address`, `arch_prctl`). -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.Generated LinuxUserProofs.EngineProjection
open ProvableZdr.Gate.Proof

theorem trackedFile_setTask {tid file} {j s : KernelData} {jt st : Task} (old : TrackedFile tid file j s)
    (joint : j.task? tid = some jt) (solo : s.task? tid = some st) (u v : Task)
    (ja : u.space = jt.space) (sa : v.space = st.space) :
    TrackedFile tid file (j.setTask tid u) (s.setTask tid v) := by
  refine ⟨old.jointAllocated, old.soloAllocated, ?_⟩
  intro t r a b size lp rp ht hr ar br jr sr
  simp only [task?_setTask, ite_true, Option.some.injEq] at ht hr
  subst t; subst r
  rw [ja] at ar
  rw [sa] at br
  exact old.aliases joint solo ar br jr sr

theorem ChildFdRows.setTask {tid} {k : KernelData} {t : Task} (old : ChildFdRows tid k)
    (found : k.task? tid = some t) (u : Task) (table : u.fileTable = t.fileTable) :
    ChildFdRows tid (k.setTask tid u) := by
  obtain ⟨task, tab, atTask, atTable, alias⟩ := old
  obtain rfl := Option.some.inj (atTask.symm.trans found)
  refine ⟨u, tab, by simp only [task?_setTask, ite_true], ?_, alias⟩
  rw [table]
  exact atTable

private theorem setTask_found {k : KernelData} {tid : Tid} (u : Task) : (k.setTask tid u).task? tid = some u := by
  simp only [task?_setTask, ite_true]

private theorem number_mask {e : SyscallEntry} {n : Nat} {m : BitVec 64} (hm : m.toNat = n)
    (h : (Engine.syscallNumber e.context).toNat = n) : e.context.get .rax &&& 0xffffffff = m := by
  apply BitVec.eq_of_toNat_eq
  rw [hm, ← h]
  simp only [Engine.syscallNumber, BitVec.toNat_and, BitVec.toNat_setWidth]
  have mask : (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
  rw [mask, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The startup call's effect keeps the `RepairResources` relation (as `ProfileFdReply`'s private
`startup_effect`). -/
private theorem startup_repair {j s tid jt st e left right} (joint : StartupCall.Pending j tid jt e)
    (solo : StartupCall.Pending s tid st e) (call : StartupCall e)
    (rel : ChildExternal tid left right (RepairResources tid) j.external s.external) :
    ChildExternal tid left right (RepairResources tid)
      (call.kernel j.external tid jt) (call.kernel s.external tid st) := by
  cases call with
  | refusedFS => exact rel
  | setTid =>
    exact childExternal_setTask rel joint.found solo.found _ _ rfl rfl rfl rfl rfl rfl
      (joint.phase.trans solo.phase.symm)
  | setFS => exact childExternal_setTask rel joint.found solo.found _ _ rfl rfl rfl rfl rfl rfl rfl

/-- The `LiveFiles` extras across a startup call and its return. -/
private theorem startup_live {j s tid jt st e file} (joint : StartupCall.Pending j tid jt e)
    (solo : StartupCall.Pending s tid st e) (call : StartupCall e)
    (inode : TrackedFile tid file j.external s.external)
    (jfds : ChildFdRows tid j.external) (sfds : ChildFdRows tid s.external)
    (agree : OpenAgree tid j.external s.external) :
    TrackedFile tid file (call.after j tid jt).external (call.after s tid st).external ∧
      ChildFdRows tid (call.after j tid jt).external ∧ ChildFdRows tid (call.after s tid st).external ∧
      OpenAgree tid (call.after j tid jt).external (call.after s tid st).external := by
  cases call with
  | refusedFS =>
    exact ⟨trackedFile_setTask inode joint.found solo.found _ _ (by rfl) (by rfl),
      jfds.setTask joint.found _ (by rfl), sfds.setTask solo.found _ (by rfl),
      agree.setTask joint.found solo.found _ _ (by rfl) (by rfl)⟩
  | setTid =>
    exact ⟨trackedFile_setTask (trackedFile_setTask inode joint.found solo.found _ _ (by rfl) (by rfl))
        (setTask_found _) (setTask_found _) _ _ (by rfl) (by rfl),
      (jfds.setTask joint.found _ (by rfl)).setTask (setTask_found _) _ (by rfl),
      (sfds.setTask solo.found _ (by rfl)).setTask (setTask_found _) _ (by rfl),
      (agree.setTask joint.found solo.found _ _ (by rfl) (by rfl)).setTask (setTask_found _) (setTask_found _)
        _ _ (by rfl) (by rfl)⟩
  | setFS =>
    exact ⟨trackedFile_setTask (trackedFile_setTask inode joint.found solo.found _ _ (by rfl) (by rfl))
        (setTask_found _) (setTask_found _) _ _ (by rfl) (by rfl),
      (jfds.setTask joint.found _ (by rfl)).setTask (setTask_found _) _ (by rfl),
      (sfds.setTask solo.found _ (by rfl)).setTask (setTask_found _) _ (by rfl),
      (agree.setTask joint.found solo.found _ _ (by rfl) (by rfl)).setTask (setTask_found _) (setTask_found _)
        _ _ (by rfl) (by rfl)⟩

private theorem call_found {k : KernelState} {tid t e} (site : StartupCall.Pending k tid t e) (call : StartupCall e) :
    (call.kernel k.external tid t).task? tid = some (call.task t) := by
  cases call <;> simp only [StartupCall.kernel, StartupCall.task, task?_setTask, ite_true, site.found]

/-- A startup call pairs, and both machines return to the generated-step entry relation. -/
theorem startup_pair {run : ChildRun} {j s jt st e answers finish events}
    (site : ChildSyscallSite run j s jt st e) (call : StartupCall e)
    (bounded : run.tid.val ≤ pidMaxLimit) (event : j.Current_Event = .No_Event)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  have js := call.step site.joint bounded answers
  rw [js] at actual
  split at actual
  next empty =>
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj actual
    have queue : Llama2c.pipeBytes j run.sink = Llama2c.pipeBytes s soloPorts.sink := site.related.ext.sink
    obtain ⟨u, ustep, same, _⟩ := call.pair site.joint site.solo bounded queue (by rw [js, if_pos empty])
    have ss := call.step site.solo bounded answers
    rw [if_pos empty] at ss
    obtain ⟨rfl, -⟩ := Step.Result.next.inj (ustep.symm.trans ss)
    have prior : Rel (ChildExternal run.tid run.sink soloPorts.sink (RepairResources run.tid)) Flags.none j s :=
      { site.related with ext := { site.related.ext with extra := site.related.ext.extra.repair } }
    have entry := profileEntry_returned (e := call.entry) (value := call.value run.tid) prior
      (startup_repair site.joint site.solo call prior.ext) (call_found site.joint call) (call_found site.solo call) event
    obtain ⟨inode, jfds, sfds, agree⟩ := startup_live site.joint site.solo call site.related.ext.extra.inode
      site.related.ext.extra.jointFds site.related.ext.extra.soloFds site.files
    exact ⟨_, ustep, same, childSem_user (ProfileEntry.withLiveFile entry inode jfds sfds) agree⟩
  next => cases actual

/-! ## Address-space calls -/

theorem ChildFdRows.kept {tid} {k u : KernelData} (old : ChildFdRows tid k) (keep : KeepsTables tid k u) :
    ChildFdRows tid u := by
  obtain ⟨t, table, atTask, atTable, alias⟩ := old
  obtain ⟨t', found, same⟩ := keep.1 t atTask
  refine ⟨t', table, found, ?_, alias⟩
  rw [same, keep.2.1]
  exact atTable

theorem OpenAgree.kept {tid} {j s u v : KernelData} (h : OpenAgree tid j s)
    (jk : KeepsTables tid j u) (sk : KeepsTables tid s v) : OpenAgree tid u v :=
  h.transport jk.2.2.2 sk.2.2.2 jk.2.1 sk.2.1
    (fun id f hf => ⟨f, by rw [jk.2.2.1]; exact hf, rfl, rfl⟩)
    (fun id f hf => ⟨f, by rw [← sk.2.2.1]; exact hf, rfl, rfl⟩)

/-! ## Returning replies in general -/

/-- A returning reply whose handler effect keeps `LiveFiles` puts both machines back in
`childSem`'s user mode. Close, seek and read handlers supply `effect`. -/
theorem returned_live {run : ChildRun} {j s : KernelState} {jk sk : KernelData} {jt st : Task}
    {e : SyscallEntry} {value : BitVec 64}
    (prior : Rel (ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7)) Flags.none j s)
    (effect : ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7) jk sk)
    (joint : jk.task? run.tid = some jt) (solo : sk.task? run.tid = some st)
    (event : j.Current_Event = .No_Event) (files : OpenAgree run.tid jk sk) :
    runSem run (engineSocketView (replyAfter j run.tid jk jt e value)) (replyAfter s run.tid sk st e value) := by
  have repair : Rel (ChildExternal run.tid run.sink soloPorts.sink (RepairResources run.tid)) Flags.none j s :=
    { prior with ext := { prior.ext with extra := prior.ext.extra.repair } }
  have entry := profileEntry_returned (e := e) (value := value) repair
    { effect with extra := effect.extra.repair } joint solo event
  exact childSem_user (ProfileEntry.withLiveFile entry
    (trackedFile_setTask effect.extra.inode joint solo {jt with phase := .user} {st with phase := .user} rfl rfl)
    (effect.extra.jointFds.setTask joint {jt with phase := .user} rfl)
    (effect.extra.soloFds.setTask solo {st with phase := .user} rfl))
    (files.setTask joint solo {jt with phase := .user} {st with phase := .user} rfl rfl)

/-- Changing only the open-file table keeps `LiveFiles` (none of its fields reads it). -/
theorem liveExternal_openFiles {tid left right file} {k s : KernelData} (x y : OpenFileTable)
    (h : ChildExternal tid left right (LiveFiles tid file) k s) :
    ChildExternal tid left right (LiveFiles tid file) {k with openFiles := x} {s with openFiles := y} :=
  ⟨⟨⟨h.extra.repair.minimum, h.extra.repair.guardGap, h.extra.repair.selected⟩,
    ⟨h.extra.inode.jointAllocated, h.extra.inode.soloAllocated, h.extra.inode.aliases⟩,
    h.extra.jointFds, h.extra.soloFds⟩, h.jointSelected, h.soloSelected, h.phase, h.faultAddress, h.sink, h.pages⟩

/-- The engine's current file table, from the selected task. -/
private theorem current_table {k : KernelData} {tid} {table : FileTable} (cur : k.current = some tid)
    (files : k.currentFileTable? = some table) : ∃ t, k.task? tid = some t ∧ k.fileTable? t.fileTable = some table := by
  simp only [KernelData.currentFileTable?, KernelData.currentTask?, cur, Option.bind_some] at files
  cases ht : k.task? tid with
  | none => rw [ht] at files; cases files
  | some t => rw [ht] at files; exact ⟨t, rfl, files⟩

/-- The two seek sites name the same descriptor, so `OpenAgree` gives the same offset. -/
theorem OpenAgree.seek {tid} {j s : KernelData} {raw size maximum size' maximum'} (h : OpenAgree tid j s)
    (jc : j.current = some tid) (sc : s.current = some tid)
    (jl : SeekFile j raw size maximum) (sl : SeekFile s raw size' maximum') :
    jl.file.openFile.offset = sl.file.openFile.offset := by
  obtain ⟨jt, jtask, jtab⟩ := current_table jc jl.files
  obtain ⟨st, stask, stab⟩ := current_table sc sl.files
  have jd := jl.file.descriptorPresent
  have sd := sl.file.descriptorPresent
  rw [← jl.descriptor] at jd
  rw [← sl.descriptor] at sd
  rw [Std.TreeMap.get?_eq_getElem?] at jd sd
  exact (h.agree jtask stask jtab stab jd sd jl.file.openFilePresent sl.file.openFilePresent).1

/-! ## `lseek` on the model or tokenizer file -/

private theorem seek_effect {tid left right file} {j s : KernelData} {tj ts size maximum}
    (h : ChildExternal tid left right (LiveFiles tid file) j s)
    (jf : Syscalls.Files.FileContext j tj) (sf : Syscalls.Files.FileContext s ts) (origin : SeekOrigin) :
    ChildExternal tid left right (LiveFiles tid file) (origin.kernel jf size maximum) (origin.kernel sf size maximum) := by
  cases origin with
  | current => exact h
  | fileEnd =>
    simp only [SeekOrigin.kernel]
    split
    · exact liveExternal_openFiles _ _ h
    · exact h

/-! ## `close` of the model or tokenizer descriptor -/

open scoped LinuxUserProofs.VM.FileTableOrder

/-- Without KVM objects, a close changes only the open-file table, the pipes and the closing
task's descriptor table. -/
theorem closeKernel_shape {k : KernelData} (h : VM.NoKvm k) (task : Task) (fd : Nat) (id : OpenFileId) :
    ∃ files pipes, VM.closeKernel k task fd id =
      {k with openFiles := files, pipes := pipes, fileTables := k.fileTables.modify task.fileTable (·.erase fd)} := by
  have hk : VM.NoKvm (k.modifyFileTable task.fileTable (·.erase fd)) := ⟨h.files, h.vms⟩
  unfold VM.closeKernel
  dsimp only
  split
  · exact ⟨k.openFiles, k.pipes, rfl⟩
  · simp only [VM.releasedFileResources, VM.releaseDriver_noKvm hk id]
    repeat' split
    all_goals exact ⟨_, _, rfl⟩

/-- The engine's descriptor rows after closing one of its descriptors. -/
theorem ChildFdRows.closed {tid} {k : KernelData} {t : Task} (old : ChildFdRows tid k)
    (found : k.task? tid = some t) (fd : Nat) (files : OpenFileTable) (pipes : Std.TreeMap PipeId Pipe compare) :
    ChildFdRows tid {k with openFiles := files, pipes := pipes, fileTables := k.fileTables.modify t.fileTable (·.erase fd)} := by
  obtain ⟨task, tab, atTask, atTable, alias⟩ := old
  obtain rfl := Option.some.inj (atTask.symm.trans found)
  refine ⟨task, tab.erase fd, atTask, ?_, alias.erase fd⟩
  show (k.fileTables.modify task.fileTable (·.erase fd)).get? task.fileTable = some (tab.erase fd)
  have row : k.fileTables.get? task.fileTable = some tab := atTable
  simp only [Std.TreeMap.get?_eq_getElem?] at row ⊢
  rw [Std.TreeMap.getElem?_modify_self, row]
  rfl

private theorem close_effect {tid left right file} {j s : KernelData} {fj fs : OpenFileTable} {pj ps}
    {tj ts : FileTableId} {dj ds : Nat}
    (h : ChildExternal tid left right (LiveFiles tid file) j s)
    (sink : ((({j with openFiles := fj, pipes := pj, fileTables := j.fileTables.modify tj (·.erase dj)} : KernelData).pipe? left).map
        fun p => p.buffers.flatMap (·.bytes)).getD [] =
      ((({s with openFiles := fs, pipes := ps, fileTables := s.fileTables.modify ts (·.erase ds)} : KernelData).pipe? right).map
        fun p => p.buffers.flatMap (·.bytes)).getD [])
    (jfds : ChildFdRows tid ({j with openFiles := fj, pipes := pj, fileTables := j.fileTables.modify tj (·.erase dj)} : KernelData))
    (sfds : ChildFdRows tid ({s with openFiles := fs, pipes := ps, fileTables := s.fileTables.modify ts (·.erase ds)} : KernelData)) :
    ChildExternal tid left right (LiveFiles tid file)
      {j with openFiles := fj, pipes := pj, fileTables := j.fileTables.modify tj (·.erase dj)}
      {s with openFiles := fs, pipes := ps, fileTables := s.fileTables.modify ts (·.erase ds)} :=
  ⟨⟨⟨h.extra.repair.minimum, h.extra.repair.guardGap, h.extra.repair.selected⟩,
    ⟨h.extra.inode.jointAllocated, h.extra.inode.soloAllocated, h.extra.inode.aliases⟩,
    jfds, sfds⟩, h.jointSelected, h.soloSelected, h.phase, h.faultAddress, sink, h.pages⟩

/-- The engine's `close` of the model or tokenizer descriptor (3 or 4). Named input: the two
`CloseFileSite`s, which keep the sink pipe's description open. -/
theorem close_file_pair {run : ChildRun} {j s jt st e answers finish events}
    (site : ChildSyscallSite run j s jt st e) (event : j.Current_Event = .No_Event)
    (number : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_close)
    (jl : CloseFileSite j.external (Engine.syscallArguments e.context) run.sink)
    (sl : CloseFileSite s.external (Engine.syscallArguments e.context) soloPorts.sink)
    (agreeClosed : OpenAgree run.tid
      (VM.closeKernel j.external jt ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat jl.entry.openFileId)
      (VM.closeKernel s.external st ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat sl.entry.openFileId))
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  obtain ⟨_, rfl, rfl, step, same, _⟩ := pair_regular_close site.joint site.solo (number_mask rfl number)
    jl sl site.related.ext.sink actual
  refine ⟨_, step, same, ?_⟩
  have sink := same.2.2.2.2.1
  dsimp only at sink ⊢
  obtain ⟨fj, pj, jshape⟩ := closeKernel_shape site.joint.kvm jt
    ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat jl.entry.openFileId
  obtain ⟨fs, ps, sshape⟩ := closeKernel_shape site.solo.kvm st
    ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat sl.entry.openFileId
  have sinkK : ((((VM.closeKernel j.external jt ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
        jl.entry.openFileId).pipe? run.sink).map fun p => p.buffers.flatMap (·.bytes)).getD []) =
      ((((VM.closeKernel s.external st ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
        sl.entry.openFileId).pipe? soloPorts.sink).map fun p => p.buffers.flatMap (·.bytes)).getD []) := sink
  have effect : ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7)
      (VM.closeKernel j.external jt ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat jl.entry.openFileId)
      (VM.closeKernel s.external st ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat sl.entry.openFileId) := by
    rw [jshape, sshape] at sinkK ⊢
    exact close_effect site.related.ext sinkK
      (site.related.ext.extra.jointFds.closed site.joint.found _ _ _)
      (site.related.ext.extra.soloFds.closed site.solo.found _ _ _)
  have jfound : (VM.closeKernel j.external jt ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
      jl.entry.openFileId).task? run.tid = some jt := by rw [jshape]; exact site.joint.found
  have sfound : (VM.closeKernel s.external st ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
      sl.entry.openFileId).task? run.tid = some st := by rw [sshape]; exact site.solo.found
  exact returned_live site.related effect jfound sfound event agreeClosed

/-! ## `read` of the model or tokenizer file -/

/-- A user copy and an offset update keep `LiveFiles` when the allocation cursors do not move
back and the page relation is re-established on the new backing stores. -/
theorem liveExternal_backing {tid left right file} {k s : KernelData} {fj fs : OpenFileTable}
    {jb sb : BackingStore} {a b : AddressSpace} {rho : PageRenaming}
    (h : ChildExternal tid left right (LiveFiles tid file) k s)
    (ja : k.currentSpace? = some a) (sa : s.currentSpace? = some b)
    (jc : k.backing.nextPage ≤ jb.nextPage) (sc : s.backing.nextPage ≤ sb.nextPage)
    (pages : ChildSpace rho a b jb sb) :
    ChildExternal tid left right (LiveFiles tid file) {k with openFiles := fj, backing := jb}
      {s with openFiles := fs, backing := sb} := by
  refine ⟨⟨⟨h.extra.repair.minimum, h.extra.repair.guardGap, ?_⟩,
    ⟨InodeAllocated.transport (u := {k with openFiles := fj, backing := jb}) h.extra.inode.jointAllocated rfl jc,
      InodeAllocated.transport (u := {s with openFiles := fs, backing := sb}) h.extra.inode.soloAllocated rfl sc, h.extra.inode.aliases⟩,
    h.extra.jointFds, h.extra.soloFds⟩, h.jointSelected, h.soloSelected, h.phase, h.faultAddress, h.sink,
    ⟨a, b, rho, ja, sa, pages⟩⟩
  intro jt st a' b' hj hs ha hb
  obtain ⟨p1, p2, p3, p4⟩ := h.extra.repair.selected jt st a' b' hj hs ha hb
  exact ⟨p1, fun v p id hp hid => Nat.lt_of_lt_of_le (p2 v p id hp hid) jc,
    fun v p id hp hid => Nat.lt_of_lt_of_le (p3 v p id hp hid) sc, p4⟩

/-! ## `readv` of the model or tokenizer file -/

/-! ## `write` and `writev` on the output pipe -/

/-- The reply frame of a pipe write: the handler kernel differs from the caller's only in the
pipes and the open descriptions (genpair's per-number reply-frame library supplies it). -/
def PipesFilesFrame (k u : KernelData) : Prop :=
  ∃ (pipes : Std.TreeMap PipeId Pipe compare) (files : OpenFileTable), u = {k with pipes := pipes, openFiles := files}

private theorem pipes_effect {tid left right file} {j s : KernelData} {pj ps : Std.TreeMap PipeId Pipe compare}
    {fj fs : OpenFileTable}
    (h : ChildExternal tid left right (LiveFiles tid file) j s)
    (sink : ((({j with pipes := pj, openFiles := fj} : KernelData).pipe? left).map
        fun p => p.buffers.flatMap (·.bytes)).getD [] =
      ((({s with pipes := ps, openFiles := fs} : KernelData).pipe? right).map
        fun p => p.buffers.flatMap (·.bytes)).getD []) :
    ChildExternal tid left right (LiveFiles tid file) {j with pipes := pj, openFiles := fj} {s with pipes := ps, openFiles := fs} :=
  ⟨⟨⟨h.extra.repair.minimum, h.extra.repair.guardGap, h.extra.repair.selected⟩,
    ⟨h.extra.inode.jointAllocated, h.extra.inode.soloAllocated, h.extra.inode.aliases⟩,
    h.extra.jointFds, h.extra.soloFds⟩, h.jointSelected, h.soloSelected, h.phase, h.faultAddress, sink, h.pages⟩

/-- A returning pipe reply puts both machines back in `childSem`'s user mode. -/
theorem pipes_reply_live {run : ChildRun} {j s next : KernelState} {jt st : Task} {e : SyscallEntry}
    {kj ks : KernelData} {value : BitVec 64} {answers : List Syscalls.Answer} {events : List Event}
    (site : ChildSyscallSite run j s jt st e) (event : j.Current_Event = .No_Event)
    (jframe : PipesFilesFrame j.external kj) (sframe : PipesFilesFrame s.external ks)
    (agree : OpenAgree run.tid kj ks)
    (same : SameChildStep run.tid run.sink soloPorts.sink
      ⟨j, .reply answers, replyAfter j run.tid kj jt e value, events⟩ ⟨s, .reply answers, next, events⟩)
    (hn : next = replyAfter s run.tid ks st e value) :
    runSem run (engineSocketView (replyAfter j run.tid kj jt e value)) next := by
  subst hn
  obtain ⟨pj, fj, jshape⟩ := jframe
  obtain ⟨ps, fs, sshape⟩ := sframe
  have sinkK : (((kj.pipe? run.sink).map fun p => p.buffers.flatMap (·.bytes)).getD []) =
      (((ks.pipe? soloPorts.sink).map fun p => p.buffers.flatMap (·.bytes)).getD []) := same.2.2.2.2.1
  have effect : ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7) kj ks := by
    rw [jshape, sshape] at sinkK ⊢
    exact pipes_effect site.related.ext sinkK
  have jfound : kj.task? run.tid = some jt := by rw [jshape]; exact site.joint.found
  have sfound : ks.task? run.tid = some st := by rw [sshape]; exact site.solo.found
  exact returned_live site.related effect jfound sfound event agree

/-! ## Anonymous `mmap` -/

theorem keepsTables_returned_vm {j : KernelState} {tid} {jk : KernelData} {jt : Task} {entry value x y}
    (found : j.external.task? tid = some jt) (tables : jk = {j.external with spaces := x, backing := y}) :
    KeepsTables tid j.external (replyAfter j tid jk jt entry value).external := by
  refine ⟨fun t found' => ?_, fun id => ?_, ?_, fun t' found' => ?_⟩
  · obtain rfl := Option.some.inj (found'.symm.trans found)
    exact ⟨{t with phase := .user}, by simp only [replyAfter, VM.returned, task?_setTask, ite_true], rfl⟩
  · change (jk.setTask tid _).fileTable? id = _
    rw [tables]
    rfl
  · change (jk.setTask tid _).openFiles = _
    rw [tables]
    rfl
  · simp only [replyAfter, VM.returned, task?_setTask, ite_true, Option.some.injEq] at found'
    subst found'
    exact ⟨jt, found, rfl⟩

/-! ## Stream queries on the engine's pipes: `ioctl(TIOCGWINSZ)` and `lseek` on stdin -/

/-- A stream query on a pipe leaves both kernels unchanged and returns the same errno. -/
theorem pipe_query_pair {run : ChildRun} {j s jt st e answers finish events}
    (site : ChildSyscallSite run j s jt st e) (event : j.Current_Event = .No_Event)
    (q : StreamQuery (Engine.syscallArguments e.context))
    (number : e.context.get .rax &&& 0xffffffff = q.number)
    (jl : PipeQuerySite j.external (Engine.syscallArguments e.context))
    (sl : PipeQuerySite s.external (Engine.syscallArguments e.context))
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  obtain ⟨_, _, hf, step, same, _⟩ := pair_pipe_query site.joint site.solo q number jl sl site.related.ext.sink actual
  subst hf
  exact ⟨_, step, same, returned_live site.related site.related.ext site.joint.found site.solo.found event site.files⟩

end ProvableZdr.Gate.FrameProofs

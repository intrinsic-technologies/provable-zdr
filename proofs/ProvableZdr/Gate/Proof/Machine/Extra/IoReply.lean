import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.TableDef
import ProvableZdr.Gate.Proof.Machine.Extra.ReturnStep
import ProvableZdr.Gate.Proof.Machine.Extra.CopyRanges
import ProvableZdr.Gate.Proof.Machine.Quiet.HandlerFrame

/-! Read, write, open, readv and writev replies. The row, socket and file-system
frames of these bodies are hypotheses here (`IoRows`, `IoSockets`, `IoFileSystem`,
`PreExecUnmapped7`). -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- A mapping found at an address is a row of the space's mapping table. -/
theorem mapping_mem {sp : AddressSpace} {a m} (mapped : sp.mappingAt? a = some m) :
    ∃ pair ∈ sp.mappings.toList, pair.2 = m := by
  change sp.mapping? (a / BackingStore.pageSize) = some m at mapped
  refine ⟨(a / BackingStore.pageSize, m), ?_, rfl⟩
  apply Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
  simp only [AddressSpace.mapping?, bind, Option.bind] at mapped
  simp only [AddressSpace.mappings, Std.TreeMap.getElem?_filterMap, Std.TreeMap.getKey_eq, Option.pbind_eq_bind]
  cases data : sp.pages[a / BackingStore.pageSize]? with
  | none => simp [Std.TreeMap.get?_eq_getElem?, data] at mapped
  | some d =>
    cases reg : sp.region? (a / BackingStore.pageSize) with
    | none => simp [Std.TreeMap.get?_eq_getElem?, data, reg] at mapped
    | some r =>
      simp [Std.TreeMap.get?_eq_getElem?, data, reg, pure] at mapped
      simp [data, reg, mapped]

private theorem oneByte {k : KernelData} {id : AddressSpaceId} {sp m a access}
    (space : k.space? id = some sp) (mapped : sp.mappingAt? a = some m)
    (bad : (m.permissions.allows access && k.pastEndMayBeMapped m) = true) :
    k.pastEndStop? id access a 1 = some 0 := by
  simp only [Bool.and_eq_true] at bad
  have past := bad.2
  simp only [KernelData.pastEndMayBeMapped, AddressSpace.Mapping.pastEnd, Bool.and_eq_true] at past
  have empty : m.backing = none := Option.isNone_iff_eq_none.mp past.1.1
  have only : sp.accessiblePrefix k.backing access a 1 = 0 := by
    change sp.mapping? (a / BackingStore.pageSize) = some m at mapped
    simp [AddressSpace.accessiblePrefix, BackingStore.pagesSpanned, AddressSpace.accessiblePrefix.go,
      mapped, empty]
  simp [KernelData.pastEndStop?, space, only, mapped, bad.1, bad.2, guard]

/-- `copyRanges_of_space` when the file system agrees on what the space's mappings read. -/
theorem copyRanges_of_mapped {k u : KernelData} {t v a bs done left}
    (old : copyRanges k t a bs done left) (space : u.space? v.space = k.space? t.space)
    (past : ∀ sp, k.space? t.space = some sp → ∀ pair ∈ sp.mappings.toList,
      u.pastEndMayBeMapped pair.2 = k.pastEndMayBeMapped pair.2) : copyRanges u v a bs done left := by
  refine ⟨old.1, ?_⟩
  intro b member offset length inRange
  cases sp : u.space? v.space with
  | none => simp [KernelData.pastEndStop?, sp]
  | some area =>
    let n := area.accessiblePrefix u.backing a (b.address + offset) length
    by_cases short : n < length
    · cases map : area.mappingAt? (b.address + offset + n) with
      | none => simp [KernelData.pastEndStop?, sp, show area.accessiblePrefix u.backing a (b.address + offset) length = n from rfl, short, map, guard]
      | some m =>
        have safe : (m.permissions.allows a && u.pastEndMayBeMapped m) = false := by
          apply Bool.eq_false_iff.mpr
          intro bad
          obtain ⟨pair, mem, rfl⟩ := mapping_mem map
          have before : (pair.2.permissions.allows a && k.pastEndMayBeMapped pair.2) = true := by
            rw [← past area (space.symm.trans sp) pair mem]
            exact bad
          have hit := oneByte (space.symm.trans sp) map before
          have miss := old.2 b member (offset + n) 1 (by omega)
          rw [Nat.add_assoc] at hit
          rw [miss] at hit
          contradiction
        simp only [KernelData.pastEndStop?, sp,
          show area.accessiblePrefix u.backing a (b.address + offset) length = n from rfl,
          short, guard, ite_true, pure, Pure.pure, bind, Option.bind, map, safe,
          Bool.false_eq_true, ite_false, failure, Alternative.failure]
    · simp [KernelData.pastEndStop?, sp, show area.accessiblePrefix u.backing a (b.address + offset) length = n from rfl,
        short, guard]

/-- The memory-carrying waits through a space kept with agreeing past-EOF rows. -/
theorem waitArgs_of_mapped {s u : KernelState} {id} {t v : Task} {entry wait}
    (space : u.external.space? v.space = s.external.space? t.space)
    (past : ∀ sp, s.external.space? t.space = some sp → ∀ pair ∈ sp.mappings.toList,
      u.external.pastEndMayBeMapped pair.2 = s.external.pastEndMayBeMapped pair.2)
    (old : waitArgs s id t entry wait) : waitArgs u id v entry wait := by
  cases wait <;> first | exact old | exact copyRanges_of_mapped old space past | skip
  case socket sock =>
    cases sock with
    | vsock v => cases v <;> first
        | exact old
        | exact copyRanges_of_mapped old space past
        | exact ⟨copyRanges_of_mapped old.1 space past,old.2⟩

/-- A mapping's past-EOF flag reads only its own file's metadata and contents. -/
theorem pastEnd_of_files {k u : KernelData} {m : AddressSpace.Mapping}
    (files : ∀ page, m.kind.filePage? = some page →
      u.fileSystem.metadata.get? page.file = k.fileSystem.metadata.get? page.file ∧
      u.fileSystem.contents.get? page.file = k.fileSystem.contents.get? page.file) :
    u.pastEndMayBeMapped m = k.pastEndMayBeMapped m := by
  unfold KernelData.pastEndMayBeMapped
  cases fp : m.kind.filePage? with
  | none => simp
  | some page =>
    obtain ⟨md, ct⟩ := files page fp
    simp only [fp]
    rw [md, ct]

/-- M1. Rows a read/write/open/readv/writev body may change besides the
descriptor, pipe, socket and file-system tables: the caller's own row (same process, space,
rseq and robust head; at most a new SIGPIPE; phase kept or blocked on its entry) and the
pages of the caller's space. -/
structure IoRows (k u : KernelData) : Prop where
  current : u.current = k.current
  groups : ∀ pid, u.process? pid = k.process? pid
  exe : ∀ sid, (u.space? sid).bind (·.executable) = (k.space? sid).bind (·.executable)
  caller : ∀ tid old, k.current = some tid → k.task? tid = some old →
    (∀ id, id ≠ tid → u.task? id = k.task? id) ∧
    (∀ sid, sid ≠ old.space → u.space? sid = k.space? sid) ∧
    ∃ new, u.task? tid = some new ∧ new.process = old.process ∧ new.space = old.space ∧
      new.rseq = old.rseq ∧ new.robustHead = old.robustHead ∧
      (∀ i ∈ new.pendingSignals, i ∈ old.pendingSignals ∨ i.number = Signal.SIGPIPE) ∧
      (new.phase = old.phase ∨ ∃ e w, old.phase = .syscall e ∧ new.phase = .blocked e w)
  ident : u.nextPidIdentity = k.nextPidIdentity
  host : u.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace

/-- M2. The socket table as the stop field reads it: only the socket of the
description named by the call's descriptor changes, no socket is added or removed,
failed states were failed before with the same peer and error, and valid socket waits stay valid. -/
structure IoSockets (raw : RawArguments) (k u : KernelData) : Prop where
  next : u.sockets.nextSocket = k.sockets.nextSocket
  others : ∀ sid, (∀ f, Quiet.rawFile? k raw = some f → f.target ≠ .socket sid) →
    u.socket? sid = k.socket? sid
  present : ∀ sid, (u.socket? sid).isSome = (k.socket? sid).isSome
  errors : ∀ sid sock', u.socket? sid = some sock' → ∃ sock, k.socket? sid = some sock ∧
    (∀ p e, sock'.vsockState? = some (.failed p e) → sock.vsockState? = some (.failed p e))
  waits : ∀ w, k.sockets.socketWaitValid k.openFiles k.nextPidIdentity w = true →
    u.sockets.socketWaitValid u.openFiles u.nextPidIdentity w = true

/-- M1c. Descriptions: each source description survives with its status and
a kept target; a new one names no pipe, socket or epoll; each pipe row survives. -/
structure IoDescriptions (k u : KernelData) : Prop where
  kept : ∀ id before, k.openFiles.openFiles.get? id = some before →
    ∃ after, u.openFiles.openFiles.get? id = some after ∧ after.status = before.status ∧
      TargetKept before.target after.target
  added : ∀ id after, u.openFiles.openFiles.get? id = some after → k.openFiles.openFiles.get? id = none →
    (∀ p, after.target ≠ .pipe p) ∧ (∀ i, after.target ≠ .socket i) ∧ (∀ e, after.target ≠ .epoll e)
  pipes : ∀ p, (k.pipe? p).isSome = true → (u.pipe? p).isSome = true

/-- A saved PID-1 open excludes the live child tracked by this history. -/
def IoNoLiveOpen (h : List Edge) (s : KernelState) : Prop :=
  ∀ {tid t}, outstandingChild h = some tid → s.external.task? tid = some t →
    ∀ ref : KernelData.PendingSyscall s.external pid1, (Engine.syscallNumber ref.entry.context).toNat ≠ 2

/-- A writable PID-1 model-file write is pending before any child is outstanding. -/
def IoFile7NoChild (h : List Edge) (s : KernelState) : Prop :=
  ∀ call : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some call →
    (Engine.syscallNumber call.entry.context).toNat = 1 →
    ∀ f, Quiet.rawFile? s.external (Engine.syscallArguments call.entry.context) = some f →
      f.target = .file 7 → f.Writable → outstandingChild h = none

/-- Source facts for the caller's descriptor and the model inode's mapped pages. -/
structure IoSites (h : List Edge) (s : KernelState) : Prop where
  pid1Table : Sub.Pid1Stack.Pid1Table h s
  modelCursor : ModelCursor s
  childTrack : ChildTrack ChildTrack.rules h s
  prefixMachine : ∀ e ∈ h, MachineInv e.before
  modelOwned : Fields.File7.ModelMappingOwned s.external
  noLiveOpen : IoNoLiveOpen h s
  file7NoChild : IoFile7NoChild h s

/-- Rows, sockets and descriptions of a non-exiting read, write, open, readv or writev.
A write to a pipe without a reader can deliver fatal SIGPIPE and leave the caller exiting.
The reply dispatch in `Machine/Extra.lean` handles that outcome separately. -/
def IoReplyFrames : Prop :=
  ∀ {h s w tid answers r} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → MachineInv s → IoSites h s → s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    r.outcome ≠ .exits →
    IoRows s.external r.kernel ∧ IoSockets (Engine.syscallArguments call.entry.context) s.external r.kernel ∧
      IoDescriptions s.external r.kernel

/-- M1b (with the PID-1 descriptor facts). At a reachable reply of rows
0, 1, 2, 19, 20 the file system changes only at inode 7, and only when PID 1 is the caller. -/
def IoFileSystem : Prop :=
  ∀ {h s w tid answers r} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → MachineInv s → IoSites h s → s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    ∀ ino, (tid ≠ pid1 ∨ ino ≠ 7) →
      r.kernel.fileSystem.metadata.get? ino = s.external.fileSystem.metadata.get? ino ∧
      r.kernel.fileSystem.contents.get? ino = s.external.fileSystem.contents.get? ino

/-- The live pre-exec spaces at the source of this reply omit the model file. -/
def PreExecUnmapped7At (s : KernelState) : Prop :=
  ∀ tid t sp, tid ≠ pid1 →
    s.external.task? tid = some t → childExecutable s tid ≠ some 4 →
    s.external.space? t.space = some sp →
    ∀ pair ∈ sp.mappings.toList, ∀ page, pair.2.kind.filePage? = some page → page.file ≠ 7

/-- A description of the handler's table and its source description. -/
theorem io_row {k u : KernelData} (descs : IoDescriptions k u) {id f}
    (row : u.openFiles.openFiles.get? id = some f) :
    (∃ g, k.openFiles.openFiles.get? id = some g ∧ f.status = g.status ∧ TargetKept g.target f.target) ∨
      ((∀ p, f.target ≠ .pipe p) ∧ (∀ i, f.target ≠ .socket i) ∧ (∀ e, f.target ≠ .epoll e)) := by
  cases was : k.openFiles.openFiles.get? id with
  | none => exact .inr (descs.added id f row was)
  | some g =>
    obtain ⟨after,at',status,target⟩ := descs.kept id g was
    cases Option.some.inj (at'.symm.trans row)
    exact .inl ⟨g,rfl,status,target⟩

private theorem kept_pipe {a b : OpenTarget} (kept : TargetKept a b) {p} (eq : b = .pipe p) : a = .pipe p := by
  rcases kept with same | ⟨_,_,x,_⟩ | ⟨_,_,x,_⟩ | ⟨_,_,x,_⟩
  · exact same ▸ eq
  all_goals (rw [eq] at x; cases x)

theorem kept_socket {a b : OpenTarget} (kept : TargetKept a b) {i} (eq : b = .socket i) : a = .socket i := by
  rcases kept with same | ⟨_,_,x,_⟩ | ⟨_,_,x,_⟩ | ⟨_,_,x,_⟩
  · exact same ▸ eq
  all_goals (rw [eq] at x; cases x)

private theorem kept_epoll {a b : OpenTarget} (kept : TargetKept a b) {e} (eq : b = .epoll e) : ∃ e', a = .epoll e' := by
  rcases kept with same | ⟨_,_,x,y⟩ | ⟨_,_,x,_⟩ | ⟨_,_,x,_⟩
  · exact ⟨e, same ▸ eq⟩
  · exact ⟨_, y⟩
  all_goals (rw [eq] at x; cases x)

/-- The source's stop field over the handler's descriptions, sockets and pipes. -/
theorem io_seed {h s k raw} (stop : KernelStop h s)
    (descs : IoDescriptions s.external k) (socks : IoSockets raw s.external k)
    (ident : k.nextPidIdentity = s.external.nextPidIdentity)
    (resets : ∀ id t e w, s.external.task? id = some t → t.phase = .blocked e w →
      (id = pid1 ∨ childExecutable s id ≠ some 4) → resetError k w) :
    KernelStop h (withReturnFiles s k) := by
  have present (i : SocketId) (live : (s.external.socket? i).isSome = true) : (k.socket? i).isSome = true := by
    rw [socks.present i]; exact live
  refine ⟨stop.debug,stop.issue,?_,⟨?_,?_⟩,?_,?_,stop.signals,stop.exitWork,⟨?_,?_⟩⟩
  · intro id f row
    rcases io_row descs row with ⟨g,was,_,target⟩ | ⟨noPipe,noSock,noEpoll⟩
    · have old := stop.files id g was
      cases ft : f.target with
      | pipe p =>
        rw [kept_pipe target ft] at old
        exact descs.pipes p old
      | socket i =>
        rw [kept_socket target ft] at old
        exact present i old
      | epoll e =>
        obtain ⟨_,ge⟩ := kept_epoll target ft
        rw [ge] at old
        exact old.elim
      | _ => trivial
    · cases ft : f.target with
      | pipe p => exact (noPipe p ft).elim
      | socket i => exact (noSock i ft).elim
      | epoll e => exact (noEpoll e ft).elim
      | _ => trivial
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ mem
    have old := List.all_eq_true.mp stop.sockets.1 (id,t) mem
    cases held : t.heldWait with
    | none => simp [held]
    | some wait =>
      cases wait <;> simp only [held] at old ⊢ <;> try rfl
      case socket sw =>
        have v := socks.waits sw old
        rw [ident] at v
        exact v
  · intro sid sock' row
    obtain ⟨sock,was,failed⟩ := socks.errors sid sock' row
    exact fun p e eq => stop.sockets.2 sid sock was p e (failed p e eq)
  · intro id t w row held ref member
    obtain ⟨g,was,nonblock⟩ := stop.held id t w row held ref member
    obtain ⟨f,at',status,target⟩ := descs.kept ref g was
    refine ⟨f,at',fun p ft => ?_⟩
    have := nonblock p (kept_pipe target ft)
    simpa only [OpenFile.hasFlag,status] using this
  · intro id t e w row blocked scope
    obtain ⟨args,_,child,parent⟩ := stop.blocked id t e w row blocked scope
    exact ⟨args,resets id t e w row blocked scope,child,parent⟩
  · intro sid sock f g x y live fx gy xt yt
    have liveK : k.socket? sid = some sock := live
    have liveS : (s.external.socket? sid).isSome = true := by
      rw [← socks.present sid, liveK]; rfl
    obtain ⟨sockS,liveS'⟩ := Option.isSome_iff_exists.mp liveS
    rcases io_row descs fx with ⟨x',wx,_,tx⟩ | ⟨_,noX,_⟩
    · rcases io_row descs gy with ⟨y',wy,_,ty⟩ | ⟨_,noY,_⟩
      · exact stop.ownership.1 sid sockS f g x' y' liveS' wx wy (kept_socket tx xt) (kept_socket ty yt)
      · exact (noY sid yt).elim
    · exact (noX sid xt).elim
  · intro sid sock live
    have liveK : k.socket? sid = some sock := live
    have liveS : (s.external.socket? sid).isSome = true := by
      rw [← socks.present sid, liveK]; rfl
    obtain ⟨sockS,liveS'⟩ := Option.isSome_iff_exists.mp liveS
    have below := stop.ownership.2 sid sockS liveS'
    change sid < k.sockets.nextSocket
    rw [socks.next]
    exact below

/-- A returning I/O body. The caller's row may gain SIGPIPE; other task rows, process rows
and the spaces of other tasks are the source's; the file system agrees on every row a blocked
peer's space maps; descriptions, sockets and pipes are the handler's, through `seed`. -/
theorem io_return_step {h s u w tid r value answers es} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (returned : r.outcome = Outcome.returns value)
    (rows : IoRows s.external r.kernel)
    (ident : r.kernel.nextPidIdentity = s.external.nextPidIdentity)
    (host : r.kernel.hostFacts.nestedPidNamespace = s.external.hostFacts.nestedPidNamespace)
    (peerFiles : ∀ id (old : Task) e wait sp, s.external.task? id = some old → old.phase = .blocked e wait →
      (id = pid1 ∨ childExecutable s id ≠ some 4) → s.external.space? old.space = some sp →
      ∀ pair ∈ sp.mappings.toList, r.kernel.pastEndMayBeMapped pair.2 = s.external.pastEndMayBeMapped pair.2)
    (seed : KernelStop h (withReturnFiles s r.kernel))
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨out,k,events⟩ := r
  cases returned
  obtain ⟨current,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨others,peers,edited,atK,process,space,rseq,robust,pend,newPhase⟩ :=
    rows.caller tid call.task current found
  let mid : KernelState := {s with external := k}
  have atId (id) (ne : id ≠ tid) : k.task? id = s.external.task? id := others id ne
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true] at done_
  -- lean-x86: a restart code is a gap on both sides of the clone-restart test.
  have gapIte : ∀ (c : Prop) {_ : Decidable c} (a b),
      (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
    intro c _ a b
    by_cases hc : c <;> simp [hc]
  split at done_
  case isTrue =>
    exfalso
    repeat' (first | contradiction | exact gapIte _ _ _ done_ | split at done_)
  cases atMid : mid.external.pendingSyscall? tid
  · change (k.pendingSyscall? tid) = none at atMid
    simp [atMid] at done_
  rename_i nextCall
  have atMid' : k.pendingSyscall? tid = some nextCall := atMid
  simp only [atMid'] at done_
  obtain ⟨_,nextFound,nextPhase⟩ := pendingSyscall_lookup nextCall
  have same : nextCall.task = edited := Option.some.inj (nextFound.symm.trans atK)
  have editedPhase : edited.phase = .syscall call.entry := by
    rcases newPhase with eq | ⟨e,w,_,blocked⟩
    · exact eq.trans phase
    · rw [← same, nextPhase] at blocked; cases blocked
  have sameEntry : nextCall.entry = call.entry :=
    Task.Phase.syscall.inj (nextPhase.symm.trans (same ▸ editedPhase))
  let next := Engine.resumeSyscall mid nextCall (Engine.returnFromSyscall nextCall.entry value)
  let active := {nextCall.task with phase := Task.Phase.user}
  have row : next.external.task? tid = some active := by simp [next,active,Engine.resumeSyscall,task?_setTask]
  change Engine.deliverSignals P next tid events = .next u es at done_
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have live : Files.DeliveryReady next.external := by
    refine ⟨host.trans ready.root,?_,fun id p gp => ready.actions id p ((rows.groups id).symm.trans gp)⟩
    change ((k.setTask tid active).task? pid1).map _ = _
    rw [task?_setTask]
    split
    · rename_i eq
      subst eq
      simpa only [active,same,process,found,Option.map_some] using ready.init
    · rename_i ne
      change (k.task? pid1).map Task.process = _
      rw [atId pid1 (Ne.symm ne)]
      exact ready.init
  have inactive (t : Task) (atTid : next.external.task? tid = some t) : t.rseq = none := by
    cases Option.some.inj (row.symm.trans atTid)
    simpa only [active,same,rseq] using mi.childCalls.rseq tid call.task found
  have clear : SavedDebug.clear call.entry.context := by
    have saved := saved_of_stop stop _ _ found
    rw [phase] at saved
    exact saved
  let W := (withReturnFiles s k).external
  have base := Resources.initial seed noStart
  have editedRow : Row W tid edited := by
    refine ⟨?_,robust.trans (stop.exitWork _ _ found).1,?_,?_,?_⟩
    · simp [Task.heldWait,editedPhase]
    · simp [Task.exitWork,editedPhase]
    · simp [editedPhase]
    · simp [editedPhase]
  have prev : Resources W k := by
    refine ⟨rfl,rfl,rfl,ident,?_,?_⟩
    · intro id t hit
      by_cases me : id = tid
      · subst me
        cases Option.some.inj (atK.symm.trans hit)
        exact editedRow
      · exact base.rows id t ((atId id me).symm.trans hit)
    · intro id t p hit group i queued
      have groupS : s.external.process? t.process = some p := (rows.groups _).symm.trans group
      by_cases me : id = tid
      · subst me
        cases Option.some.inj (atK.symm.trans hit)
        rcases queued with mine | shared
        · rcases pend i mine with old | pipe
          · exact base.signals _ _ _ found (process ▸ groupS) i (.inl old)
          · rw [pipe]; decide
        · exact base.signals _ _ _ found (process ▸ groupS) i (.inr shared)
      · exact base.signals id t p ((atId id me).symm.trans hit) groupS i queued
  have savedK : saved k := by
    intro id t hit
    by_cases me : id = tid
    · subst me
      cases Option.some.inj (atK.symm.trans hit)
      simpa only [savedClear,editedPhase] using clear
    · exact saved_of_stop stop id t ((atId id me).symm.trans hit)
  have initial : ScheduleState W next.external := by
    refine ⟨?_,?_⟩
    · change Resources _ (k.setTask tid active)
      exact prev.set tid nextFound ((prev.rows tid _ nextFound).active .user (.inl rfl)) rfl (fun _ mem => mem)
    · change saved (k.setTask tid active)
      exact saved_set savedK tid active True.intro
  have after := initial.delivery live inactive done_
  have kept := ChildKept.default_delivery live done_
  have area := KernelFrame.delivery_storage live inactive done_
  have debug : Machine.debugPending u = false := by
    apply (delivery_debug live done_).trans
    change Machine.debugPending ((Engine.returnFromSyscall nextCall.entry value).installUser mid) = false
    change SavedDebug.clear nextCall.entry.context
    rw [sameEntry]
    exact clear
  have executable (id) : (u.external.space? id).bind (·.executable) = (W.space? id).bind (·.executable) :=
    (kept.exe id).trans (rows.exe id)
  apply after.resources.stop_at seed executable (debug_of_saved after.saved (fun _ _ _ _ _ => debug))
  · intro id t e target savedEntry
    obtain ⟨before,atNext,frame⟩ := kept.tasks id t target
    have was := saved_entry frame savedEntry
    by_cases me : id = tid
    · subst me
      obtain rfl := Option.some.inj (row.symm.trans atNext)
      simp [active,entryOf] at was
    · have nextAt : next.external.task? id = k.task? id := by
        change (k.setTask tid active).task? id = _
        rw [task?_setTask]
        simp [Ne.symm me]
      rw [nextAt,atId id me] at atNext
      exact issued_next (stop.issue id before e atNext was) _ ⟨_,atNext,was⟩ ⟨_,target,savedEntry⟩
  · intro id old new e wait seen atU blocked _ sameSpace scope _ args
    have ne : id ≠ tid := by
      rintro rfl
      cases Option.some.inj (found.symm.trans seen)
      rw [phase] at blocked
      cases blocked
    have apart : call.task.space ≠ old.space := separate_spaces inv mi (Ne.symm ne) found seen
    have eq : u.external.space? new.space = s.external.space? old.space := by
      rw [← sameSpace]
      exact (congrArg (fun m => m.get? old.space) area.spaces).trans (peers old.space (Ne.symm apart))
    have disk : u.external.fileSystem = k.fileSystem := by
      have := congrArg KernelData.fileSystem area.fields; exact this
    have scopeS : id = pid1 ∨ childExecutable s id ≠ some 4 := by
      rcases scope with init | other
      · exact .inl init
      · refine .inr ?_
        have seenS : s.external.task? id = some old := seen
        have same : childExecutable u id = childExecutable s id := by
          have e := executable old.space
          simp only [childExecutable,atU,seenS,Option.bind_some,← sameSpace]
          exact e
        rw [← same]
        exact other
    apply waitArgs_of_mapped (s := withReturnFiles s k) eq _ args
    intro sp spAt pair mem
    have flag := peerFiles id old e wait sp seen blocked scopeS spAt pair mem
    rw [show u.external.pastEndMayBeMapped pair.2 = k.pastEndMayBeMapped pair.2 by
      simp only [KernelData.pastEndMayBeMapped,disk]]
    exact flag

/-- A blocking I/O body. The caller holds its new wait on the handler's tables; the other rows
are the source's, read through the handler's descriptions, sockets and pipes (`seed`). -/
theorem io_blocked_formed {h s u w d es tid wait k} (inv : Invariant installed h s w) (mi : MachineInv s)
    (stop : KernelStop h s) (seed : KernelStop h (withReturnFiles s k))
    (call : KernelData.PendingSyscall s.external tid)
    (updated : Task) (raw : updated.phase = .blocked call.entry wait)
    (retained : retainedFile k wait)
    (valid : ∀ sw, wait = .socket sw → k.sockets.socketWaitValid k.openFiles k.nextPidIdentity sw = true)
    (reset : resetError k wait)
    (args : (tid = pid1 ∨ childExecutable s tid ≠ some 4) → waitArgs u tid updated call.entry wait ∧
      (tid ≠ pid1 → childWait call.entry wait) ∧ (tid = pid1 → ParentWaitArgs call.entry wait))
    (robust : updated.robustHead = call.task.robustHead) (owner : updated.process = call.task.process)
    (space : updated.space = call.task.space)
    (pending : ∀ i ∈ updated.pendingSignals, i ∈ call.task.pendingSignals ∨ i.number = Signal.SIGPIPE)
    (rest : u.external = {k with tasks := u.external.tasks, current := none})
    (ident : k.nextPidIdentity = s.external.nextPidIdentity)
    (groups : ∀ pid, k.process? pid = s.external.process? pid)
    (peers : ∀ sid, sid ≠ call.task.space → k.space? sid = s.external.space? sid)
    (exe : ∀ sid, (k.space? sid).bind (·.executable) = (s.external.space? sid).bind (·.executable))
    (peerFiles : ∀ id (old : Task) e wait sp, s.external.task? id = some old → old.phase = .blocked e wait →
      (id = pid1 ∨ childExecutable s id ≠ some 4) → s.external.space? old.space = some sp →
      ∀ pair ∈ sp.mappings.toList, k.pastEndMayBeMapped pair.2 = s.external.pastEndMayBeMapped pair.2)
    (here : u.external.task? tid = some updated) (other : ∀ id, id ≠ tid → u.external.task? id = s.external.task? id) :
    KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨_,old,phase⟩ := pendingSyscall_lookup call
  have files : u.external.openFiles = k.openFiles := by rw [rest]
  have sockets : u.external.sockets = k.sockets := by rw [rest]
  have pipes : u.external.pipes = k.pipes := by rw [rest]
  have ids : u.external.nextPidIdentity = k.nextPidIdentity := rfl
  have procs (pid) : u.external.process? pid = s.external.process? pid := by
    rw [← groups pid, rest]; rfl
  have spaceU (sid) : u.external.space? sid = k.space? sid := by rw [rest]; rfl
  have fsU : u.external.fileSystem = k.fileSystem := by rw [rest]
  have scope {id t} (prev : s.external.task? id = some t) (next : u.external.task? id = some t) :
      childExecutable u id = childExecutable s id := by
    simpa only [childExecutable,prev,next,Option.bind_some,spaceU] using exe t.space
  have seedFiles : usableFiles k := seed.files
  have seedErrors : socketErrors k := seed.sockets.2
  have seedHeld : ∀ id t hw, s.external.task? id = some t → t.heldWait = some hw → retainedFile k hw :=
    fun id t hw row held => seed.held id t hw row held
  have seedOwn : SocketOwnership k ∧ SocketIdsBelowNext k := seed.ownership
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · apply debug_of_saved
    · intro id t row
      by_cases eq : id = tid
      · subst id; cases Option.some.inj (here.symm.trans row)
        have good := saved_of_stop stop _ _ old
        rw [phase] at good
        rw [raw]; exact good
      · exact saved_of_stop stop _ _ ((other _ eq).symm.trans row)
    · intro _ _ _ _ on; rw [rest] at on; cases on
  · intro id t e row saved
    have prior : ∃ p, s.external.task? id = some p ∧ entryOf p.phase = some e := by
      by_cases eq : id = tid
      · subst id; cases Option.some.inj (here.symm.trans row); rw [raw] at saved; exact ⟨_,old,phase ▸ saved⟩
      · exact ⟨t,(other _ eq).symm.trans row,saved⟩
    obtain ⟨p,was,before⟩ := prior
    exact issued_next (stop.issue _ _ _ was before) _ ⟨_,was,before⟩ ⟨_,row,saved⟩
  · simpa only [usableFiles,KernelData.pipe?,KernelData.socket?,files,pipes,sockets] using seedFiles
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ mem
    have row : u.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row)
      cases wait with
      | socket sw => simpa [Task.heldWait,raw,files,sockets,ids] using valid sw rfl
      | _ => simp [Task.heldWait,raw]
    · have was := (other _ eq).symm.trans row
      have old := List.all_eq_true.mp seed.sockets.1 (id,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
      cases held : t.heldWait with
      | none => simp [held]
      | some hw =>
        cases hw <;> simp only [held] at old ⊢ <;> try rfl
        case socket sw =>
          rw [sockets,files,ids,ident]
          exact old
  · simpa only [socketErrors,KernelData.socket?,sockets] using seedErrors
  · intro id t hw row held
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row); simp [Task.heldWait,raw] at held; subst hw
      simpa only [retainedFile,files] using retained
    · simpa only [retainedFile,files] using seedHeld _ _ _ ((other _ eq).symm.trans row) held
  · intro id t e hw row blocked side
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row); cases raw.symm.trans blocked
      have same : childExecutable u tid = childExecutable s tid := by
        simp only [childExecutable, here, old, Option.bind_some, space, spaceU]
        exact exe _
      obtain ⟨a,c,p⟩ := args (same ▸ side)
      exact ⟨a,by simpa only [resetError,files,sockets] using reset,c,p⟩
    · have was := (other _ eq).symm.trans row
      have sideS := scope was row ▸ side
      obtain ⟨oldArgs,oldReset',child⟩ := seed.blocked _ _ _ _ was blocked sideS
      have oldReset : resetError k hw := oldReset'
      have apart : call.task.space ≠ t.space := separate_spaces inv mi (Ne.symm eq) old was
      have eqSpace : u.external.space? t.space = s.external.space? t.space :=
        (spaceU _).trans (peers _ (Ne.symm apart))
      refine ⟨?_,by simpa only [resetError,files,sockets] using oldReset,child⟩
      apply waitArgs_of_mapped (s := withReturnFiles s k) eqSpace _ oldArgs
      intro sp spAt pair mem
      have flag := peerFiles id t e hw sp was blocked sideS spAt pair mem
      rw [show u.external.pastEndMayBeMapped pair.2 = k.pastEndMayBeMapped pair.2 by
        simp only [KernelData.pastEndMayBeMapped,fsU]]
      exact flag
  · intro id t p row group i queued
    have was : s.external.process? t.process = some p := (procs _).symm.trans group
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row)
      rcases queued with mine | shared
      · rcases pending i mine with prior | pipe
        · exact stop.signals _ _ _ old (owner ▸ was) _ (.inl prior)
        · rw [pipe]; decide
      · exact stop.signals _ _ _ old (owner ▸ was) _ (.inr shared)
    · exact stop.signals _ _ _ ((other _ eq).symm.trans row) was i queued
  · intro id t row
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row)
      exact ⟨robust.trans (stop.exitWork _ _ old).1,fun w eq => by simp [Task.exitWork,raw] at eq⟩
    · exact stop.exitWork _ _ ((other _ eq).symm.trans row)
  · simpa only [SocketOwnership, SocketIdsBelowNext, KernelData.socket?, files,sockets] using seedOwn

end ProvableZdr.Gate.Proof.Extra.KernelStop

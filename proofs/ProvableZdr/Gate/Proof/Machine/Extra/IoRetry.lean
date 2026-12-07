import ProvableZdr.Gate.Proof.Machine.Extra.IoBlocked
import ProvableZdr.Gate.Proof.Machine.Extra.RunCopies

/-! Retried pipe and VSOCK transfers: the resume step of a blocked read, write, readv or
writev that moves data. The rows, sockets and descriptions of the retry are the frame
`IoRetryFrames`; a reblocked wait's own facts are `IoRetryOperands`.
`io_retry_step` derives the stop field from both. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- The waits of a blocked transfer: pipe reads and writes, scalar or vectored, and VSOCK sends
and receives. -/
def TransferWait (wait : Wait) : Prop :=
  (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
  (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d) ∨
  (∃ it, wait = .socket (.vsock (.send it))) ∨ (∃ it, wait = .socket (.vsock (.receive it)))

/-- How a retried transfer leaves its caller: completed (parked with its value), interrupted
with a restart code, blocked again on its entry, or (a gate child only) exiting on a fatal
SIGPIPE. -/
def RetryPhase (tid : Tid) (entry : SyscallEntry) (phase : Task.Phase) : Prop :=
  (∃ v, phase = .parked (entry.complete v)) ∨ (∃ code, phase = .interrupted entry code) ∨
  (∃ w, phase = .blocked entry w) ∨ (tid ≠ pid1 ∧ ∃ work, phase = .exiting work)

/-- M4 rows. A retried transfer of `tid` (source row `old`, saved `entry`) changes
no other task row, no other address space, no process's shared queue, the file system or the PID
identity. The caller keeps its process, space and robust head, gains at most SIGPIPE, holds no
wait through exit work, and ends parked, interrupted, reblocked on its entry or (a child) exiting.
A gate child's retry leaves every socket. -/
structure IoRetryRows (k u : KernelData) (tid : Tid) (old : Task) (entry : SyscallEntry) : Prop where
  current : ∀ id, u.current = some id → k.current = some id
  groups : ∀ pid p', u.process? pid = some p' → ∃ p, k.process? pid = some p ∧ p'.sharedPending = p.sharedPending
  exe : ∀ sid, (u.space? sid).bind (·.executable) = (k.space? sid).bind (·.executable)
  others : ∀ id, id ≠ tid → u.task? id = k.task? id
  peers : ∀ sid, sid ≠ old.space → u.space? sid = k.space? sid
  fs : u.fileSystem = k.fileSystem
  ident : u.nextPidIdentity = k.nextPidIdentity
  self : ∃ new, u.task? tid = some new ∧ new.process = old.process ∧ new.space = old.space ∧
    new.robustHead = old.robustHead ∧
    (∀ i ∈ new.pendingSignals, i ∈ old.pendingSignals ∨ i.number = Signal.SIGPIPE) ∧
    (∀ w, new.exitWork = some w → w.childTidStore = none ∧ w.wait = none) ∧
    RetryPhase tid entry new.phase
  sockets : tid ≠ pid1 → ∀ sid, u.socket? sid = k.socket? sid

/-- M4 sockets: `IoSockets` without the descriptor clause. No socket is added
or removed, failed states were failed before with the same peer and error, and valid socket
waits stay valid. -/
structure IoRetrySockets (k u : KernelData) : Prop where
  next : u.sockets.nextSocket = k.sockets.nextSocket
  present : ∀ sid, (u.socket? sid).isSome = (k.socket? sid).isSome
  errors : ∀ sid sock', u.socket? sid = some sock' → ∃ sock, k.socket? sid = some sock ∧
    (∀ p e, sock'.vsockState? = some (.failed p e) → sock.vsockState? = some (.failed p e))
  waits : ∀ w, k.sockets.socketWaitValid k.openFiles k.nextPidIdentity w = true →
    u.sockets.socketWaitValid u.openFiles u.nextPidIdentity w = true

private theorem kept_pipe' {a b : OpenTarget} (kept : TargetKept a b) {p} (eq : b = .pipe p) : a = .pipe p := by
  rcases kept with same | ⟨_,_,x,_⟩ | ⟨_,_,x,_⟩ | ⟨_,_,x,_⟩
  · exact same ▸ eq
  all_goals (rw [eq] at x; cases x)

private theorem kept_epoll' {a b : OpenTarget} (kept : TargetKept a b) {e} (eq : b = .epoll e) : ∃ e', a = .epoll e' := by
  rcases kept with same | ⟨_,_,x,y⟩ | ⟨_,_,x,_⟩ | ⟨_,_,x,_⟩
  · exact ⟨e, same ▸ eq⟩
  · exact ⟨_, y⟩
  all_goals (rw [eq] at x; cases x)

/-- `io_seed` over the retry's socket frame. -/
theorem retry_seed {h s k} (stop : KernelStop h s)
    (descs : IoDescriptions s.external k) (socks : IoRetrySockets s.external k)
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
        rw [kept_pipe' target ft] at old
        exact descs.pipes p old
      | socket i =>
        rw [kept_socket target ft] at old
        exact present i old
      | epoll e =>
        obtain ⟨_,ge⟩ := kept_epoll' target ft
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
  · intro sid sock' row p e eq
    obtain ⟨sock,was,failed⟩ := socks.errors sid sock' row
    exact stop.sockets.2 sid sock was p e (failed p e eq)
  · intro id t w row held ref member
    obtain ⟨g,was,nonblock⟩ := stop.held id t w row held ref member
    obtain ⟨f,at',status,target⟩ := descs.kept ref g was
    refine ⟨f,at',fun p ft => ?_⟩
    have := nonblock p (kept_pipe' target ft)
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

/-- Only PID 1 waits on a VSOCK connect in the record's scope, and PID 1 is then not the one
retrying a transfer; a gate child's transfer leaves every socket. So the reset rule of every
other wait survives. -/
theorem retry_resets {h s k tid task entry wait} (stop : KernelStop h s) (descs : IoDescriptions s.external k)
    (next : k.sockets.nextSocket = s.external.sockets.nextSocket)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (transfer : TransferWait wait) (sockets : tid ≠ pid1 → ∀ sid, k.socket? sid = s.external.socket? sid) :
    ∀ id t e w, s.external.task? id = some t → t.phase = .blocked e w →
      (id = pid1 ∨ childExecutable s id ≠ some 4) → resetError k w := by
  -- `resetError` is `True` in the model (no pending socket errors to reset).
  intro _ _ _ _ _ _ _
  trivial

/-- The stop field after a retried transfer, from the seed over the step's tables, the frame's
rows and the reblocked wait's operands. -/
theorem retry_formed {h s w d es tid task entry wait k} (inv : Invariant installed h s w) (mi : MachineInv s)
    (stop : KernelStop h s) (seed : KernelStop h (withReturnFiles s k))
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (rows : IoRetryRows s.external k tid task entry)
    (operands : ∀ t w', k.task? tid = some t → t.phase = .blocked entry w' →
      retainedFile k w' ∧
      (∀ sw, w' = .socket sw → k.sockets.socketWaitValid k.openFiles k.nextPidIdentity sw = true) ∧
      resetError k w' ∧
      ((tid = pid1 ∨ childExecutable s tid ≠ some 4) →
        waitArgs {s with external := k} tid t entry w' ∧ (tid ≠ pid1 → childWait entry w') ∧
          (tid = pid1 → ParentWaitArgs entry w'))) :
    let u := {s with external := k}
    KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  intro u
  obtain ⟨updated,here,owner,space,robust,pending,work,phase⟩ := rows.self
  have other (id) (ne : id ≠ tid) : k.task? id = s.external.task? id := rows.others id ne
  have scope {id t} (prev : s.external.task? id = some t) (next : k.task? id = some t) :
      childExecutable u id = childExecutable s id := by
    simpa only [childExecutable,u,prev,next,Option.bind_some] using rows.exe t.space
  have seedFiles : usableFiles k := seed.files
  have seedErrors : socketErrors k := seed.sockets.2
  have seedHeld : ∀ id t hw, s.external.task? id = some t → t.heldWait = some hw → retainedFile k hw :=
    fun id t hw row held => seed.held id t hw row held
  have seedOwn : SocketOwnership k ∧ SocketIdsBelowNext k := seed.ownership
  have noHeld (work' : Task.ExitWork) (p : updated.phase = .exiting work') : updated.heldWait = none := by
    have gone := (work work' (by simp [Task.exitWork,p])).2
    simp [Task.heldWait,p,gone]
  refine ⟨?_,?_,seedFiles,⟨?_,seedErrors⟩,?_,?_,?_,?_,seedOwn⟩
  · apply debug_of_saved
    · intro id t row
      by_cases eq : id = tid
      · subst id
        cases Option.some.inj (here.symm.trans row)
        have clear := saved_of_stop stop _ _ found
        rw [blocked] at clear
        rcases phase with ⟨v,p⟩ | ⟨code,p⟩ | ⟨w',p⟩ | ⟨_,work',p⟩ <;> rw [p]
        · exact clear
        · exact clear
        · exact clear
        · trivial
      · exact saved_of_stop stop _ _ ((other _ eq).symm.trans row)
    · intro id t row user selected
      by_cases eq : id = tid
      · subst id
        cases Option.some.inj (here.symm.trans row)
        rcases phase with ⟨v,p⟩ | ⟨code,p⟩ | ⟨w',p⟩ | ⟨_,work',p⟩ <;> rw [p] at user <;> cases user
      · exact stop.liveDebug (rows.current id selected) ((other _ eq).symm.trans row) user
  · intro id t e row saved
    have prior : ∃ p, s.external.task? id = some p ∧ entryOf p.phase = some e := by
      by_cases eq : id = tid
      · subst id
        cases Option.some.inj (here.symm.trans row)
        refine ⟨task,found,?_⟩
        rw [blocked]
        rcases phase with ⟨v,p⟩ | ⟨code,p⟩ | ⟨w',p⟩ | ⟨_,work',p⟩ <;> rw [p] at saved
        · cases saved
        · exact saved
        · exact saved
        · cases saved
      · exact ⟨t,(other _ eq).symm.trans row,saved⟩
    obtain ⟨p,was,before⟩ := prior
    exact issued_next (stop.issue _ _ _ was before) _ ⟨_,was,before⟩ ⟨_,row,saved⟩
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ mem
    have row : k.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    by_cases eq : id = tid
    · subst id
      cases Option.some.inj (here.symm.trans row)
      rcases phase with ⟨v,p⟩ | ⟨code,p⟩ | ⟨w',p⟩ | ⟨_,work',p⟩
      · simp [Task.heldWait,p]
      · simp [Task.heldWait,p]
      · cases w' with
        | socket sw => simpa [Task.heldWait,p] using (operands updated _ here p).2.1 sw rfl
        | _ => simp [Task.heldWait,p]
      · simp [noHeld work' p]
    · have was := (other _ eq).symm.trans row
      have old := List.all_eq_true.mp seed.sockets.1 (id,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
      cases held : t.heldWait with
      | none => simp [held]
      | some hw =>
        cases hw <;> simp only [held] at old ⊢ <;> try rfl
        case socket sw =>
          rw [rows.ident]
          exact old
  · intro id t hw row held
    by_cases eq : id = tid
    · subst id
      cases Option.some.inj (here.symm.trans row)
      rcases phase with ⟨v,p⟩ | ⟨code,p⟩ | ⟨w',p⟩ | ⟨_,work',p⟩
      · simp [Task.heldWait,p] at held
      · simp [Task.heldWait,p] at held
      · simp only [Task.heldWait,p,Option.some.injEq] at held
        subst hw
        exact (operands updated _ here p).1
      · rw [noHeld work' p] at held; cases held
    · exact seedHeld _ _ _ ((other _ eq).symm.trans row) held
  · intro id t e hw row blk side
    by_cases eq : id = tid
    · subst id
      cases Option.some.inj (here.symm.trans row)
      have same : childExecutable u tid = childExecutable s tid := by
        simp only [childExecutable, u, here, found, Option.bind_some, space]
        exact rows.exe _
      rcases phase with ⟨v,p⟩ | ⟨code,p⟩ | ⟨w',p⟩ | ⟨_,work',p⟩ <;> rw [p] at blk <;> cases blk
      obtain ⟨_,_,reset,args⟩ := operands updated _ here p
      obtain ⟨a,c,pa⟩ := args (same ▸ side)
      exact ⟨a,reset,c,pa⟩
    · have was := (other _ eq).symm.trans row
      have sideS := scope was row ▸ side
      obtain ⟨oldArgs,oldReset,child⟩ := seed.blocked _ _ _ _ was blk sideS
      have apart : task.space ≠ t.space := separate_spaces inv mi (Ne.symm eq) found was
      have eqSpace : k.space? t.space = s.external.space? t.space := rows.peers _ (Ne.symm apart)
      exact ⟨waitArgs_of_space (s := withReturnFiles s k) (u := u) eqSpace rows.fs oldArgs,oldReset,child⟩
  · intro id t p row group i queued
    obtain ⟨p0,was,shared⟩ := rows.groups _ _ group
    by_cases eq : id = tid
    · subst id
      cases Option.some.inj (here.symm.trans row)
      rcases queued with mine | sh
      · rcases pending i mine with prior | pipe
        · exact stop.signals _ _ _ found (owner ▸ was) _ (.inl prior)
        · rw [pipe]; decide
      · exact stop.signals _ _ _ found (owner ▸ was) _ (.inr (by rw [← shared]; exact sh))
    · rcases queued with mine | sh
      · exact stop.signals _ _ _ ((other _ eq).symm.trans row) was i (.inl mine)
      · exact stop.signals _ _ _ ((other _ eq).symm.trans row) was i (.inr (by rw [← shared]; exact sh))
  · intro id t row
    by_cases eq : id = tid
    · subst id
      cases Option.some.inj (here.symm.trans row)
      exact ⟨robust.trans (stop.exitWork _ _ found).1,fun w e => (work w e).1⟩
    · exact stop.exitWork _ _ ((other _ eq).symm.trans row)

end ProvableZdr.Gate.Proof.Extra.KernelStop

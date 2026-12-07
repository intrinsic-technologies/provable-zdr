import ProvableZdr.Gate.Proof.Machine.Extra.ReplyCopy
import ProvableZdr.Gate.Proof.Machine.Extra.SocketInstallWait
import ProvableZdr.Gate.Proof.Machine.ChildPipe
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import ProvableZdr.Gate.Proof.Files.Dispatch

/-! `pipe2` copies the two descriptor numbers into its caller's memory, then installs a read
end and a write end of one new pipe and creates that pipe. Existing descriptions, sockets and
pipes keep their rows, so every retained wait keeps its endpoints. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace PipeReply

/-- What `pipe2` leaves: a copy into the caller's space, or that copy followed by two
descriptions of the pipe the call creates. -/
def Done (g : KernelData) (sid : AddressSpaceId) (u : KernelData) : Prop :=
  ReplyCopy.Frame g u sid ∨ ∃ (mid : KernelData) (caller : Task) (fd1 fd2 : DescriptorNumber)
      (f1 f2 : OpenFile) (flag : Bool),
    ReplyCopy.Frame g mid sid ∧ mid.currentTask? = some caller ∧
    f1.target = .pipe mid.freshPipe ∧ f2.target = .pipe mid.freshPipe ∧
    u = {(mid.installOpenFile caller.fileTable fd1 f1 flag).installOpenFile caller.fileTable fd2 f2 flag with
      pipes := ((mid.installOpenFile caller.fileTable fd1 f1 flag).installOpenFile caller.fileTable
        fd2 f2 flag).pipes.insert mid.freshPipe {}}

private def Lands (g : KernelData) (sid : AddressSpaceId) (op : SysM (BitVec 64)) : Prop :=
  ∀ {ctx last v}, ReplyCopy.Frame g ctx.kernel sid → op.run ctx = .ok (v, last) → Done g sid last.kernel

private theorem Lands.seq {g sid} {α : Type} {op : SysM α} {f : α → SysM (BitVec 64)}
    (first : Files.WriteActions.KernelKeeps (fun k => ReplyCopy.Frame g k sid) op)
    (rest : ∀ x, Lands g sid (f x)) : Lands g sid (op >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (first prior left) right

private theorem Lands.ret {g sid} (v : BitVec 64) : Lands g sid (pure v) := by
  rintro _ _ _ prior ⟨⟩; exact .inl prior

private theorem Lands.stop {g sid} (err : Stop) : Lands g sid (throw err) := by
  rintro _ _ _ _ ⟨⟩

private theorem Lands.abort {g sid} {α : Type} (err : Stop) (f : α → SysM (BitVec 64)) :
    Lands g sid ((throw err : SysM α) >>= f) := by
  rintro _ _ _ _ ⟨⟩

private theorem Lands.branch {g sid} (c : Prop) [Decidable c] (yes no : SysM (BitVec 64))
    (left : Lands g sid yes) (right : Lands g sid no) : Lands g sid (if c then yes else no) := by
  split <;> assumption

private theorem Lands.install {g sid} {f : Task → SysM (BitVec 64)}
    (rest : ∀ caller, ∀ {ctx last v}, ctx.kernel.currentTask? = some caller →
      ReplyCopy.Frame g ctx.kernel sid → (f caller).run ctx = .ok (v, last) → Done g sid last.kernel) :
    Lands g sid (getCurrentTask >>= f) := by
  intro ctx last v prior ran
  obtain ⟨caller, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrentTask got
  rw [same] at tail
  exact rest caller found prior tail

private theorem keep_read {g sid} {α : Type} {op : SysM α} (reads : Walk.Reads op) :
    Files.WriteActions.KernelKeeps (fun k => ReplyCopy.Frame g k sid) op := by
  intro ctx next value prior ran
  show ReplyCopy.Frame g next.kernel sid
  rw [reads ran]
  exact prior

private theorem keep_write {g} {task : Task} (active : g.currentTask? = some task) (addr bytes full) :
    Files.WriteActions.KernelKeeps (fun k => ReplyCopy.Frame g k task.space) (writeUserBytes addr bytes full) := by
  intro ctx last ok h ran
  rcases ForkHistory.writeUserBytes_effect ran with ⟨_,same⟩ | ⟨_,_,copied,_⟩
  · exact same ▸ h
  · exact h.copy active copied

set_option maxHeartbeats 1600000 in
/-- `pipe2` from a kernel in the caller's copy frame of `g`. -/
theorem pipe_done {g : KernelData} {task : Task} (active : g.currentTask? = some task)
    (fildes : BitVec 64) (flags : BitVec 32) {ctx last : Context} {v : BitVec 64}
    (prior : ReplyCopy.Frame g ctx.kernel task.space)
    (ran : (Pipe.create fildes flags).run ctx = .ok (v, last)) : Done g task.space last.kernel := by
  refine (?_ : Lands g task.space (Pipe.create fildes flags)) prior ran
  clear ran prior
  unfold Pipe.create
  -- lean-x86: `pipe2` first reads its allocation answer (`Pipe.Allocation.read`).
  repeat' (try dsimp only) <;> first
    | with_reducible refine Lands.seq (keep_read Walk.Reads.allocation) (fun _ => ?_)
    | with_reducible refine Lands.seq (keep_read Walk.Reads.table) (fun _ => ?_)
    | with_reducible refine Lands.seq (keep_read (Walk.Reads.limit _)) (fun _ => ?_)
    | with_reducible refine Lands.seq (keep_read Walk.Reads.getState) (fun _ => ?_)
    | with_reducible refine Lands.seq (keep_read Walk.Reads.answer) (fun _ => ?_)
    | with_reducible refine Lands.seq (keep_read (Walk.Reads.reservation ..)) (fun _ => ?_)
    | with_reducible refine Lands.seq (keep_write active ..) (fun _ => ?_)
    | with_reducible apply Lands.ret
    | with_reducible apply Lands.stop
    | with_reducible apply Lands.abort
    | with_reducible apply Lands.branch
    | split
  all_goals
    refine Lands.install (fun caller => ?_)
    intro ctx last v found prior ran
    have tail := Transfers.run_get_bind ran
    try dsimp only at tail
    simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind] at tail
    obtain ⟨_, c1, first, tail⟩ := run_bind_ok tail
    cases first
    obtain ⟨_, c2, second, tail⟩ := run_bind_ok tail
    cases second
    obtain ⟨_, c3, third, tail⟩ := run_bind_ok tail
    cases third
    cases tail
    exact .inr ⟨ctx.kernel, caller, _, _, _, _, _, prior, found, rfl, rfl, rfl⟩

theorem Done.noKvm {k g sid u} (done : Done g sid u) (growth : KernelFrame.Grows k g)
    (clean : VM.NoKvm k) : VM.NoKvm u := by
  rcases done with frame | ⟨mid,caller,fd1,fd2,f1,f2,flag,frame,_,t1,t2,rfl⟩
  · exact frame.noKvm growth clean
  · have base := frame.noKvm growth clean
    refine ⟨?_,base.vms⟩
    intro i f atFile o
    change ((mid.installOpenFile caller.fileTable fd1 f1 flag).installOpenFile caller.fileTable
      fd2 f2 flag).openFiles.openFiles.get? i = some f at atFile
    rw [openFiles_installOpenFile] at atFile
    split at atFile
    · cases atFile; rw [t2]; intro bad; cases bad
    · rw [openFiles_installOpenFile] at atFile
      split at atFile
      · cases atFile; rw [t1]; intro bad; cases bad
      · exact base.files _ _ atFile o

end PipeReply

private theorem keep_row {k : KernelData} {key f} (row : k.openFiles.openFiles.get? key = some f)
    (table fd file flag) : (k.installOpenFile table fd file flag).openFiles.openFiles.get? key = some f := by
  rw [openFiles_installOpenFile]
  have fresh : key ≠ k.freshOpenFile := by
    intro eq
    have missing := VM.freshOpenFile_get? k
    rw [← eq, row] at missing
    cases missing
  rw [if_neg fresh]
  exact row

private theorem insert_isSome {α : Type} (t : Std.TreeMap PipeId α compare) (key : PipeId) (x : α) {p : PipeId}
    (live : (t.get? p).isSome = true) : ((t.insert key x).get? p).isSome = true := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  split
  · rfl
  · simpa [Std.TreeMap.get?_eq_getElem?] using live

/-- New descriptions of a pipe that exists, and a pipe table that keeps every pipe, keep every
retained description, socket endpoint and wait. -/
theorem stop_of_new_pipe_files {h s} (stop : KernelStop h s) (only : OnlyVsockSockets s.external)
    (files : OpenFileTable) (pipes : Std.TreeMap PipeId LinuxUser.Pipe compare)
    (old : ∀ id f, s.external.openFiles.openFiles.get? id = some f → files.openFiles.get? id = some f)
    (new : ∀ id f, files.openFiles.get? id = some f →
      s.external.openFiles.openFiles.get? id = some f ∨ ∃ p, f.target = .pipe p ∧ (pipes.get? p).isSome = true)
    (kept : ∀ p, (s.external.pipes.get? p).isSome = true → (pipes.get? p).isSome = true) :
    KernelStop h {s with external := {s.external with openFiles := files, pipes := pipes}} := by
  let k := s.external
  let u : KernelState := {s with external := {s.external with openFiles := files, pipes := pipes}}
  change KernelStop h u
  have endpoint {id t w} (row : k.task? id = some t) (held : t.heldWait = some w)
      (key : OpenFileId) (mem : key ∈ w.references) :
      u.external.sockets.waitSocket? u.external.openFiles key = k.sockets.waitSocket? k.openFiles key := by
    obtain ⟨opened,seen,_⟩ := stop.held id t w row held key mem
    change k.sockets.waitSocket? files key = _
    unfold SocketTable.waitSocket?
    rw [old key opened seen, seen]
  refine ⟨stop.debug,stop.issue,?_,⟨?_,stop.sockets.2⟩,?_,?_,stop.signals,stop.exitWork,⟨?_,stop.ownership.2⟩⟩
  · intro id f row
    rcases new id f row with was | ⟨p,target,live⟩
    · have alive := stop.files id f was
      revert alive
      change (match f.target with
        | .pipe p => (k.pipes.get? p).isSome = true
        | .socket i => (k.socket? i).isSome = true
        | .epoll _ => False
        | _ => True) → (match f.target with
        | .pipe p => (pipes.get? p).isSome = true
        | .socket i => (k.socket? i).isSome = true
        | .epoll _ => False
        | _ => True)
      generalize f.target = target
      cases target <;> intro alive <;> first | exact kept _ alive | exact alive
    · change (match f.target with
        | .pipe p => (pipes.get? p).isSome = true
        | .socket i => (k.socket? i).isSome = true
        | .epoll _ => False
        | _ => True)
      rw [target]
      exact live
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ member
    have row : k.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have ok := List.all_eq_true.mp stop.sockets.1 (id,t) member
    cases held : t.heldWait with
    | none => simp [held]
    | some w =>
      cases w <;> simp only [held] at ok ⊢ <;> try rfl
      case socket sw =>
        obtain ⟨v,rfl⟩ := wait_vsock only ok
        exact vsock_valid_of_endpoints (k := k) (u := u.external) v (endpoint row held) ok
  · intro id t w row held key mem
    obtain ⟨f,seen,flags⟩ := stop.held id t w row held key mem
    exact ⟨f,old key f seen,flags⟩
  · intro id t e w row blocked scope
    -- main deleted `Socket.pendingError`, so `blocked` keeps no reset error (as in SocketInstallWait).
    obtain ⟨args,_,child,parent⟩ := stop.blocked id t e w row blocked scope
    exact ⟨waitArgs_of_space (s := s) rfl rfl args,trivial,child,parent⟩
  · intro sid sock f g x y live fx gy xt yt
    have back (key) (z : OpenFile) (row : files.openFiles.get? key = some z) (zt : z.target = .socket sid) :
        k.openFiles.openFiles.get? key = some z := by
      rcases new key z row with was | ⟨p,target,_⟩
      · exact was
      · rw [target] at zt; cases zt
    exact stop.ownership.1 sid sock f g x y live (back f x fx xt) (back g y gy yt) xt yt

/-- `pipe2` returns after its copy and, on success, two descriptions of a new pipe. -/
theorem pipe_reply_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 293 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have which : catalog.lookup 293 = some (Handler.returning fun raw =>
      growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) := rfl
  obtain ⟨v,mid,space,post,acted,returned,sweep,final⟩ := Files.dispatch_return which ran
  have kept : ∃ grown, KernelFrame.Grows s.external grown ∧
      PipeReply.Done grown call.task.space mid.kernel := by
    apply KernelFrame.stack_retries (Q := fun _ k => ∃ grown, KernelFrame.Grows s.external grown ∧
      PipeReply.Done grown call.task.space k) _ acted
    intro c last _ growth run
    exact ⟨_,growth,PipeReply.pipe_done (ReplyCopy.current_of_growth growth call) _ _ (.refl ..) run⟩
  obtain ⟨grown,growth,done⟩ := kept
  have clean := done.noKvm growth mi.pid1.noKvm
  change Kvm.releaseUnheld space mid = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rcases done with copied | ⟨m,caller,fd1,fd2,f1,f2,flag,frame,_,t1,t2,shape⟩
  · exact ReplyCopy.Frame.finish inv stop mi noStart call returned growth (final ▸ copied) finish
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have grownEq := CopyGrowth.kernel_after_growth growth
  have filesM : m.openFiles = s.external.openFiles := by
    have a := congrArg KernelData.openFiles frame.kernel
    have b := congrArg KernelData.openFiles grownEq
    exact a.trans b
  have pipesM : m.pipes = s.external.pipes := by
    have a := congrArg KernelData.pipes frame.kernel
    have b := congrArg KernelData.pipes grownEq
    exact a.trans b
  have socketsM : m.sockets = s.external.sockets := by
    have a := congrArg KernelData.sockets frame.kernel
    have b := congrArg KernelData.sockets grownEq
    exact a.trans b
  rw [shape] at final
  apply return_files_across_spaces stop mi noStart call returned growth _ _ _ _ finish
  · rw [final, frame.kernel]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro id
    rw [final]
    exact frame.exe id
  · intro id t e wait hit blocked
    have ne : tid ≠ id := by
      rintro rfl
      have same := Option.some.inj (found.symm.trans hit)
      exact Task.Phase.noConfusion (phase.symm.trans ((congrArg Task.phase same).trans blocked))
    rw [final]
    exact frame.peers _ (separate_spaces inv mi ne found hit)
  · have sockets : r.kernel.sockets = s.external.sockets := by rw [final]; exact socketsM
    have seed := stop_of_new_pipe_files stop mi.sockets r.kernel.openFiles r.kernel.pipes ?_ ?_ ?_
    · simpa only [withReturnFiles,sockets] using seed
    · intro id f row
      rw [final]
      exact keep_row (keep_row (k := m) (by rw [filesM]; exact row) caller.fileTable fd1 f1 flag)
        caller.fileTable fd2 f2 flag
    · intro id f row
      rw [final] at row ⊢
      change ((m.installOpenFile caller.fileTable fd1 f1 flag).installOpenFile caller.fileTable
        fd2 f2 flag).openFiles.openFiles.get? id = some f at row
      rw [openFiles_installOpenFile] at row
      split at row
      · cases row
        exact .inr ⟨_,t2,by simp [Std.TreeMap.get?_eq_getElem?]⟩
      · rw [openFiles_installOpenFile] at row
        split at row
        · cases row
          exact .inr ⟨_,t1,by simp [Std.TreeMap.get?_eq_getElem?]⟩
        · exact .inl (filesM ▸ row)
    · intro p live
      have live' : (m.pipes.get? p).isSome = true := by rw [pipesM]; exact live
      rw [final]
      exact insert_isSome ((m.installOpenFile caller.fileTable fd1 f1 flag).installOpenFile
        caller.fileTable fd2 f2 flag).pipes m.freshPipe {} live'

end ProvableZdr.Gate.Proof.Extra.KernelStop

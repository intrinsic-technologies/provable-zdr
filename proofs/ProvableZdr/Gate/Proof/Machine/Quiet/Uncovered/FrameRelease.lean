import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameRawLive
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4NativeHandlers
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentWriteReply
import ProvableZdr.Gate.Proof.Sub.KfFields.SendFirstFile
import ProvableZdr.Gate.Proof.Machine.Extra.RetryReferenceStep
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # A session write is completed before PID 1 runs again

On the serving tail (`serving_tail`), a PID-1 stream on the session socket comes from a `write`
to descriptor 1 (`Emits.streams`, `Pid1OutstandingWrite`). From that edge on PID 1 holds the
write (`Holds`): pending, or blocked with the session description as its first reference. Every
decision except PID 1's own reply or retry keeps its exact phase (the wait4 release frames of
`Extra.KernelStop`). Its own reply or retry either completes the write on the session peer
(`Done`, `FrameIdle.Completes` unfolded) or holds it again. At a frame CALL PID 1 runs, so some
edge from the stream on completes the write: `stream_done`.

Consumer: `frame_raw_quiet` (`FrameRawQuiet.lean`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.FrameRelease
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude

/-- `FrameIdle.Completes installed z`, unfolded: PID 1 completes a write on the session peer. -/
def Done (z : Edge) : Prop :=
  ∃ c n, z.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ c.result = some n ∧
    (z.call.bind (z.callFile ·)).bind (installed.vsock.peer z.before) = some (3,5000)

/-- PID 1 holds the session write `entry`: pending, or blocked with the session description as
its first reference. -/
def Holds (ch : SessionFd) (entry : SyscallEntry) (s : KernelState) : Prop :=
  ∃ task, s.external.task? pid1 = some task ∧
    (task.phase = .syscall entry ∨
      ∃ wait, task.phase = .blocked entry wait ∧ wait.references.head? = some ch.ofd)

/-- A `write` to descriptor 1. -/
def SessionWrite (entry : SyscallEntry) : Prop :=
  Engine.syscallNumber entry.context = 1 ∧
    ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 1

/-- The state before the first edge of a list, or `s` at its end. -/
def stateAt (s : KernelState) : List Edge → KernelState
  | [] => s
  | x :: _ => x.before

/-- A copy of `Contracts.Reply.file_lookup` (private in `ForwardDescriptor.lean`). -/
theorem call_file (z : Edge) (c : Call) :
    z.callFile c = (callFileId z c).bind z.before.external.openFiles.openFiles.get? := by
  cases dec : z.decision <;>
    simp [Edge.callFile,callFileId,dec,descriptorId,LinuxUserPrelude.descriptorFile?,Option.bind_assoc] <;> rfl

/-- A call on the session description has the session peer. -/
theorem peer_of {z : Edge} {c : Call} {ch : SessionFd} (live : ch.live installed z.before)
    (call : z.call = some c) (id : callFileId z c = some ch.ofd) :
    (z.call.bind (z.callFile ·)).bind (installed.vsock.peer z.before) = some (3,5000) := by
  obtain ⟨_, file, opened, _, peer⟩ := live
  simp only [call, Option.bind_some, call_file, id, opened, peer]

/-- A completed PID-1 write on the session description. -/
theorem done_of {z : Edge} {c : Call} {ch : SessionFd} (live : ch.live installed z.before)
    (call : z.call = some c) (tid : c.tid = pid1) (nr : c.nr = 1) (res : c.result.isSome = true)
    (id : callFileId z c = some ch.ofd) : Done z := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp res
  exact ⟨c, n, call, tid, nr, hn, peer_of live call id⟩

/-- The source facts after an edge of the history. -/
theorem after_src {h s w pre x tail} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (split : h = pre ++ x :: tail) :
    ∃ c, Invariant installed (pre ++ [x]) x.after c ∧ SourceFacts (pre ++ [x]) x.after := by
  obtain ⟨c, after⟩ := FrameRawLive.inv_after inv split
  refine ⟨c, after, ?_⟩
  obtain ⟨_, path⟩ := CallSetup.last_segment (e := x) (split ▸ inv.reached)
  cases tail with
  | nil =>
    have last : x.after = s := by cases path; rfl
    rw [last]
    simpa [split] using src
  | cons nxt rest =>
    have eqAfter : x.after = nxt.before := by cases path; rfl
    rw [eqAfter]
    exact Sub.Kept.src_prefix src (pre := pre ++ [x]) (e := nxt) (tail := rest) (by simp [split])

/-- After a framed step from a phase carrying `entry`, PID 1 runs or is parked, or still carries
`entry` pending or blocked. -/
theorem after_phase {s u : KernelState} {entry : SyscallEntry} {old new : Task}
    (frame : Coverage.CtxFrame s u) (was : s.external.task? pid1 = some old)
    (carries : old.phase = .syscall entry ∨ ∃ w, old.phase = .blocked entry w)
    (now : u.external.task? pid1 = some new) (good : GoodPhase new.phase)
    (untrapped : ∀ trap, new.phase ≠ .trapped trap) :
    new.phase = .user ∨ (∃ ctx, new.phase = .parked ctx) ∨ new.phase = .syscall entry ∨
      ∃ w, new.phase = .blocked entry w := by
  obtain ⟨prior, row, kept | ⟨sel, _⟩⟩ := frame.task new now
  · cases Option.some.inj (row.symm.trans was)
    cases ph : new.phase with
    | user => exact .inl rfl
    | parked ctx => exact .inr (.inl ⟨ctx, rfl⟩)
    | syscall e' =>
      rw [ph] at kept
      simp only [Coverage.PhaseKept] at kept
      rcases kept with k | ⟨w, k⟩ <;> rcases carries with c | ⟨w', c⟩ <;> rw [c] at k <;> cases k
      all_goals exact .inr (.inr (.inl rfl))
    | blocked e' w' =>
      rw [ph] at kept
      simp only [Coverage.PhaseKept] at kept
      rcases kept with ⟨w, k⟩ | ⟨k, _⟩ <;> rcases carries with c | ⟨w'', c⟩ <;> rw [c] at k <;> cases k
      all_goals exact .inr (.inr (.inr ⟨w', rfl⟩))
    | trapped t => exact (untrapped t ph).elim
    | _ => rw [ph] at good; exact False.elim good
  · exfalso
    have user := sel.2
    rw [was] at user
    rcases carries with c | ⟨w, c⟩ <;> simp [c, Task.Phase.isUser] at user

/-- PID 1's reply on a pending session write that leaves it blocked names the session
description first (`PipeWaitSlots.write_reply`, socket branch). -/
theorem reply_head {h s w a u es task entry next wait} {ch : SessionFd}
    (inv : Invariant installed h s w) (mi : MachineInv s) (live : ch.live installed s) (one : ch.fd = 1)
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (pend : task.phase = .syscall entry) (write : SessionWrite entry)
    (step : Engine.step P s (.reply a) = .next u es)
    (now : u.external.task? pid1 = some next) (blk : next.phase = .blocked entry wait) :
    wait.references.head? = some ch.ofd := by
  obtain ⟨call, atCall, same, issued⟩ := pendingSyscall?_of cur found pend
  obtain ⟨r, ran0, done_⟩ := Contracts.Attempt.reply_exec atCall (same ▸ mi.seccomp _ _ found) step
  obtain ⟨handled, noExec⟩ := Pid1Phase.handler_kept inv mi atCall ran0
  have blocked := CallPolicy.completionBlocked done_ handled.2.1 ⟨handled.2.2, noExec rfl⟩ now blk
  have ran := ran0
  rw [issued, write.1] at ran
  obtain ⟨slot, file, opened, sock, _⟩ := live
  rw [one] at slot
  simp only [descriptorId, found, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at slot
  obtain ⟨table, tabled, desc, slotD, eq⟩ := slot
  have present : s.external.openFiles.openFiles.get? desc.openFileId = some file := by rw [eq]; exact opened
  let d : Syscalls.Files.DescriptorContext s.external table := ⟨1, desc, file, slotD, present⟩
  have current : s.external.currentFileTable? = some table := by
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?, cur, found, Option.bind_some] using tabled
  have target := FrameRawLive.socket_target sock
  rcases Sub.KfFields.ParentSession.blocking_target d write.2 current
    (ChildCases.callerTargets mi call) ran blocked with ⟨_, pipe⟩ | ⟨_, sockT⟩
  · change file.target = _ at pipe
    rw [target] at pipe
    cases pipe
  · obtain ⟨b, _, _, row, ph, it, rfl, id⟩ := Sub.KfFields.ParentSession.completed_park blocked
      (Sub.KfFields.ParentSession.socket_write_park d write.2 current sockT mi.sockets ran blocked) done_
    cases Option.some.inj (now.symm.trans row)
    cases (Task.Phase.blocked.inj (blk.symm.trans ph)).2
    rw [← eq]
    exact congrArg some id

/-- One edge of the serving tail completes a held session write, or holds it again. -/
theorem release_step {h s w pre z tail} {ch : SessionFd} {entry : SyscallEntry}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (split : h = pre ++ z :: tail)
    (live : ch.live installed z.before) (one : ch.fd = 1) (write : SessionWrite entry)
    (old : Holds ch entry z.before) : Done z ∨ Holds ch entry z.after := by
  obtain ⟨_, prior⟩ := Sub.Pid1FdSources.inv_at inv split
  have source := Sub.Kept.src_prefix src split
  have step := Sub.Pid1FdSources.step_at inv split
  obtain ⟨_, post, sourceAfter⟩ := after_src inv src split
  have mi := source.machine
  obtain ⟨task, found, ph⟩ := old
  obtain ⟨next, now, _⟩ := sourceAfter.machine.pid1.pid1Process.task
  have good := (sourceAfter.machine.pid1.settled _ now).phase
  have untr := (Sub.KfFields.TaskPhases.of_source post sourceAfter).untrapped pid1 next now
  have nr1 : (Engine.syscallNumber entry.context).toNat = 1 := by rw [write.1]; rfl
  obtain ⟨s0, d, u, es⟩ := z
  dsimp only at live found ph step now good untr ⊢
  by_cases cur : s0.external.current = some pid1
  · obtain pend : task.phase = .syscall entry := by
      rcases ph with pend | ⟨wait, blk, _⟩
      · exact pend
      · obtain ⟨_, procs⟩ := mi.procs
        exact absurd cur (Procs.blocked_off_current procs.tasks found blk)
    by_cases rep : ∃ a, d = .reply a
    · obtain ⟨a, rfl⟩ := rep
      obtain ⟨call, atCall, _, issued⟩ := pendingSyscall?_of cur found pend
      have callFile (c : Call) (tid : c.tid = pid1) (args : c.args = Engine.syscallArguments entry.context) :
          callFileId ⟨s0, .reply a, u, es⟩ c = some ch.ofd := by
        obtain ⟨slot, _⟩ := live
        show descriptorId s0 c.tid (c.args.arg1.setWidth 32).toNat = some ch.ofd
        rw [tid, args, write.2, ← one]
        exact slot
      rcases after_phase (Pid1Phase.reply prior mi step) found (.inl pend) now good untr with
        user | ⟨ctx, parked⟩ | pend' | ⟨w', blk'⟩
      · left
        exact done_of (c := ⟨pid1, (Engine.syscallNumber entry.context).toNat,
          Engine.syscallArguments entry.context, some ((Machine.ThreadContext.capture u).get .rax).toInt⟩)
          live (by simp [Edge.call, cur, atCall, issued, now, user, pure, bind, Option.bind]) rfl nr1 rfl
          (callFile _ rfl rfl)
      · left
        exact done_of (c := ⟨pid1, (Engine.syscallNumber entry.context).toNat,
          Engine.syscallArguments entry.context, some (ctx.get .rax).toInt⟩)
          live (by simp [Edge.call, cur, atCall, issued, now, parked, pure, bind, Option.bind]) rfl nr1 rfl
          (callFile _ rfl rfl)
      · exact .inr ⟨next, now, .inl pend'⟩
      · exact .inr ⟨next, now, .inr ⟨w', blk',
          reply_head prior mi live one cur found pend write step now blk'⟩⟩
    · obtain ⟨_, unchanged, _⟩ := CallSetup.pending_nonreply_frame cur found pend
        (fun a eq => rep ⟨a, eq⟩) step
      exact .inr ⟨task, unchanged, .inl pend⟩
  · rcases ph with pend | ⟨wait, blk, head⟩
    · exact absurd ((Sub.KfFields.TaskPhases.of_source prior source).pending pid1 task entry found pend) cur
    have saved : Extra.KernelStop.entryOf task.phase = some entry := by rw [blk]; rfl
    have keep (eq : (u.external.task? pid1).map Task.phase = (s0.external.task? pid1).map Task.phase) :
        Holds ch entry u := by
      rw [found, Option.map_some, blk] at eq
      obtain ⟨next', now', phase'⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨next', now', .inr ⟨wait, phase', head⟩⟩
    cases d with
    | run i => exact .inr (keep (Extra.KernelStop.run_peer_phase mi cur step))
    | schedule tid => exact .inr (keep (Extra.KernelStop.schedule_saved_phase mi found saved step))
    | network id v =>
      obtain ⟨tasks, _⟩ := network_child_tables step
      exact .inr (keep (by simp only [KernelData.task?, tasks]))
    | trigger _ _ => exact (KernelFrame.accepted mi step).elim
    | externalPipeEnd _ => external_pipe_end
    | reapExternal _ => exact (KernelFrame.accepted mi step).elim
    | reply a =>
      have handlers : Extra.KernelStop.Wait4Handler.All := Extra.KernelStop.Wait4Handler.native_handlers
      have sig := (Extra.KernelStop.wait4_history_of_handlers handlers prior source).1
      exact .inr (keep ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges
        ProvableZdr.Gate.Proof.Extra.KernelStop.peer_reply_phase) handlers prior source sig cur step))
    | resume tid a =>
      by_cases parent : tid = pid1
      · subst tid
        have callFile (c : Call) : callFileId ⟨s0, .resume pid1 a, u, es⟩ c = some ch.ofd := by
          simp [callFileId, found, Task.heldWait, blk, head]
        rcases after_phase (Pid1Phase.resume prior mi step) found (.inr ⟨wait, blk⟩) now good untr with
          user | ⟨ctx, parked⟩ | pend' | ⟨w', blk'⟩
        · left
          exact done_of (c := ⟨pid1, (Engine.syscallNumber entry.context).toNat,
            Engine.syscallArguments entry.context, some ((Machine.ThreadContext.capture u).get .rax).toInt⟩)
            live (by simp [Edge.call, found, blk, now, user, pure, bind, Option.bind]) rfl nr1 rfl
            (callFile _)
        · left
          exact done_of (c := ⟨pid1, (Engine.syscallNumber entry.context).toNat,
            Engine.syscallArguments entry.context, some (ctx.get .rax).toInt⟩)
            live (by simp [Edge.call, found, blk, now, parked, pure, bind, Option.bind]) rfl nr1 rfl
            (callFile _)
        · exact .inr ⟨next, now, .inl pend'⟩
        · have ref := (Extra.KernelStop.pid1_retry_references mi found blk step now blk').1
          exact .inr ⟨next, now, .inr ⟨w', blk', ref ▸ head⟩⟩
      · exact .inr (keep (Extra.KernelStop.PeerWait.resume_phase mi parent step))

/-- A held session write is completed on the remaining edges before PID 1 runs at `s`. -/
theorem release_chain {h s w} {ch : SessionFd} {entry : SyscallEntry}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (one : ch.fd = 1) (write : SessionWrite entry) :
    ∀ (b g : List Edge), h = g ++ b → (∀ a x c, b = a ++ x :: c → ch.live installed x.before) →
      Holds ch entry (stateAt s b) → ∃ z ∈ b, Done z := by
  intro b
  induction b with
  | nil =>
    intro g _ _ held
    exfalso
    obtain ⟨task, found, ph⟩ := held
    change s.external.task? pid1 = some task at found
    have user := sel.2
    change (s.external.task? pid1).any (fun t => t.phase.isUser) = true at user
    rw [found] at user
    rcases ph with c | ⟨w, c, _⟩ <;> simp [c, Task.Phase.isUser] at user
  | cons x rest ih =>
    intro g split lives held
    rcases release_step inv src split (lives [] x rest rfl) one write held with done | next
    · exact ⟨x, List.mem_cons_self .., done⟩
    · have path := (CallSetup.last_segment (e := x) (split ▸ inv.reached)).2
      have state : x.after = stateAt s rest := by
        cases rest with
        | nil => cases path; rfl
        | cons y more => cases path; rfl
      obtain ⟨z, mem, done⟩ := ih (g ++ [x]) (by simp [split])
        (fun a y c eq => lives (x :: a) y c (by simp [eq])) (state ▸ next)
      exact ⟨z, List.mem_cons_of_mem _ mem, done⟩


set_option quotPrecheck false
local notation "AppendOps" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append
local notation "ValidBefore" => privconst% ProvableZdr.Gate.Contracts.Reply.SessionPackets ProvableZdr.Gate.Contracts.Reply.valid_before_ops

/-- On the serving tail, a stream is PID 1's, on the session socket. -/
theorem session_stream {g : List Edge} {y : Edge} {ch : SessionFd} {id bs}
    (sockets : (socketHistory installed (history g)).valid = true)
    (sockets' : (socketHistory installed (history (g ++ [y]))).valid = true)
    (routed : Routed ch g) (stream : SocketOp.stream id bs ∈ y.events.filterMap installed.vsock.output) :
    y.actor = some pid1 ∧ id = ch.socket := by
  obtain ⟨connected, live0, two⟩ := Contracts.Wire.SocketRoute.live_session_socket installed g sockets routed
  rw [AppendOps] at sockets'
  have same := FrameRawLive.acquire_same installed _ y live0 two (ValidBefore y _ _ sockets')
  rw [same] at sockets'
  obtain ⟨chunks, closed, who, ops⟩ := FrameRawLive.edge_ops y _ _ ch.socket live0 connected two sockets'
  rw [ops] at stream
  refine ⟨?_, ?_⟩
  · rcases who with none | actor
    · rw [ops] at none
      cases chunks with
      | nil => cases closed <;> simp at stream
      | cons x xs => simp at none
    · exact actor
  · rcases List.mem_append.mp stream with inMap | inClose
    · obtain ⟨x, _, eqx⟩ := List.mem_map.mp inMap
      injection eqx with idEq _
      exact idEq.symm
    · cases closed <;> simp at inClose

/-- A stream at a serving edge: PID 1 holds a session write at its source. -/
theorem stream_holds {h s w pre y tail v} {ch : SessionFd} {id bs}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (split : h = pre ++ y :: tail)
    (edge : SessionOutputs.ServingEdge pre y.before v y.decision y.after y.events ch)
    (routed : Routed ch pre)
    (stream : SocketOp.stream id bs ∈ y.events.filterMap installed.vsock.output) :
    ∃ entry, SessionWrite entry ∧ Holds ch entry y.before := by
  obtain ⟨_, after⟩ := FrameRawLive.inv_after inv split
  obtain ⟨actor, rfl⟩ := session_stream edge.inv.endpoint.channels.sockets after.endpoint.channels.sockets
    routed stream
  have valid := after.endpoint.monitor
  have source := Sub.Kept.src_prefix src split
  have mi := source.machine
  obtain ⟨c, file, seen, tid, fileAt⟩ := Contracts.Reply.stream_file valid actor stream
  have target := Contracts.Reply.stream_target valid seen fileAt stream
  obtain ⟨c', seen', one⟩ := (servingOutputs edge actor).streams _ bs stream
  cases Option.some.inj (seen.symm.trans seen')
  obtain ⟨_, chFile, chOpened, chSock, _⟩ := edge.before
  have chTarget := FrameRawLive.socket_target chSock
  -- the number and descriptor of a write whose call file is the session socket
  have number {entry : SyscallEntry} (nr : c.nr = (Engine.syscallNumber entry.context).toNat) :
      Engine.syscallNumber entry.context = 1 := BitVec.eq_of_toNat_eq (nr.symm.trans one)
  have slot {target' : OpenTarget} {n : Nat} (tgt : Pid1WriteTargetAt n target')
      (kind : target' = .socket ch.socket) : n = 1 :=
    Classical.byContradiction fun ne => tgt.2.2.2 ne ch.socket kind
  cases dec : y.decision with
  | reply a =>
    obtain ⟨ref, _, nr, args, _⟩ := Contracts.Attempt.call_reply dec seen
    obtain ⟨_, found0, phase⟩ := pendingSyscall_lookup ref
    have found : y.before.external.task? pid1 = some ref.task := by rw [← tid]; exact found0
    have nr1 := number nr
    obtain ⟨ofd, target', view, tgt⟩ := mi.fds.writePending (number :=
      ((Engine.syscallArguments ref.entry.context).arg1.setWidth 32).toNat) ⟨ref.task, found, phase, nr1, rfl⟩
    obtain ⟨_, file', fileAt', kind⟩ := view.reply dec found phase tid (by rw [args])
    cases Option.some.inj (fileAt.symm.trans fileAt')
    exact ⟨ref.entry, ⟨nr1, slot tgt (kind.symm.trans target)⟩, ref.task, found, .inl phase⟩
  | resume t a =>
    obtain ⟨tidEq, task, entry, wait, found, blk, nr, args, _⟩ := Contracts.Attempt.call_resume dec seen
    rw [tid] at tidEq
    subst tidEq
    have nr1 := number nr
    have held : (callFileId y c).bind y.before.external.openFiles.openFiles.get? = some file := by
      rw [← call_file]; exact fileAt
    have heldId : callFileId y c = wait.references.head? := by
      simp [callFileId, dec, found, Task.heldWait, blk]
    rw [heldId] at held
    cases hh : wait.references.head? with
    | none => rw [hh] at held; cases held
    | some ofdH =>
      rw [hh, Option.bind_some] at held
      obtain ⟨ofd, target', view, tgt⟩ := mi.fds.writeBlocked ⟨task, wait, ofdH, found, blk, nr1, hh⟩
      cases Option.some.inj ((view.blocked task wait found blk).symm.trans hh)
      obtain ⟨file'', opened'', kind⟩ := view.opened
      cases Option.some.inj (held.symm.trans opened'')
      have usable : (y.before.external.socket? ch.socket).isSome = true := by
        have u := source.extra.stop.files ch.ofd chFile chOpened
        rw [chTarget] at u
        exact u
      obtain ⟨sock, hs⟩ := Option.isSome_iff_exists.mp usable
      have same := source.extra.stop.ownership.1 ch.socket sock ofdH ch.ofd file chFile hs held chOpened
        target chTarget
      exact ⟨entry, ⟨nr1, slot tgt (kind.symm.trans target)⟩, task, found, .inr ⟨wait, blk, same ▸ hh⟩⟩
  | run _ | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ =>
    simp [Edge.call, dec] at seen

/-- At a frame CALL: the boot prefix ends at the ingress edge `e` with an empty session stream and
the monitor in `.attest`; every later edge appends its counted bytes; and from every later stream
on, some edge completes a session write. -/
theorem tail_release {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites) :
    ∃ pre e tail, h = pre ++ e :: tail ∧ rawAt installed (pre ++ [e]) = .empty ∧
      (monAt installed pre).session.phase = .attest ∧
      (∀ a y b, tail = a ++ y :: b → (monAt installed (pre ++ e :: a ++ [y])).valid = true →
        rawAt installed (pre ++ e :: a ++ [y]) =
          rawAt installed (pre ++ e :: a) ++ FrameRawLive.counted installed y) ∧
      ∀ a y b, tail = a ++ y :: b → ∀ id bs,
        SocketOp.stream id bs ∈ y.events.filterMap installed.vsock.output → ∃ z ∈ y :: b, Done z := by
  obtain ⟨pre,e,tail,ch,cut,⟨j,dec⟩,sel0,pc,one,_,_,_,_,_,edges⟩ :=
    serving_tail activationRoute servingOutputs inv src sel (frame_on_row inv src sel run on target)
  obtain ⟨_,prior⟩ := Sub.Pid1FdSources.inv_at inv cut
  have source0 := Sub.Kept.src_prefix src cut
  have pcNat : e.before.RIP.toNat = 0x400b56 := by rw [pc]; rfl
  have boot := BootSite.ingress_state prior source0 sel0 pcNat
  have step0 : Engine.step P e.before (.run j) = .next e.after e.events := by
    rw [← dec]; exact Sub.Pid1FdSources.step_at inv cut
  have quiet0 : e.events.filterMap installed.vsock.output = [] :=
    SessionOutputs.run_quiet source0.machine step0 (by simpa [Edge.actor] using sel0.1)
  refine ⟨pre, e, tail, cut, ?_, boot.phase, ?_, ?_⟩
  · rw [FrameRawLive.raw_quiet_edge quiet0]; exact boot.session
  · intro a y b eq valid
    obtain ⟨⟨_, edge⟩, routed⟩ := edges a y b eq
    have split : h = (pre ++ e :: a) ++ y :: b := by rw [cut, eq]; simp
    obtain ⟨_, after⟩ := FrameRawLive.inv_after inv split
    exact FrameRawLive.raw_step edge.inv.endpoint.channels.sockets after.endpoint.channels.sockets routed
      edge.before valid
  · intro a y b eq id bs stream
    obtain ⟨⟨_, edge⟩, routed⟩ := edges a y b eq
    have split : h = (pre ++ e :: a) ++ y :: b := by rw [cut, eq]; simp
    obtain ⟨entry, write, held⟩ := stream_holds inv src split edge routed stream
    refine release_chain inv src sel one write (y :: b) (pre ++ e :: a) split ?_ held
    intro a' x c eq'
    obtain ⟨⟨_, edge'⟩, _⟩ := edges (a ++ a') x c (by rw [eq, eq']; simp)
    exact edge'.before

/-- `frame_raw_quiet` with `FrameIdle.Sends`, `FrameIdle.Completes` and `FrameIdle.peerOf`
unfolded: after the last send reset before a frame CALL, the session stream is unchanged and no
counted stream carries a byte. -/
theorem raw_quiet {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    {g post} (split : h = g ++ post)
    (sending : ∀ a b, post = a ++ b → ∃ f nx, (monAt installed (g ++ a)).session.phase = .sending f nx)
    (noSent : ∀ y ∈ post, ¬ Done y) :
    rawAt installed h = rawAt installed g ∧
    ∀ y ∈ post, ∀ id bs, SocketOp.stream id bs ∈ y.events.filterMap installed.vsock.output →
      (y.call.bind (y.callFile ·)).bind (installed.vsock.peer y.before) = some (3,5000) →
        bs = .empty := by
  obtain ⟨pre, e, tail, cut, _, attest, steps, release⟩ := tail_release inv src sel run on target
  obtain ⟨a0, hg, htail⟩ : ∃ a0, g = pre ++ e :: a0 ∧ tail = a0 ++ post := by
    have eq : g ++ post = pre ++ e :: tail := split.symm.trans cut
    rcases List.append_eq_append_iff.mp eq with ⟨a', hpre, hpost⟩ | ⟨c', hg, htail⟩
    · exfalso
      obtain ⟨f, nx, ph⟩ := sending a' (e :: tail) hpost
      rw [← hpre, attest] at ph
      cases ph
    · cases c' with
      | nil =>
        exfalso
        obtain ⟨f, nx, ph⟩ := sending [] post (by simp)
        rw [List.append_nil, hg, List.append_nil, attest] at ph
        cases ph
      | cons x a0 =>
        simp only [List.cons_append, List.cons.injEq] at htail
        obtain ⟨rfl, htail⟩ := htail
        exact ⟨a0, hg, htail⟩
  have silent : ∀ y ∈ post, ∀ id bs, SocketOp.stream id bs ∉ y.events.filterMap installed.vsock.output := by
    intro y mem id bs stream
    obtain ⟨p1, p2, hp⟩ := List.append_of_mem mem
    obtain ⟨z, zmem, done⟩ := release (a0 ++ p1) y p2 (by rw [htail, hp]; simp) id bs stream
    have inPost : z ∈ post := by
      rw [hp]
      exact List.mem_append_right _ zmem
    exact noSent z inPost done
  refine ⟨?_, fun y mem id bs stream _ => (silent y mem id bs stream).elim⟩
  suffices prefixes : ∀ n (p q : List Edge), p.length = n → post = p ++ q →
      rawAt installed (g ++ p) = rawAt installed g by
    rw [split]
    exact prefixes _ post [] rfl (by simp)
  intro n
  induction n with
  | zero =>
    intro p q len _
    rw [List.eq_nil_of_length_eq_zero len, List.append_nil]
  | succ n ih =>
    intro p q len hq
    have ne : p ≠ [] := by rintro rfl; simp at len
    obtain ⟨p, y, rfl⟩ : ∃ p' y, p = p' ++ [y] :=
      ⟨p.dropLast, p.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    have plen : p.length = n := by simpa using len
    have mem : y ∈ post := by rw [hq]; simp
    have whole : h = (pre ++ e :: (a0 ++ p)) ++ y :: q := by rw [split, hq, hg]; simp
    obtain ⟨_, after⟩ := FrameRawLive.inv_after inv whole
    have step := steps (a0 ++ p) y q (by rw [htail, hq]; simp) after.endpoint.monitor
    have counted : FrameRawLive.counted installed y = .empty := by
      unfold FrameRawLive.counted
      split
      · rw [List.filterMap_eq_nil_iff.mpr (fun op opMem => ?_)]
        · rfl
        · cases op with
          | stream id bs => exact (silent y mem id bs opMem).elim
          | _ => rfl
      · rfl
    have shape : g ++ (p ++ [y]) = pre ++ e :: (a0 ++ p) ++ [y] := by rw [hg]; simp
    rw [shape, step, counted, ByteArray.append_empty]
    have back : pre ++ e :: (a0 ++ p) = g ++ p := by rw [hg]; simp
    rw [back]
    exact ih p (y :: q) plen (by rw [hq]; simp)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.FrameRelease

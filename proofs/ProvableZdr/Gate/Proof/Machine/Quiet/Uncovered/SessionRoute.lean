import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.SessionOutputsKernel
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.SessionOutputsSeed
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.BootSite

/-! # The serving socket's route

`session_route` is the `channel` input of `frame_of_evidence` at the five frame CALLs (DOC
`0x400d8b`, READY `0x400e66`, REP `0x400f7d`, FAIL `0x40107b`/`0x40116a`). The RDI descriptor names a
live session socket, and the observed channel routes that socket to port 5000.

* At the boot ingress `0x400b56` the route holds (`ActivationRoute`, per-PC).
* The channel fold drops a route entry only on a PID-1 close of its id (`SessionRoute.lookup_edge`).
* `session_fd`'s walk keeps the session descriptor live along the serving path. The activation edge
  is an instruction (`SessionOutputs.run_quiet`), and a later edge that keeps the session descriptor
  live emits no PID-1 close of its socket (`SessionOutputs.ServingOutputs`, `Emits.noClose`).

`session_route_of` is proved from `ActivationRoute` and `ServingOutputs`. `session_route`
instantiates them with `activationRoute` (the boot ledger at the ingress, `BootSite.lean`) and the
per-number catalog `servingOutputs` (`SessionOutputsKernel.lean`, `SessionOutputsSeed.lean`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census KfSigkill.ConfigFd

namespace SessionRoute

/-- Removing the entries of another id keeps a lookup. -/
theorem lookup_filter {xs : List (Nat × Nat)} {id j : Nat} (ne : id ≠ j) :
    (xs.filter fun p => p.1 != j).lookup id = xs.lookup id := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k, v⟩ := a
    by_cases kj : k = j
    · subst kj
      have miss : (id == k) = false := beq_eq_false_iff_ne.mpr ne
      simp [List.filter, List.lookup, miss, ih]
    · have keep : (k != j) = true := bne_iff_ne.mpr kj
      simp only [List.filter, keep, List.lookup]
      split <;> simp_all

/-- One observed operation keeps a route entry unless it is a PID-1 close of that id. -/
theorem lookup_snoc (xs : List (Option Tid × SocketOp)) (x : Option Tid × SocketOp) {id port : Nat}
    (old : (channels xs).active.lookup id = some port) (keep : x ≠ (some pid1, .close id)) :
    (channels (xs ++ [x])).active.lookup id = some port := by
  unfold channels at old ⊢
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ _ xs = s at old ⊢
  obtain ⟨t, op⟩ := x
  cases op with
  | connect j cid p toHost =>
    dsimp only
    split
    · exact old
    · rename_i fresh
      by_cases same : id = j
      · subst same
        simp [old] at fresh
      · simp [List.lookup, beq_eq_false_iff_ne.mpr same, old]
  | stream j bs =>
    dsimp only
    split
    · exact old
    · split <;> exact old
  | close j =>
    dsimp only
    split
    · rename_i cond
      have pid : t = some pid1 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at cond
        exact cond.1
      have ne : id ≠ j := fun eq => keep (by rw [pid, eq])
      rw [lookup_filter ne]
      exact old
    · exact old
  | shutdown j => exact old
  | other => exact old

/-- Operations without a PID-1 close of an id keep its route entry. -/
theorem lookup_append (xs ys : List (Option Tid × SocketOp)) {id port : Nat}
    (old : (channels xs).active.lookup id = some port) (keep : (some pid1, .close id) ∉ ys) :
    (channels (xs ++ ys)).active.lookup id = some port := by
  induction ys generalizing xs with
  | nil => simpa using old
  | cons y ys ih =>
    have next := lookup_snoc xs y old (fun eq => keep (by rw [← eq]; simp))
    simpa using ih (xs ++ [y]) next (fun mem => keep (List.mem_cons_of_mem _ mem))

/-- The observed operations of one more edge. -/
theorem out_snoc (h : List Edge) (e : Edge) :
    vsockOut installed.vsock (history (h ++ [e])) =
      vsockOut installed.vsock (history h) ++
        (e.events.filterMap installed.vsock.output).map (e.actor, ·) := by
  simp [vsockOut, List.flatMap_append]

/-- An edge without a PID-1 close of an id keeps its route entry. -/
theorem lookup_edge {h : List Edge} {e : Edge} {id port : Nat}
    (old : (channels (vsockOut installed.vsock (history h))).active.lookup id = some port)
    (keep : e.actor = some pid1 → SocketOp.close id ∉ e.events.filterMap installed.vsock.output) :
    (channels (vsockOut installed.vsock (history (h ++ [e])))).active.lookup id = some port := by
  rw [out_snoc]
  refine lookup_append _ _ old ?_
  intro mem
  obtain ⟨op, opmem, eq⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at eq
  exact keep eq.1 (eq.2 ▸ opmem)

end SessionRoute

/-- Per-PC fact at the boot ingress `0x400b56`: the live descriptor in R15 names a socket that the
observed channel routes to port 5000.

Proved by `activationRoute`: the boot ledger's `BootState.ingress` at this selected PC (site
`.boot` by `BootSite.open_site`, T49's `openSite` from the source facts) gives a live `ch'` with
`((s.regValue .r15).setWidth 32).toNat = ch'.fd` and `(Boot.Stage.sessionConnected ch'.socket).Holds h`,
whose channel record is `{active := [(ch'.socket, 5000)], ..}`. The same descriptor at `s` gives
`ch'.socket = ch.socket`. -/
def ActivationRoute : Prop :=
  ∀ {h s w} {ch : SessionFd}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400b56 → ch.live installed s → ((s.regValue .r15).setWidth 32).toNat = ch.fd →
    (channels (vsockOut installed.vsock (history h))).active.lookup ch.socket = some 5000

/-- The route of `ch` in the observed channel at a history. -/
abbrev Routed (ch : SessionFd) (h : List Edge) : Prop :=
  (channels (vsockOut installed.vsock (history h))).active.lookup ch.socket = some 5000

/-- The serving tail: `h` splits at the boot ingress edge `e` (`0x400b56`). The session descriptor
`ch` (slot 1) is live from `e` on, and every later edge is a `SessionOutputs.ServingEdge` whose source
prefix routes `ch`'s socket to port 5000. -/
theorem serving_tail (activation : ActivationRoute) (outputs : SessionOutputs.ServingOutputs)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (on : ∃ p ∈ sessionRow.live, Sub.Kept.onSpan h (ThreadContext.capture s) p) :
    ∃ pre e tail, ∃ ch : SessionFd, h = pre ++ e :: tail ∧ (∃ i, e.decision = .run i) ∧
      Control.selected e.before ∧ e.before.RIP = 0x400b56 ∧ ch.fd = 1 ∧
      ((memLoad s.external 0x44e010 64).setWidth 32).toNat = 1 ∧ ch.live installed e.after ∧
      ch.live installed s ∧ Routed ch (pre ++ [e]) ∧ Routed ch h ∧
      ∀ a x b, tail = a ++ x :: b →
        (∃ v, SessionOutputs.ServingEdge (pre ++ e :: a) x.before v x.decision x.after x.events ch) ∧
        Routed ch (pre ++ e :: a) := by
  obtain ⟨pre,e,tail,ch,cut,⟨i,dec⟩,on0,pc,live,start,fd,word,_,stays⟩ := session_origin inv src sel on
  obtain ⟨_,prior⟩ := Sub.Pid1FdSources.inv_at inv cut
  have source0 := Sub.Kept.src_prefix src cut
  have agree : Sub.Pid1FdSources.SourceAgreement := fun ix sx => Sub.Pid1Table.ledgerAgrees_of_history ix sx.prefixMachine
  have one := activation_number (agree prior source0)
    (Sub.Pid1FdSources.sessionInit_slots_of_agreement agree prior source0 on0 (congrArg BitVec.toNat pc)) live
  have routed0 := activation prior source0 on0 pc live fd
  have step0 : Engine.step P e.before (.run i) = .next e.after e.events := by
    rw [← dec]; exact Sub.Pid1FdSources.step_at inv cut
  have routed1 : Routed ch (pre ++ [e]) := by
    refine SessionRoute.lookup_edge routed0 (fun actor => ?_)
    have actor' : (Edge.mk e.before (.run i) e.after e.events).actor = some pid1 := by
      simpa [Edge.actor, dec] using actor
    rw [SessionOutputs.run_quiet source0.machine step0 actor']
    simp
  obtain ⟨_,path⟩ := last_segment (cut ▸ inv.reached)
  suffices walk : ∀ {k rest t}, DispatcherPath k rest t → ∀ visited : List Edge, tail = visited ++ rest →
      ch.live installed k → Routed ch (pre ++ e :: visited) →
      ch.live installed t ∧ Routed ch (pre ++ e :: (visited ++ rest)) ∧
        ∀ a x b, rest = a ++ x :: b →
          (∃ v, SessionOutputs.ServingEdge (pre ++ e :: (visited ++ a)) x.before v x.decision x.after
            x.events ch) ∧ Routed ch (pre ++ e :: (visited ++ a)) by
    obtain ⟨live', routed, edges⟩ := walk path [] rfl start (by simpa using routed1)
    exact ⟨pre, e, tail, ch, cut, ⟨i,dec⟩, on0, pc, one, word.trans one, start, live', routed1,
      by simpa [cut] using routed, fun a x b eq => by simpa using edges a x b eq⟩
  intro k rest t edges
  induction edges with
  | nil => exact fun visited _ old routed => ⟨old, by simpa using routed, fun a x b eq => by simp at eq⟩
  | @cons k d next es rest t step _ _ ih =>
    intro visited whole old routed
    let x : Edge := ⟨k,d,next,es⟩
    let front := pre ++ e :: visited
    have split : h = front ++ x :: rest := by simpa [front,x,whole] using cut
    obtain ⟨v,snap⟩ := Sub.Pid1FdSources.inv_at inv split
    have sx := Sub.Kept.src_prefix src split
    obtain ⟨_,_,after⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src split
    have active : Sub.Pid1FdSources.Activated front := ⟨e,by simp [front],⟨i,dec⟩,on0,pc⟩
    have kept := serving_fd_step snap sx active one old step (fun kind =>
      peer_of_connected after.extra.stop.files (send_peer snap sx (stays visited x rest whole) step kind))
    have here : SessionOutputs.ServingEdge front k v d next es ch :=
      ⟨snap, sx, active, one, step, old, kept, stays visited x rest whole⟩
    have routed' : Routed ch (front ++ [x]) :=
      SessionRoute.lookup_edge routed (fun actor => (outputs here actor).noClose)
    have next := ih (visited ++ [x]) (by simpa [x] using whole) kept (by simpa [front] using routed')
    refine ⟨next.1, by simpa [x] using next.2.1, fun a y b eq => ?_⟩
    cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact ⟨⟨v, by simpa [front] using here⟩, by simpa [front] using routed⟩
    | cons z a' =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, eq'⟩ := eq
      obtain ⟨edge', route'⟩ := next.2.2 a' y b eq'
      exact ⟨by simpa [x] using edge', by simpa [x] using route'⟩

/-- `session_fd` with the route: on the serving paths the CONFIG word names the session descriptor,
and its socket is routed to port 5000. -/
theorem session_fd_route (activation : ActivationRoute) (outputs : SessionOutputs.ServingOutputs)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (on : ∃ p ∈ sessionRow.live, Sub.Kept.onSpan h (ThreadContext.capture s) p) :
    ((memLoad s.external 0x44e010 64).setWidth 32).toNat = 1 ∧
      ∃ ch : SessionFd, ch.fd = 1 ∧ ch.live installed s ∧
        (channels (vsockOut installed.vsock (history h))).active.lookup ch.socket = some 5000 := by
  obtain ⟨_,_,_,ch,_,_,_,_,one,word,_,live,_,routed,_⟩ := serving_tail activation outputs inv src sel on
  exact ⟨word, ch, one, live, routed⟩

/-- At a frame CALL, PID 1's context is on a live serving span. -/
theorem frame_on_row {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites) :
    ∃ p ∈ sessionRow.live, Sub.Kept.onSpan h (ThreadContext.capture s) p := by
  set_option maxRecDepth 65536 in
  have from_ := gate_sources [0x400d88,0x400e5f,0x400f76,0x401074,0x401163] ReleasePC.frameWrites
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) inv src sel run on target
  have sourceMember : ∀ n ∈ [0x400d88,0x400e5f,0x400f76,0x401074,0x401163],
      n ∈ [0x400d7a,0x400e53,0x400f6a,0x401068,0x401157,0x400d88,0x400e5f,0x400f76,0x401074,0x401163] := by decide
  exact send_on_sessionRow (List.mem_append_right _ (sourceMember _ from_))

/-- The `channel` input of `frame_of_evidence`, from the boot route and the serving outputs. All five send CALLs use
the live port-5000 descriptor (`write_fd`), and the observed channel routes its socket to port 5000. -/
theorem session_route_of (activation : ActivationRoute) (outputs : SessionOutputs.ServingOutputs)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites) :
    ∃ ch : SessionFd, (u.regValue .rdi |>.setWidth 32).toNat = ch.fd ∧ ch.live installed u ∧
      (channels (vsockOut installed.vsock (history h))).active.lookup ch.socket = some 5000 := by
  obtain ⟨_,_,pre,e,rest,v,cut,prior,active,pair,loaded⟩ := frame_registers inv src sel run on target
  have loadMember : ∀ p ∈ ([(0x400d7a,0x400d8b),(0x400e53,0x400e66),(0x400f6a,0x400f7d),
      (0x401068,0x40107b),(0x401157,0x40116a)] : List (Nat × Nat)), p.1 ∈
      [0x400d7a,0x400e53,0x400f6a,0x401068,0x401157,0x400d88,0x400e5f,0x400f76,0x401074,0x401163] := by decide
  have fd0 := (session_fd prior (Sub.Kept.src_prefix src cut) active
    (send_on_sessionRow (List.mem_append_right _ (loadMember _ pair)))).1
  obtain ⟨_,ch,one,live,routed⟩ := session_fd_route activation outputs inv src sel
    (frame_on_row inv src sel run on target)
  exact ⟨ch,loaded ▸ fd0.trans one.symm,live_run (Sub.Kept.parts_of_src src) live run,routed⟩

/-- The route at `0x400b56`, from the boot ledger's `BootState.ingress` (`BootSite.ingress_state`):
the ingress descriptor's socket is the session-connected one, whose channel record routes it to
port 5000. -/
theorem activationRoute : ActivationRoute := by
  intro h s w ch inv src sel pc live fd
  have pcNat : s.RIP.toNat = 0x400b56 := by rw [pc]; rfl
  obtain ⟨_, ch', stage, live', fd'⟩ := (BootSite.ingress_state inv src sel pcNat).ingress sel pcNat
  obtain ⟨slot, file, opened, sock, _⟩ := live
  obtain ⟨slot', file', opened', sock', _⟩ := live'
  rw [← fd', fd, slot] at slot'
  have sameOfd := Option.some.inj slot'
  rw [← sameOfd, opened] at opened'
  have sameFile := Option.some.inj opened'
  rw [← sameFile] at sock'
  have sameSocket : ch.socket = ch'.socket := Option.some.inj (sock.symm.trans sock')
  rw [sameSocket, stage.2.1]
  simp [Boot.Stage.channels]

open SessionOutputs in
/-- The per-edge serving outputs from the per-number catalog. -/
theorem servingOutputs : ServingOutputs := by
  refine servingOutputs_of serving_number continuation_quiet ?_
  intro n mem
  simp only [servingNumbers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact read_outputs
  · exact write_outputs
  · exact open_outputs
  · exact close_outputs
  · exact mmap_outputs
  · exact ioctl_outputs
  · exact pause_outputs
  · exact fork_outputs
  · exact wait4_outputs
  · exact kill_outputs
  · exact clockGettime_outputs
  · exact clockNanosleep_outputs
  · exact pipe2_outputs
  · exact getrandom_outputs

/-- The `channel` input of `frame_of_evidence` at the five frame CALLs. -/
theorem session_route {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites) :
    ∃ ch : SessionFd, (u.regValue .rdi |>.setWidth 32).toNat = ch.fd ∧ ch.live installed u ∧
      (channels (vsockOut installed.vsock (history h))).active.lookup ch.socket = some 5000 :=
  session_route_of activationRoute servingOutputs inv src sel run on target

end ProvableZdr.Gate.Proof.QuietRest.ParentWire

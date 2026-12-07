import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Rows
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Monitor
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Network
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Frames
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Close
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.ReadReply
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.OpenFlags
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.MarkerOpen
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.ReadNsm
import ProvableZdr.Gate.Contracts.Reply.OpenEvents
import ProvableZdr.Gate.Contracts.Cleanup.OpenNsm
import ProvableZdr.Gate.Contracts.Reply.MmapEvents

/-! # Boot ledger: the edges while PID 1 carries a marker-group call

`EdgeFacts`: what the step-level analysis gives for any accepted edge that is not a selected
PID-1 instruction, while PID 1 carries a call of the marker group: the edge makes no `socket`
call and no socket output, PID 1 stays the only task, no descriptor other than the marker
appears (except at the NSM `open`), and the observer keeps its phase.

The decisions are split by `carried_turn`: a no-op schedule and a network event are
framed here; the reply to the pending call is `reply_facts`, the resume of a blocked call
`resume_facts`. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Machine CallSetup

namespace K2a

/-- The step-level facts of one edge. -/
structure EdgeFacts (h : List Edge) (s : KernelState) (e : Edge) : Prop where
  calls : ∀ c, e.call = some c → c.nr ≠ 41
  out : e.events.filterMap installed.vsock.output = []
  only : LinuxUserProofs.VM.OnlyTask e.after pid1
  marker : callers h ≠ nsmChain → MarkerOnly s → MarkerOnly e.after
  phase : (observe installed (monAt installed h) e).session.phase =
    (monAt installed h).session.phase
  /-- PID 1 is not left waiting (given it was not waiting before). -/
  settled : (∀ t, s.external.task? pid1 = some t → ∀ e', ¬ ChildWaiting t.phase e') →
    ∀ t, e.after.external.task? pid1 = some t → ∀ e', ¬ ChildWaiting t.phase e'

/-- `MarkerOnly` from equal PID-1 lookups and a description map in which every description comes
from one at the source, unchanged when that one is a regular file. -/
theorem markerOnly_of_lookup {s u : KernelState}
    (tasks : u.external.task? pid1 = s.external.task? pid1)
    (tables : ∀ ft, u.external.fileTable? ft = s.external.fileTable? ft)
    (files : ∀ id f, u.external.openFiles.openFiles.get? id = some f →
      ∃ g, s.external.openFiles.openFiles.get? id = some g ∧ (g.target = .file 6 → f = g))
    (old : MarkerOnly s) : MarkerOnly u := by
  intro n f now
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at now
  obtain ⟨t, ht, tbl, htbl, ent, hent, hf⟩ := now
  rw [tasks] at ht
  rw [tables] at htbl
  obtain ⟨g, hs, same⟩ := files _ f hf
  have six := old n g (by
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
    exact ⟨t, ht, tbl, htbl, ent, hent, hs⟩)
  rw [same six]
  exact six

/-- A network event keeps `MarkerOnly`: the engine socket view masks only epoll targets. -/
theorem markerOnly_view {s u : KernelState} (view : engineSocketView u = engineSocketView s)
    (old : MarkerOnly s) : MarkerOnly u := by
  have machine := congrArg EngineSocketView.machine view
  refine markerOnly_of_lookup (view_task view pid1) (fun ft =>
    congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun x : KernelState => x.external.fileTable? ft) machine) ?_ old
  intro id f hu
  have project := congrArg (fun v : EngineSocketView => v.file id) view
  let mask := fun (f : OpenFile) => match f.target.testEpoll with
    | .is _ => {f with target := .epoll {}} | .isNot | .unknown => f
  change (u.external.openFiles.openFiles.get? id).map mask =
    (s.external.openFiles.openFiles.get? id).map mask at project
  rw [hu, Option.map_some] at project
  cases hs : s.external.openFiles.openFiles.get? id with
  | none => rw [hs] at project; cases project
  | some g =>
    rw [hs, Option.map_some] at project
    refine ⟨g, rfl, fun six => ?_⟩
    have mg : mask g = g := by simp [mask, six, OpenTarget.testEpoll]
    have eq : mask f = g := (Option.some.inj project).trans mg
    have kind := congrArg OpenFile.target eq
    rw [six] at kind
    cases t : f.target <;> simp [mask, t, OpenTarget.testEpoll] at kind eq ⊢ <;> first
      | exact eq | (subst kind; exact eq) | skip

/-- Every descriptor of PID 1 selects a regular file, read through the current table. -/
theorem fileTargets_of_marker {s : KernelState} (p : KernelData.PendingSyscall s.external pid1)
    (marker : MarkerOnly s) : FileTargets s.external := by
  have present : s.external.task? pid1 = some p.task := (Contracts.Attempt.ref_task p).1
  have current : s.external.currentTask? = some p.task := by
    simp [KernelData.currentTask?, p.selected, present]
  intro table fd entry file tbl slot opened
  have row : s.external.fileTable? p.task.fileTable = some table := by
    simpa [KernelData.currentFileTable?, current] using tbl
  exact ⟨6, marker fd file (by
    simp only [descriptorFile?, Option.bind_eq_bind, present, row, slot, opened, Option.bind_some])⟩

/-- The marker `open` (0x400386, path pointer `0x4070f2`) gives PID 1 only the marker. -/
theorem marker_open_only {h s w u answers r} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber p.entry.context = 2)
    (ptr : (Engine.syscallArguments p.entry.context).arg1.toNat = 0x4070f2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber p.entry.context)
      (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (kept : ChildKept r.kernel u.external) (old : MarkerOnly s) :
    MarkerOnly u := by
  rw [number] at ran
  have handler := Proof.K2aMarkerOpen.marker_open inv p ptr old ran
  exact markerOnly_back (s := {s with external := r.kernel}) (Pid1SlotsBack.of_kept kept) handler

/-- The reply to PID 1's pending marker-group call. -/
theorem reply_facts {h s w answers u es task entry} (k : Carried h s w (.reply answers) u es task entry)
    (chain : callers h ∈ markerChains)
    (row : bootRow h s (.inCall false) (Pid1Prov.savedIssueContext entry))
    (site : MarkerSite (callers h) (Pid1Prov.savedIssueContext entry).RIP.toNat
      (Engine.syscallNumber entry.context).toNat)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    EdgeFacts h s ⟨s, .reply answers, u, es⟩ := by
  have mi := k.parts.machine
  have inv := k.inv
  have step := k.step
  obtain ⟨c, seen⟩ : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
    cases hc : (Edge.mk s (.reply answers) u es).call with
    | some c => exact ⟨c, rfl⟩
    | none => simp [Edge.call, cur, pend] at hc
  have who : c.tid = pid1 := Option.some.inj ((Files.actor_of_call seen).symm.trans cur)
  obtain ⟨ref, pending, nrEq, argsEq, _⟩ := Contracts.Attempt.call_reply rfl seen
  revert ref pending nrEq argsEq
  rw [who]
  intro ref pending nrEq argsEq
  have eqRef : ref = call := Option.some.inj (pending.symm.trans pend)
  subst ref
  subst saved
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  have idle := (attest_phase k.st.phase).1
  have calls : ∀ c', (Edge.mk s (.reply answers) u es).call = some c' → c'.nr ≠ 41 := by
    intro c' h'
    rw [seen] at h'
    cases h'
    rw [nrEq]
    exact site.not_socket
  have markerS := (row_unfold chain row).2.1
  have number (n : Nat) (eq : (Engine.syscallNumber call.entry.context).toNat = n) :
      c.nr = n ∧ BitVec.ofNat 64 c.nr = Engine.syscallNumber call.entry.context := by
    refine ⟨nrEq.trans eq, ?_⟩
    rw [nrEq]
    simp
  have ranRef : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    rw [← argsEq, ← (number _ rfl).2]
    exact ran
  have site' := site
  unfold MarkerSite at site'
  rcases site' with ⟨ch, pc, n⟩ | ⟨ch, pc, n⟩ | ⟨ch, pc, n⟩ | ⟨ch, pc, n⟩ | ⟨ch, pc, n⟩
  · -- the marker `open`
    obtain ⟨n2, _⟩ := number 2 n
    have num : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq n
    obtain ⟨⟨v, out⟩, _, only, kept, settled⟩ := open_frame inv mi k.st.only call num ranRef done_
    have ptr := marker_path_ptr k.parts.table.2 k.found (same ▸ ph) pc
    have empty := Contracts.Reply.open_reply_events inv (by rw [n2] at ran; exact ran) done_
    subst empty
    have flags : c.args.arg2 ≠ 0x80201 := by
      rw [argsEq]; exact boot_open_flags k.parts.table.2 k.found k.carries (.inl pc)
    exact ⟨calls, rfl, only,
      fun _ m => marker_open_only inv call num ptr ranRef kept m,
      call_phase seen who (.inr (.inl n2)) (fun _ => flags) (fun n0 => by omega) k.st.phase idle rfl,
      fun _ => settled⟩
  · -- the marker and EOF `read`s
    obtain ⟨n0, eq⟩ := number 0 n
    have marker := markerS (by rcases ch with c' | c' <;> rw [c'] <;> decide)
    have ran0 : Syscalls.execute s.external 0 c.args answers (Engine.cpuInfo P) = .ok r := by
      rw [n0] at ran; exact ran
    obtain ⟨v, out⟩ := read_returns (fileTargets_of_marker call marker) ran0
    obtain ⟨only, back, settled⟩ := closed_frame inv mi k.st.only call (nr := 0)
      (by decide) (by decide) ran0 done_ out
    have empty := read_events inv mi call ran0 done_
    subst empty
    have file : ∀ f, (Edge.mk s (.reply answers) u []).callFile c = some f → f.target = .file 6 := by
      intro f hf
      simp only [Edge.callFile, who] at hf
      exact marker _ f hf
    exact ⟨calls, rfl, only, fun _ m => markerOnly_back back m,
      call_phase seen who (.inl n0) (fun n2 => by omega) (fun _ => file) k.st.phase idle rfl,
      fun _ => settled⟩
  · -- the marker `close`
    obtain ⟨n3, _⟩ := number 3 n
    have marker := markerS (by rw [ch]; decide)
    obtain ⟨r', ran', done', ⟨v, out⟩, empty, _⟩ := close_file_reply inv step seen who n3
      (fun f hf => ⟨6, by simp only [Edge.callFile, who] at hf; exact marker _ f hf⟩)
    obtain ⟨only, back, settled⟩ := closed_frame inv mi k.st.only call (nr := 3)
      (by decide) (by decide) ran' done' out
    subst empty
    exact ⟨calls, rfl, only, fun _ m => markerOnly_back back m,
      call_phase seen who (.inr (.inr (.inl n3))) (fun n2 => by omega) (fun n0 => by omega)
        k.st.phase idle rfl,
      fun _ => settled⟩
  · -- the paging `mmap` probe
    obtain ⟨n9, _⟩ := number 9 n
    have ran9 : Syscalls.execute s.external 9 c.args answers (Engine.cpuInfo P) = .ok r := by
      rw [n9] at ran; exact ran
    have route : Syscalls.catalog.lookup 9 = some (Syscalls.Handler.returning fun raw =>
      Syscalls.Memory.Mmap.execute (Syscalls.Memory.Mmap.Arguments.decode raw)) := rfl
    obtain ⟨v, _, _, _, _, out, _⟩ := Files.dispatch_return route ran9
    obtain ⟨only, back, settled⟩ := closed_frame inv mi k.st.only call (nr := 9)
      (by decide) (by decide) ran9 done_ out
    have empty := Contracts.Reply.mmap_reply_events inv ran9 done_
    subst empty
    exact ⟨calls, rfl, only, fun _ m => markerOnly_back back m,
      call_phase seen who (.inr (.inr (.inr n9))) (fun n2 => by omega) (fun n0 => by omega)
        k.st.phase idle rfl,
      fun _ => settled⟩
  · -- the NSM `open`
    obtain ⟨n2, _⟩ := number 2 n
    have num : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq n
    obtain ⟨_, _, only, _, settled⟩ := open_frame inv mi k.st.only call num ranRef done_
    have empty := Contracts.Reply.open_reply_events inv (by rw [n2] at ran; exact ran) done_
    subst empty
    have flags : c.args.arg2 ≠ 0x80201 := by
      rw [argsEq]; exact boot_open_flags k.parts.table.2 k.found k.carries (.inr pc)
    exact ⟨calls, rfl, only, fun ne _ => (ne ch).elim,
      call_phase seen who (.inr (.inl n2)) (fun _ => flags) (fun n0 => by omega) k.st.phase idle rfl,
      fun _ => settled⟩

/-- Per-call core of the reply to PID 1's pending marker-group call: the
call is PID 1's, emits no event and keeps the NSM log; an `open` has boot flags, a `read` reads
the marker. -/
theorem reply_core {h s w answers u es task entry} (k : Carried h s w (.reply answers) u es task entry)
    (chain : callers h ∈ markerChains)
    (row : bootRow h s (.inCall false) (Pid1Prov.savedIssueContext entry))
    (site : MarkerSite (callers h) (Pid1Prov.savedIssueContext entry).RIP.toNat
      (Engine.syscallNumber entry.context).toNat)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ es = [] ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      ((c.nr = 2 ∧ c.args.arg2 ≠ 0x80201) ∨
       (c.nr = 0 ∧ ∀ f, (Edge.mk s (.reply answers) u es).callFile c = some f → f.target = .file 6) ∨
       c.nr = 3 ∨ c.nr = 9) := by
  have mi := k.parts.machine
  have inv := k.inv
  have step := k.step
  obtain ⟨c, seen⟩ : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
    cases hc : (Edge.mk s (.reply answers) u es).call with
    | some c => exact ⟨c, rfl⟩
    | none => simp [Edge.call, cur, pend] at hc
  have who : c.tid = pid1 := Option.some.inj ((Files.actor_of_call seen).symm.trans cur)
  obtain ⟨ref, pending, nrEq, argsEq, _⟩ := Contracts.Attempt.call_reply rfl seen
  revert ref pending nrEq argsEq
  rw [who]
  intro ref pending nrEq argsEq
  have eqRef : ref = call := Option.some.inj (pending.symm.trans pend)
  subst ref
  subst saved
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  have idle := (attest_phase k.st.phase).1
  have calls : ∀ c', (Edge.mk s (.reply answers) u es).call = some c' → c'.nr ≠ 41 := by
    intro c' h'
    rw [seen] at h'
    cases h'
    rw [nrEq]
    exact site.not_socket
  have markerS := (row_unfold chain row).2.1
  have number (n : Nat) (eq : (Engine.syscallNumber call.entry.context).toNat = n) :
      c.nr = n ∧ BitVec.ofNat 64 c.nr = Engine.syscallNumber call.entry.context := by
    refine ⟨nrEq.trans eq, ?_⟩
    rw [nrEq]
    simp
  have ranRef : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    rw [← argsEq, ← (number _ rfl).2]
    exact ran
  have site' := site
  unfold MarkerSite at site'
  rcases site' with ⟨ch, pc, n⟩ | ⟨ch, pc, n⟩ | ⟨ch, pc, n⟩ | ⟨ch, pc, n⟩ | ⟨ch, pc, n⟩
  · obtain ⟨n2, _⟩ := number 2 n
    have empty := Contracts.Reply.open_reply_events inv (by rw [n2] at ran; exact ran) done_
    have flags : c.args.arg2 ≠ 0x80201 := by
      rw [argsEq]; exact boot_open_flags k.parts.table.2 k.found k.carries (.inl pc)
    exact ⟨c, seen, who, empty, Cleanup.OpenLog.open_reply_nsm inv step seen who n2, .inl ⟨n2, flags⟩⟩
  · obtain ⟨n0, _⟩ := number 0 n
    have marker := markerS (by rcases ch with c' | c' <;> rw [c'] <;> decide)
    have ran0 : Syscalls.execute s.external 0 c.args answers (Engine.cpuInfo P) = .ok r := by
      rw [n0] at ran; exact ran
    have empty := read_events inv mi call ran0 done_
    have file : ∀ f, (Edge.mk s (.reply answers) u es).callFile c = some f → f.target = .file 6 := by
      intro f hf
      simp only [Edge.callFile, who] at hf
      exact marker _ f hf
    exact ⟨c, seen, who, empty,
      read_reply_nsm inv step seen who n0 (fileTargets_of_marker call marker), .inr (.inl ⟨n0, file⟩)⟩
  · obtain ⟨n3, _⟩ := number 3 n
    have marker := markerS (by rw [ch]; decide)
    obtain ⟨_, _, _, _, empty, log⟩ := close_file_reply inv step seen who n3
      (fun f hf => ⟨6, by simp only [Edge.callFile, who] at hf; exact marker _ f hf⟩)
    exact ⟨c, seen, who, empty, log, .inr (.inr (.inl n3))⟩
  · obtain ⟨n9, _⟩ := number 9 n
    have ran9 : Syscalls.execute s.external 9 c.args answers (Engine.cpuInfo P) = .ok r := by
      rw [n9] at ran; exact ran
    exact ⟨c, seen, who, Contracts.Reply.mmap_reply_events inv ran9 done_,
      mmap_reply_nsm inv step seen who n9, .inr (.inr (.inr n9))⟩
  · obtain ⟨n2, _⟩ := number 2 n
    have empty := Contracts.Reply.open_reply_events inv (by rw [n2] at ran; exact ran) done_
    have flags : c.args.arg2 ≠ 0x80201 := by
      rw [argsEq]; exact boot_open_flags k.parts.table.2 k.found k.carries (.inr pc)
    exact ⟨c, seen, who, empty, Cleanup.OpenLog.open_reply_nsm inv step seen who n2, .inl ⟨n2, flags⟩⟩

/-- The resume of PID 1's blocked marker-group call: impossible, a marker-group row is never
in blocked mode. -/
theorem resume_facts {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry)
    (chain : callers h ∈ markerChains)
    (site : MarkerSite (callers h) (Pid1Prov.savedIssueContext entry).RIP.toNat
      (Engine.syscallNumber entry.context).toNat)
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1) :
    EdgeFacts h s ⟨s, .resume pid1 answers, u, es⟩ := by
  obtain ⟨_, _, blocked, _⟩ := k.st.rows.2 task k.found
  cases row_settled chain (blocked entry wait ph)

/-- Edge facts while PID 1 carries a marker-group call. -/
theorem edge_facts {h s w d u es task entry mode} (k : Carried h s w d u es task entry)
    (chain : callers h ∈ markerChains)
    (row : bootRow h s mode (Pid1Prov.savedIssueContext entry))
    (site : MarkerSite (callers h) (Pid1Prov.savedIssueContext entry).RIP.toNat
      (Engine.syscallNumber entry.context).toNat) :
    EdgeFacts h s ⟨s, d, u, es⟩ := by
  cases carried_turn k with
  | stutter cur ph =>
    exact ⟨fun c hc => (by cases hc), rfl, k.st.only, fun _ m => m,
      none_phase rfl rfl rfl, fun src => src⟩
  | network =>
    have vs := k.parts.machine.sockets
    have empty := network_no_events vs k.step
    subst empty
    have view := network_view k.step
    exact ⟨fun c hc => (by cases hc), rfl,
      fun t task' f => k.st.only t task' ((view_task view t).symm.trans f),
      fun _ m => markerOnly_view view m, none_phase rfl rfl (view_nsm view),
      fun src t f => src t ((view_task view pid1).symm.trans f)⟩
  | reply call cur pend same saved ph =>
    obtain ⟨_, sys, _, _⟩ := k.st.rows.2 task k.found
    exact reply_facts k chain (sys entry ph) site call cur pend same saved ph
  | resume wait ph off => exact resume_facts k chain site ph off

end K2a
end ProvableZdr.Gate.Proof.Boot

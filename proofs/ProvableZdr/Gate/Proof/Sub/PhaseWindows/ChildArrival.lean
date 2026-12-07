import ProvableZdr.Gate.Proof.Sub.ExecIsolation.LaunchChild
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Arrival

/-!
# The `ArrivalFacts` witness at an emitting edge of the child

`GateChildArrival` (`Sub/ExecIsolation/LaunchChild.lean`) asks for the machine cuts and the
refinement at the successor of an emitting edge of a task other than PID 1 outside `/engine`.
`Cleanup.child_arrival_of_facts` (`Sub/EmitCuts/Arrival.lean`) builds both from
`Cleanup.ArrivalFacts`. This file builds `Cleanup.ArrivalFacts` at such an edge
(`child_arrival_facts`) and wires `GateChildArrival` (`gate_child_arrival`).

Such an edge keeps the socket output, the NSM log, the socket history and the monitor
(`child_mon`, from `child_observe`); it changes only `Received.stdout` or `Received.endings`,
which no cut reads (`rx_core`). What remains is PID 1's state across the edge: the kernel frame
`Pid1Kept`.
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection
open Sub.ExecIsolation

/-! ## The monitor and the received data -/

/-- An edge of the active attempt's child outside `/engine` with the child frame keeps the
monitor, up to its position (the body of `child_monitor`). -/
theorem child_mon (marker : GateChildMarker)
    {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event} {tid : Tid}
    (inv : Invariant installed h s w) (mi : MachineInv s) (frame : ChildFrame ⟨s, d, u, es⟩)
    (facts : EdgeFacts installed ⟨s, d, u, es⟩) (act : actor s d = some tid) (other : tid ≠ pid1)
    (gate : engineTurn s d = false) (step : Engine.step P s d = .next u es) :
    monAt installed (h ++ [⟨s, d, u, es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos + 1} := by
  obtain ⟨task, found⟩ := actor_task mi act step
  obtain ⟨i, q, active, row, child⟩ := active_child inv other found
  obtain ⟨out, log⟩ := frame.isolated
  have same := child_observe inv.endpoint.monitor act other gate out log (fun c seen => by
    obtain ⟨rfl, socket, kill⟩ := child_call_numbers facts act other gate seen
    exact ⟨socket, kill, i, q, active, row, child,
      fun write => marker inv mi gate other step seen write active row child⟩)
  have fold : monAt installed (h ++ [⟨s, d, u, es⟩]) =
      {observe installed (monAt installed h) ⟨s, d, u, es⟩ with
        pos := (monAt installed h).pos + 1} := by
    simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [fold, same]

/-- The parts of `Received` the cuts read: the session frames, the random draws and the NSM
responses. -/
structure RxCore (a b : Received) : Prop where
  frames : a.frames = b.frames
  draws : a.draws = b.draws
  nsm : a.nsm = b.nsm

theorem RxCore.sk {a b : Received} (core : RxCore a b) : sk a = sk b := by
  obtain ⟨f, d, n, _, _⟩ := a
  obtain ⟨f', d', n', _, _⟩ := b
  obtain ⟨hf, hd, hn⟩ := core
  simp only at hf hd hn
  subst hf hd hn
  rfl

theorem RxCore.loadKeys {a b : Received} (core : RxCore a b) : loadKeys a = loadKeys b := by
  obtain ⟨f, d, n, _, _⟩ := a
  obtain ⟨f', d', n', _, _⟩ := b
  obtain ⟨hf, hd, hn⟩ := core
  simp only at hf hd hn
  subst hf hd hn
  rfl

theorem RxCore.hasKeys {a b : Received} (core : RxCore a b) (k : Keys) :
    HasKeys a k ↔ HasKeys b k := by
  simp only [HasKeys, core.loadKeys]

theorem RxCore.recordMemory {a b : Received} (core : RxCore a b) (s : KernelState) (p : Phase)
    (ready : Bool) (next : Nat) : RecordMemory s a p ready next ↔ RecordMemory s b p ready next := by
  cases p <;> simp only [RecordMemory, core.sk, core.loadKeys, core.hasKeys]

theorem RxCore.sendRecord {a b : Received} (core : RxCore a b) (s : KernelState) (f : Frame)
    (next : Phase) (w : Cursor) : SendRecord s a f next w ↔ SendRecord s b f next w := by
  cases next <;> simp only [SendRecord, core.recordMemory]

/-- An edge whose call, if any, is not PID 1's and that asks the NSM nothing keeps the session
frames, the random draws and the NSM responses. -/
theorem rx_core {h : List Edge} {e : Edge}
    (notPid1 : ∀ c, e.call = some c → c.tid ≠ pid1)
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    RxCore (rxAt installed (h ++ [e])) (rxAt installed h) := by
  have ns : installed.nsm.observe e = ([], []) := nsm_silent (e := e) log
  have noRead : (do
      let c ← e.call
      guard (c.tid == pid1 && c.nr == 0)
      let f ← e.callFile c
      guard (installed.vsock.peer e.before f == some (3,5000))
      returnedBytes e c c.args.arg2 : Option ByteArray) = none := by
    cases hc : e.call with
    | none => rfl
    | some c =>
      have ne := notPid1 c hc
      simp [ne, guard, failure, Alternative.failure, bind, Option.bind]
  have noDraw : (do
      let c ← e.call
      guard (c.tid == pid1 && c.nr == 318)
      returnedBytes e c c.args.arg1 : Option ByteArray) = none := by
    cases hc : e.call with
    | none => rfl
    | some c =>
      have ne := notPid1 c hc
      simp [ne, guard, failure, Alternative.failure, bind, Option.bind]
  refine ⟨?_, ?_, ?_⟩
  · simp only [rxAt, received, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      noRead, List.append_nil]
  · simp only [rxAt, received, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      noDraw, List.append_nil]
  · simp only [rxAt, received, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, ns,
      List.append_nil]


/-! ## PID 1's state across the edge -/

/-- What an emitting edge of a task other than PID 1 outside `/engine` keeps of PID 1. PID 1 is
off the processor afterwards; its saved context, its address space and its bytes, its held
descriptions and the sockets are as they were. Its task may only be parked (a `schedule` of a
child killed earlier). No task or thread group is new, the checkpoint inode is kept, a new file
page is a fresh one, and PID 1 has no `kill` in progress. -/
structure Pid1Kept (s u : KernelState) : Prop where
  off : u.external.current ≠ some pid1
  context : Control.scrubContext u = Control.scrubContext s
  task : ∃ t t', s.external.task? pid1 = some t ∧ u.external.task? pid1 = some t' ∧
    t'.space = t.space ∧ t'.heldWait = t.heldWait ∧
    (t'.phase = t.phase ∨ ∃ ctx, t'.phase = .parked ctx)
  space : u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩
  bytes : ∀ sp, s.external.space? ⟨0⟩ = some sp → ∀ access addr,
    sp.readByte? u.external.backing access addr = sp.readByte? s.external.backing access addr
  nextPage : s.external.backing.nextPage ≤ u.external.backing.nextPage
  filePages : ∀ p ∈ u.external.fileSystem.pages,
    p ∈ s.external.fileSystem.pages ∨ s.external.backing.nextPage ≤ p
  inode : u.external.fileSystem.contents.get? 7 = s.external.fileSystem.contents.get? 7
  held : ∀ t w ofd, s.external.task? pid1 = some t → t.heldWait = some w → ofd ∈ w.references →
    u.external.openFiles.openFiles.get? ofd = s.external.openFiles.openFiles.get? ofd
  peer : ∀ file, installed.vsock.peer u file = installed.vsock.peer s file
  tasks : ∀ t, t ∈ u.external.tasks → t ∈ s.external.tasks
  processes : ∀ p, p ∈ u.external.processes → p ∈ s.external.processes
  noKill : ∀ t entry, u.external.task? pid1 = some t →
    (t.phase = .syscall entry ∨ ∃ r, t.phase = .blocked entry r) →
    (Engine.syscallNumber entry.context).toNat ≠ 62

/-- Premise: an emitting edge of a task other than PID 1 outside `/engine`
keeps PID 1 (`Pid1Kept`). Why true: the child's instructions store into its own address space
(fork copies every private page; PID 1's writable mappings are private, `PrivateWrites`); its
calls (`ChildGateCalls`: write to a pipe, dup2, pause, execve, setresuid, setresgid, exit_group,
prlimit64) and its exit stages touch only its own task, tables, address space and pipe ends;
releasing a description PID 1 also holds drops no socket (the edge has no socket output); the
edge emits only as the child's exit publication or the delivery of an earlier SIGKILL, after
which no task is current, or PID 1 was parked by the `schedule` that ran the kill. -/
def ChildEmitKeepsPid1 : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event} {tid : Tid},
    Invariant installed h s w → MachineInv s → engineTurn s d = false → actor s d = some tid →
    tid ≠ pid1 → Engine.step P s d = .next u es → ChildFrame ⟨s, d, u, es⟩ → Emitting h s d →
    Pid1Kept s u

/-- The drain fields of `AttemptRefinement` (`Proof/AttemptDrain.lean`), verbatim. -/
structure ChildDrains (model : Model) (tr : Trace) : Prop where
  drain : ∀ (i : Nat) q, (monitor model tr).attempts[i]? = some q → ∀ run,
    childProjection tr q = some run → ∃ reader, AttemptDrain tr q run reader
  beforeWaitDrained : ∀ (i : Nat) q, (monitor model tr).attempts[i]? = some q →
    q.drained = true → ∀ run, childProjection tr q = some run →
    ∃ reader, OutputReader tr q run.sink reader ∧
      ∀ e, beforeChild tr q run.tid e → e.actor = some pid1 → BeforeWait e run.sink reader

/-- Premise (fresh drain; reduced in
`Sub/ChildAssembly/EmitAttempts.lean`): the drain fields of the attempt refinement at the successor
of an emitting edge of a task other than PID 1 outside `/engine`. The other two fields
(`reader`, `processes`) are proved here (`arrival_attempts`). Why true: the edge adds no PID-1
call, so no read, wait4 or close of an attempt changes; it appends one edge of the child to the
active attempt's window. A finished attempt keeps its window. The active one keeps its drain
facts, which have no read yet (every read follows the reaping wait4, and the child still runs),
unless the edge gives it its first projection: an exec (excluded, it emits nothing) or the
completion of the deadline prefix (`deadlinePrefix`, the delivery of PID 1's SIGKILL), whose drain
facts are those of the cut queue. `EdgeFacts` of the edge is needed for `child_mon`. -/
def ChildEmitAttempts : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event} {tid : Tid},
    Invariant installed h s w → MachineInv s → engineTurn s d = false → actor s d = some tid →
    tid ≠ pid1 → Engine.step P s d = .next u es → ChildFrame ⟨s, d, u, es⟩ → Emitting h s d →
    EdgeFacts installed ⟨s, d, u, es⟩ → ChildDrains installed (history (h ++ [⟨s, d, u, es⟩]))

section Kept
variable {s u : KernelState} (kept : Pid1Kept s u)
  (taskSpace : ∀ t, s.external.task? pid1 = some t → t.space = ⟨0⟩)

include kept in
theorem Pid1Kept.notUser : ¬ gateUser u := fun user => kept.off user.1

include kept in
theorem Pid1Kept.notSelected : ¬ Control.selected u := fun sel => kept.off sel.1

include kept in
theorem Pid1Kept.noSite : Proof.enterSite u = none := by
  unfold Proof.enterSite
  simp [kept.off]

theorem readPrefix_congr {sp : AddressSpace} {b b' : BackingStore} {access : AddressSpace.Access}
    (same : ∀ addr, sp.readByte? b' access addr = sp.readByte? b access addr) :
    ∀ (n addr : Nat), sp.readPrefix b' access addr n = sp.readPrefix b access addr n := by
  intro n
  induction n with
  | zero => intro addr; rfl
  | succ n ih =>
    intro addr
    simp only [AddressSpace.readPrefix, same, ih]

include kept taskSpace in
theorem Pid1Kept.gateByte (addr : Nat) : Control.gateByte u addr = Control.gateByte s addr := by
  obtain ⟨t, t', ht, ht', sp, _, _⟩ := kept.task
  have zero := taskSpace t ht
  have hsp : u.external.space? t'.space = s.external.space? ⟨0⟩ := by rw [sp, zero, kept.space]
  cases hs : s.external.space? ⟨0⟩ with
  | none => simp [Control.gateByte, ht, ht', hsp, zero, hs]
  | some space => simp [Control.gateByte, ht, ht', hsp, zero, hs, kept.bytes space hs]

include kept taskSpace in
theorem Pid1Kept.memory (addr n : Nat) :
    Spec.Gate.memory u pid1 addr n = Spec.Gate.memory s pid1 addr n := by
  obtain ⟨t, t', ht, ht', sp, _, _⟩ := kept.task
  have zero := taskSpace t ht
  have hsp : u.external.space? t'.space = s.external.space? ⟨0⟩ := by rw [sp, zero, kept.space]
  cases hs : s.external.space? ⟨0⟩ with
  | none => simp [Spec.Gate.memory, ht, ht', hsp, zero, hs]
  | some space =>
    simp [Spec.Gate.memory, ht, ht', hsp, zero, hs,
      readPrefix_congr (kept.bytes space hs AddressSpace.Access.read)]

include kept taskSpace in
theorem Pid1Kept.bytesAt (addr : Nat) (v : ByteArray) :
    Proof.bytesAt u addr v ↔ Proof.bytesAt s addr v := by
  simp only [Proof.bytesAt, kept.memory taskSpace]

include kept taskSpace in
theorem Pid1Kept.filled {start stop : Nat} {byte : UInt8} :
    Control.filled u start stop byte ↔ Control.filled s start stop byte := by
  simp only [Control.filled, kept.gateByte taskSpace]

include kept taskSpace in
theorem Pid1Kept.frameWord (addr value : Nat) :
    Control.frameWord u addr value ↔ Control.frameWord s addr value := by
  simp only [Control.frameWord, kept.memory taskSpace]

end Kept


/-! ## The fields -/

theorem mapping_backing_page {sp : AddressSpace} {addr m pb} (hit : sp.mappingAt? addr = some m)
    (back : m.backing = some pb) :
    (sp.pages[addr / BackingStore.pageSize]?).bind (·.backing) = some pb := by
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at hit
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨d, raw, ⟨_, _⟩, _, rfl⟩ := hit
  change sp.pages[addr / BackingStore.pageSize]? = some d at raw
  rw [raw]
  exact back

theorem first_state (h : List Edge) (e : Edge) :
    ((h ++ [e]).head?.map (·.before)).getD e.after = (h.head?.map (·.before)).getD e.before := by
  cases h <;> rfl

section Fields
variable {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event}
  (inv : Invariant installed h s w) (kept : Pid1Kept s u)
  (mon : monAt installed (h ++ [⟨s, d, u, es⟩]) =
    {monAt installed h with pos := (monAt installed h).pos + 1})

include inv kept mon in
theorem arrival_terminalPause :
    TerminalPauseContext u → TerminalPauseGuard installed (h ++ [⟨s, d, u, es⟩]) u := by
  intro ctx
  have src : TerminalPauseContext s := by
    rcases ctx with ⟨c, found, pc⟩ | ⟨t', entry, found, pend, nr⟩
    · exact .inl ⟨c, kept.context.symm.trans found, pc⟩
    · obtain ⟨t, t'', ht, ht', _, _, phase⟩ := kept.task
      cases Option.some.inj (found.symm.trans ht')
      rcases phase with same | ⟨c, parked⟩
      · exact .inr ⟨t, entry, ht, same ▸ pend, nr⟩
      · rw [parked] at pend
        simp [Task.Phase.syscallEntry?] at pend
  exact (inv.endpoint.memory.terminalPause src).frame kept.inode (by rw [mon]) (by rw [mon])

include inv kept in
theorem arrival_lowPages :
    ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none := fun a lo hi =>
  (kept.gateByte inv.endpoint.refined.machine.images.taskSpace a).trans
    (inv.endpoint.memory.lowPagesClear a lo hi)

include inv kept in
theorem arrival_lifetime (notPid1 : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1) :
    ChildLifetime (h ++ [⟨s, d, u, es⟩]) u := by
  apply inv.endpoint.refined.lifetime.advance (e := ⟨s, d, u, es⟩) ?_ kept.tasks kept.processes
  · intro _ _ cur
    exact (kept.off cur).elim
  · cases hc : (Edge.mk s d u es).call with
    | none => simp [childAfter, hc]
    | some c => simp [childAfter, hc, notPid1 c hc]

include kept in
theorem arrival_kill : KillCut installed (h ++ [⟨s, d, u, es⟩]) u :=
  ⟨fun user => (kept.notUser user).elim, fun user => (kept.notUser user).elim,
    fun t entry found phase nr => (kept.noKill t entry found phase nr).elim⟩

include inv kept in
theorem arrival_images : Control.ImageLayout (h ++ [⟨s, d, u, es⟩]) u := by
  have old := inv.endpoint.refined.machine.images
  obtain ⟨arg, cfg, choice, space, boot, vm, extent, mapped⟩ := old.source
  refine ⟨?_, arg, cfg, choice, space, ?_, ?_, ?_, ?_⟩
  · intro t' found'
    obtain ⟨t, t'', ht, ht', sp, _, _⟩ := kept.task
    cases Option.some.inj (found'.symm.trans ht')
    exact sp.trans (old.taskSpace t ht)
  · rw [first_state h ⟨s, d, u, es⟩]
    exact boot
  · rw [kept.space]
    exact vm
  · exact Nat.le_trans extent kept.nextPage
  · intro seg mem off lt
    obtain ⟨map, rd⟩ := mapped seg mem off lt
    exact ⟨map, fun nw small => (kept.bytes space vm _ _).trans (rd nw small)⟩

include inv kept in
theorem arrival_dispatcher : Control.DispatcherFrame u := by
  have old := inv.endpoint.refined.machine.dispatcher
  have taskSpace := inv.endpoint.refined.machine.images.taskSpace
  have ctx := kept.context
  have byte := kept.gateByte taskSpace
  have word := kept.frameWord taskSpace
  have mem := kept.memory taskSpace
  constructor
  · simpa only [ctx] using old.stack
  · simpa only [ctx] using old.clockSession
  · simpa only [ctx, byte] using old.low
  · intro c found pc
    have g := old.secret c (ctx.symm.trans found) pc
    exact ⟨g.pointers, g.arity, g.lengths, g.output, g.capacity, g.arena, g.forward,
      (word _ _).mpr g.pointerWord, (word _ _).mpr g.lengthWord, (word _ _).mpr g.stackArg,
      by simpa only [mem] using g.scalar⟩
  · simpa only [ctx, word] using old.readySeal
  · simpa only [ctx, word] using old.replyCall
  · simpa only [ctx, word] using old.replySeal

include inv kept in
theorem arrival_privateWrites : Control.PrivateWrites u.external := by
  have old := inv.endpoint.refined.machine.privateWrites
  have backing := inv.endpoint.refined.machine.backingPages
  refine ⟨?_, ?_⟩
  · intro space found
    exact old.anonymous space (kept.space ▸ found)
  · intro space found a m bp lookup write back mem
    have found' : s.external.space? ⟨0⟩ = some space := kept.space ▸ found
    rcases kept.filePages bp mem with prior | fresh
    · exact old.disjoint space found' a m bp lookup write back prior
    · have low := (backing space found').allocated _ bp (mapping_backing_page lookup back)
      exact absurd fresh (Nat.not_le.mpr low)

include inv kept in
theorem arrival_backing : Control.PrivateBacking u :=
  inv.endpoint.refined.machine.backingPages.of_frame kept.space kept.nextPage

end Fields


/-! ## Scrub progress -/

/-- A split of `h ++ [e]` is the last edge or a split of `h`. -/
theorem snoc_split {h : List Edge} {e x : Edge} {pre tail : List Edge}
    (split : h ++ [e] = pre ++ x :: tail) :
    (pre = h ∧ x = e ∧ tail = []) ∨ ∃ rest, tail = rest ++ [e] ∧ h = pre ++ x :: rest := by
  rcases List.eq_nil_or_concat tail with rfl | ⟨rest, last, rfl⟩
  · obtain ⟨rfl, eq⟩ := List.append_inj' split rfl
    cases eq
    exact .inl ⟨rfl, rfl, rfl⟩
  · have eq : h ++ [e] = (pre ++ x :: rest) ++ [last] := by
      simpa [List.append_assoc] using split
    obtain ⟨strict, last'⟩ := List.append_inj' eq rfl
    cases last'
    exact .inr ⟨rest, by simp, strict⟩

/-- A STOS region survives an edge that runs no instruction of PID 1. -/
theorem region_other {h : List Edge} {ctx : Machine.ThreadContext} {start count : Nat}
    {byte : UInt8} (reg : Control.StosRegion h ctx start count byte) (e : Edge)
    (off : ∀ i, e.decision = .run i → e.before.external.current ≠ some pid1) :
    Control.StosRegion (h ++ [e]) ctx start count byte := by
  rcases reg with fixed | fixed | ⟨site, dst, pre, entry, tail, original, hist, saved, pc, run,
    selected, base, len, value, live⟩
  · exact .inl fixed
  · exact .inr (.inl fixed)
  · refine .inr (.inr ⟨site, dst, pre, entry, tail ++ [e], original, ?_, saved, pc, run,
      selected, base, len, value, ?_⟩)
    · simp [hist, List.append_assoc]
    · intro edge member i ran active
      rcases List.mem_append.mp member with prior | last
      · exact live edge prior i ran active
      · obtain rfl := List.mem_singleton.mp last
        exact (off i ran active).elim

section Scrub
variable {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event}
  (inv : Invariant installed h s w) (kept : Pid1Kept s u)
  (mon : monAt installed (h ++ [⟨s, d, u, es⟩]) =
    {monAt installed h with pos := (monAt installed h).pos + 1})
  (off : ∀ i, d = .run i → s.external.current ≠ some pid1)

include inv kept off in
theorem stos_other {ctx : Machine.ThreadContext} {start count : Nat} {byte : UInt8}
    (p : Control.StosProgress h s ctx start count byte) :
    Control.StosProgress (h ++ [⟨s, d, u, es⟩]) u ctx start count byte := by
  have g := kept.gateByte inv.endpoint.refined.machine.images.taskSpace
  exact ⟨region_other p.region _ off, p.fixedPositive, p.forward, p.fillByte, p.lower, p.remaining,
    p.noWrap, (kept.filled inv.endpoint.refined.machine.images.taskSpace).mpr p.observed,
    by simpa only [g] using p.nextReadable, by simpa only [g] using p.readableRest⟩

include inv kept mon off in
theorem arrival_scrub : Control.ScrubProgress (h ++ [⟨s, d, u, es⟩]) u := by
  have old := inv.endpoint.refined.machine.scrub
  have taskSpace := inv.endpoint.refined.machine.images.taskSpace
  have ctxEq := kept.context
  have atPause : Control.AtPause u ↔ Control.AtPause s := by
    simp only [Control.AtPause, ctxEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ctx found pc
    obtain ⟨start, count, byte, p⟩ := old.stos ctx (ctxEq.symm.trans found) pc
    exact ⟨start, count, byte, stos_other inv kept off p⟩
  · intro pre x tail split other ctx found pc start count byte p
    rcases snoc_split split with ⟨rfl, rfl, rfl⟩ | ⟨rest, _, strict⟩
    · exact (kept.filled taskSpace).mpr p.observed
    · exact old.peer pre x rest strict other ctx found pc start count byte p
  · intro pause
    have src : Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before := by
      rcases pause with here | ⟨e, member, atp⟩
      · exact .inl (atPause.mp here)
      · rcases List.mem_append.mp member with prior | last
        · exact .inr ⟨e, prior, atp⟩
        · obtain rfl := List.mem_singleton.mp last
          exact .inl atp
    exact (kept.filled taskSpace).mpr (old.terminal src)
  · intro cut
    have src : Control.PauseGuardCut s := by
      rcases cut with ⟨c, found, pc⟩ | ⟨t', entry, found, phase, nr⟩
      · exact .inl ⟨c, ctxEq.symm.trans found, pc⟩
      · obtain ⟨t, t'', ht, ht', _, _, same⟩ := kept.task
        cases Option.some.inj (found.symm.trans ht')
        rcases same with same | ⟨c, parked⟩
        · exact .inr ⟨t, entry, ht, same ▸ phase, nr⟩
        · rw [parked] at phase
          rcases phase with bad | bad <;> cases bad
    have guard := old.pauseGuard src
    apply guard.of_frame kept.inode
    · change (monAt installed (h ++ [⟨s, d, u, es⟩])).truncateAttempted = _
      rw [mon]
    · change (monAt installed (h ++ [⟨s, d, u, es⟩])).session.phase = _
      rw [mon]

end Scrub


/-! ## Wire refinement -/

section Wire
variable {s u : KernelState} (kept : Pid1Kept s u)
  (taskSpace : ∀ t, s.external.task? pid1 = some t → t.space = ⟨0⟩)

include kept in
/-- A call of PID 1 completed from the successor is a resume of PID 1's blocked call, the same
call from the source, on the same held description. -/
theorem Pid1Kept.call {d' : Decision} {v : KernelState} {es' : List Event} {c : Call}
    (call : (Edge.mk u d' v es').call = some c) (pid : c.tid = pid1) :
    (Edge.mk s d' v es').call = some c ∧
      callFileId (Edge.mk u d' v es') c = callFileId (Edge.mk s d' v es') c ∧
      (Edge.mk u d' v es').callFile c = (Edge.mk s d' v es').callFile c ∧
      (∃ a, d' = .resume pid1 a) ∧
      ∃ t t', s.external.task? pid1 = some t ∧ u.external.task? pid1 = some t' ∧ t'.phase = t.phase := by
  have act := call_actor call
  rw [pid] at act
  obtain ⟨t, t', ht, ht', _, held, phase⟩ := kept.task
  cases d' with
  | reply a => exact (kept.off act).elim
  | run i => exact (kept.off act).elim
  | resume tid a =>
    obtain rfl := Option.some.inj act
    have same : t'.phase = t.phase := by
      rcases phase with same | ⟨ctx, parked⟩
      · exact same
      · simp [Edge.call, ht', parked, bind, Option.bind] at call
    have eqCall : (Edge.mk u (.resume pid1 a) v es').call = (Edge.mk s (.resume pid1 a) v es').call := by
      simp only [Edge.call, ht, ht', same, bind, Option.bind]
    refine ⟨eqCall ▸ call, ?_, ?_, ⟨a, rfl⟩, t, t', ht, ht', same⟩
    · simp only [callFileId, ht, ht', held, bind, Option.bind]
    · simp only [Edge.callFile, ht, ht', held, bind, Option.bind]
      cases hw : t.heldWait with
      | none => rfl
      | some w =>
        cases hr : w.references.head? with
        | none => simp [hr]
        | some r =>
          simp only [hr]
          exact kept.held t w r ht hw (List.mem_of_head? hr)
  | _ => simp [Edge.call] at call

include kept in
theorem Pid1Kept.sessionCall {d' : Decision} {v : KernelState} {es' : List Event} {c : Call}
    {ch : SessionFd} (call : (Edge.mk u d' v es').call = some c) (pid : c.tid = pid1)
    (old : SessionFd.call ch installed ⟨s, d', v, es'⟩ c) :
    SessionFd.call ch installed ⟨u, d', v, es'⟩ c := by
  obtain ⟨_, ident, file, _⟩ := kept.call call pid
  obtain ⟨fd, ofd, f, found, sock, peer⟩ := old
  exact ⟨fd, ident.trans ofd, f, file.trans found, sock, (kept.peer f).trans peer⟩

include kept taskSpace in
theorem Pid1Kept.recordMemory (rx : Received) (p : Phase) (ready : Bool) (next : Nat) :
    RecordMemory u rx p ready next ↔ RecordMemory s rx p ready next := by
  cases p <;> simp only [RecordMemory, keysAt, kept.bytesAt taskSpace]

include kept taskSpace in
theorem Pid1Kept.sendRecord (rx : Received) (f : Frame) (next : Phase) (w : Cursor) :
    SendRecord u rx f next w ↔ SendRecord s rx f next w := by
  cases next <;> simp only [SendRecord, kept.recordMemory taskSpace, kept.bytesAt taskSpace]

end Wire

section WireEdge
variable {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event}
  (kept : Pid1Kept s u) (taskSpace : ∀ t, s.external.task? pid1 = some t → t.space = ⟨0⟩)
  (mon : monAt installed (h ++ [⟨s, d, u, es⟩]) =
    {monAt installed h with pos := (monAt installed h).pos + 1})
  (out : es.filterMap installed.vsock.output = [])
  (off : ∀ i, d = .run i → s.external.current ≠ some pid1)

include kept in
theorem site_kept : siteAt (h ++ [⟨s, d, u, es⟩]) u = siteAt h s := by
  have loc : Proof.enterSite u = none := kept.noSite
  simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, loc, Option.getD_none]

include out off in
theorem lastWire_kept {pre : List Edge} {call : Edge} {mode : Bool}
    (old : LastWireCall h pre call installed.vsock mode) :
    LastWireCall (h ++ [⟨s, d, u, es⟩]) pre call installed.vsock mode := by
  apply old.snoc
  · rintro user ⟨i, run⟩
    exact (off i run user.1).elim
  · intro _ _
    exact out
  · intro _
    cases d with
    | run i => simp [wireSyscallEntry, off i rfl]
    | _ => rfl

include kept taskSpace mon in
theorem cursor_kept {p : ReadPart} {base : Nat} {copied : ByteArray}
    (old : ReadCursor installed h s p base copied) :
    ReadCursor installed (h ++ [⟨s, d, u, es⟩]) u p base copied :=
  ⟨by rw [mon]; exact old.pending, old.remaining, (kept.bytesAt taskSpace _ _).mpr old.buffer,
    by rw [mon]; exact old.header⟩

include out in
theorem outs_kept :
    vsockOut installed.vsock (history (h ++ [⟨s, d, u, es⟩])) =
      vsockOut installed.vsock (history h) := by
  simp [vsockOut, out]

include kept taskSpace mon out off in
theorem pendingSend_kept {d' : Decision} {v : KernelState} {es' : List Event} {c : Call}
    {pre : List Edge} {issued : Edge} {old : Cursor} {ch : SessionFd} {f : Frame} {next : Phase}
    {b : Bool} {j : Nat}
    (core : RxCore (rxAt installed (h ++ [⟨s, d, u, es⟩])) (rxAt installed h))
    (call : (Edge.mk u d' v es').call = some c) (pid : c.tid = pid1)
    (prior : PendingSend installed h ⟨s, d', v, es'⟩ c w pre issued old ch f next b j) :
    PendingSend installed (h ++ [⟨s, d, u, es⟩]) ⟨u, d', v, es'⟩ c w pre issued old ch f next b j := by
  have outs := outs_kept (h := h) (s := s) (d := d) (u := u) out
  have frames : framesAt installed (h ++ [⟨s, d, u, es⟩]) = framesAt installed h := by
    simp only [framesAt, sessionFrames, outs]
  have raw : rawAt installed (h ++ [⟨s, d, u, es⟩]) = rawAt installed h := by
    simp only [rawAt, outs]
  obtain ⟨_, _, _, ⟨a, rfl⟩, t, t', ht, ht', same⟩ := kept.call call pid
  refine ⟨lastWire_kept out off prior.origin, prior.pc, ?_, prior.prepared, ?_, prior.args,
    kept.sessionCall call pid prior.fd, ?_, (kept.bytesAt taskSpace _ _).mpr prior.source,
    frames.trans prior.completeFrames, prior.oldBoundary, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Site.output (site_kept kept)).trans prior.owner
  · rw [mon]; exact prior.phase
  · change (channels (vsockOut installed.vsock (history (h ++ [⟨s, d, u, es⟩])))).active.lookup _ = _
    rw [outs]; exact prior.channel
  · rw [raw, mon]; exact prior.prefixBytes
  · rw [mon]; exact prior.bounds
  · rw [mon]; exact prior.cursor
  · rw [mon]; exact prior.replyAttempt
  · have it := prior.iterator
    rw [mon]
    obtain ⟨task, entry, iter, found, rest⟩ := it
    cases Option.some.inj (found.symm.trans ht)
    exact ⟨t', entry, iter, ht', same.trans rest.1, rest.2⟩
  · exact (kept.sendRecord taskSpace _ _ _ _).mpr ((core.sendRecord s f next old).mpr prior.record)

include kept taskSpace mon out off in
theorem wire_kept
    (core : RxCore (rxAt installed (h ++ [⟨s, d, u, es⟩])) (rxAt installed h))
    (old : WireRefinement installed h s w) :
    WireRefinement installed (h ++ [⟨s, d, u, es⟩]) u w := by
  have site := site_kept (h := h) (d := d) (es := es) kept
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ user
    exact (kept.notUser user).elim
  · intro d' v es' c edge owner call pid nr
    obtain ⟨scall, _⟩ := kept.call call pid
    obtain ⟨pre, issued, p, base, copied, ch, origin, pc, cur, fd, baseEq, ptr, len⟩ :=
      old.reading d' v es' c (by rw [← site]; exact owner) scall pid nr
    exact ⟨pre, issued, p, base, copied, ch, lastWire_kept out off origin, pc,
      cursor_kept kept taskSpace mon cur, kept.sessionCall call pid fd, baseEq, ptr, len⟩
  · intro user
    exact (kept.notUser user).elim
  · intro d' v es' c edge owner call pid nr
    obtain ⟨scall, _⟩ := kept.call call pid
    obtain ⟨pre, issued, oldC, ch, f, next, b, j, pending⟩ :=
      old.sending d' v es' c (by rw [← site]; exact owner) scall pid nr
    exact ⟨pre, issued, oldC, ch, f, next, b, j,
      pendingSend_kept kept taskSpace mon out off core call pid pending⟩
  · intro user
    exact (kept.notUser user).elim
  · intro user
    exact (kept.notUser user).elim
  · intro user
    exact (kept.notUser user).elim
  · intro user
    exact (kept.notUser user).elim
  · intro user
    exact (kept.notUser user).elim
  · intro key owner phase
    rw [mon] at phase
    obtain ⟨resp, derived, size, mem⟩ := old.attested key (by rw [← site]; exact owner) phase
    obtain ⟨pre, edge, post, raw, doc, hist, seen, parsed, scalar⟩ := resp
    exact ⟨⟨pre, edge, post ++ [⟨s, d, u, es⟩], raw, doc, by simp [hist, List.append_assoc], seen,
      parsed, scalar⟩, core.sk.trans derived, size, (kept.bytesAt taskSpace _ _).mpr mem⟩

end WireEdge

/-! ## Attempt refinement -/

/-- An appended edge extends each attempt window by at most that edge. -/
theorem attemptEdges_snoc (h : List Edge) (e : Edge) (q : Attempt) :
    ∃ T, attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q ++ T ∧
      ∀ x ∈ T, x = e := by
  have key : ∃ T, (h ++ [e]).take ((q.finishAt.getD (h ++ [e]).length) + 1) =
      h.take ((q.finishAt.getD h.length) + 1) ++ T ∧ ∀ x ∈ T, x = e := by
    refine ⟨[e].take ((q.finishAt.getD (h ++ [e]).length) + 1 - h.length), ?_, ?_⟩
    · rw [List.take_append]
      congr 1
      cases hf : q.finishAt with
      | some f => rfl
      | none => simp [List.take_of_length_le]; exact List.take_of_length_le (by omega)
    · intro x hx
      exact List.mem_singleton.mp (List.mem_of_mem_take hx)
  obtain ⟨T, eq, only⟩ := key
  unfold attemptEdges
  rw [eq, List.drop_append]
  exact ⟨_, rfl, fun x hx => only x (List.mem_of_mem_drop hx)⟩

theorem outputReader_snoc {h : List Edge} {e : Edge} {q : Attempt} {sink : PipeId}
    {reader : OpenFileId} (old : OutputReader (history h) q sink reader) :
    OutputReader (history (h ++ [e])) q sink reader := by
  obtain ⟨T, eq, _⟩ := attemptEdges_snoc h e q
  obtain ⟨x, member, rest⟩ := old.birth
  exact ⟨⟨x, by rw [eq]; exact List.mem_append_left _ member, rest⟩⟩

theorem attemptProcesses_snoc {h : List Edge} {e : Edge} {q : Attempt}
    (notPid1 : ∀ c, e.call = some c → c.tid ≠ pid1)
    (old : AttemptProcesses (attemptEdges (history h) q) q) :
    AttemptProcesses (attemptEdges (history (h ++ [e])) q) q := by
  obtain ⟨T, eq, only⟩ := attemptEdges_snoc h e q
  rw [eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tid child
    obtain ⟨lo, hi, x, member, rest⟩ := old.child tid child
    exact ⟨lo, hi, x, List.mem_append_left _ member, rest⟩
  · intro failed
    obtain ⟨none, noFork⟩ := old.prepareFailed failed
    refine ⟨none, fun x member c call pid => ?_⟩
    rcases List.mem_append.mp member with prior | last
    · exact noFork x prior c call pid
    · obtain rfl := only x last
      exact (notPid1 c call pid).elim
  · intro failed setup
    obtain ⟨none, x, member, rest⟩ := old.forkFailed failed setup
    exact ⟨none, x, List.mem_append_left _ member, rest⟩
  · intro n kill
    obtain ⟨tid, child, x, member, rest⟩ := old.kill n kill
    exact ⟨tid, child, x, List.mem_append_left _ member, rest⟩

/-- The attempt refinement at the successor, from the drain claim. -/
theorem arrival_attempts {h : List Edge} {e : Edge}
    (old : AttemptRefinement installed (history h))
    (notPid1 : ∀ c, e.call = some c → c.tid ≠ pid1)
    (mon : monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos + 1})
    (drains : ChildDrains installed (history (h ++ [e]))) :
    AttemptRefinement installed (history (h ++ [e])) := by
  have same : (monitor installed (history (h ++ [e]))).attempts =
      (monitor installed (history h)).attempts := by
    change (monAt installed (h ++ [e])).attempts = _
    rw [mon]
  refine ⟨?_, drains.drain, drains.beforeWaitDrained, ?_⟩
  · intro i q pos sink found
    rw [same] at pos
    obtain ⟨reader, born⟩ := old.reader i q pos sink found
    exact ⟨reader, outputReader_snoc born⟩
  · intro i q pos
    rw [same] at pos
    exact attemptProcesses_snoc notPid1 (old.processes i q pos)

/-! ## The witness -/

/-- The arrival facts of an emitting edge of a task other than PID 1 outside `/engine`, under
`GateChildArrival`'s premises, from the premise on PID 1's state across the edge
(`ChildEmitKeepsPid1`) and the premise on the attempt drains (`ChildEmitAttempts`, reduced in
`Sub/ChildAssembly/EmitAttempts.lean`). -/
theorem child_arrival_facts (marker : GateChildMarker) (keeps : ChildEmitKeepsPid1)
    (attempts : ChildEmitAttempts)
    {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event} {tid : Tid}
    (inv : Invariant installed h s w) (mi : MachineInv s) (gate : engineTurn s d = false)
    (act : actor s d = some tid) (other : tid ≠ pid1) (step : Engine.step P s d = .next u es)
    (frame : ChildFrame ⟨s, d, u, es⟩) (emit : Emitting h s d)
    (facts : EdgeFacts installed ⟨s, d, u, es⟩) (_target : MachineInv u) :
    Cleanup.ArrivalFacts h w ⟨s, d, u, es⟩ := by
  have kept := keeps inv mi gate act other step frame emit
  have mon := child_mon marker inv mi frame facts act other gate step
  have taskSpace := inv.endpoint.refined.machine.images.taskSpace
  obtain ⟨out, log⟩ := frame.isolated
  have notPid1 : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1 := by
    intro c call
    have a := call_actor call
    rw [act] at a
    cases Option.some.inj a
    exact other
  have off : ∀ i, d = .run i → s.external.current ≠ some pid1 := by
    intro i run cur
    subst run
    have here : s.external.current = some tid := act
    rw [cur] at here
    exact other (Option.some.inj here).symm
  have core := rx_core (h := h) notPid1 log
  have nonempty : h ≠ [] := by
    rintro rfl
    obtain ⟨task, found⟩ := actor_task mi act step
    obtain ⟨i, q, active, _, _⟩ := active_child inv other found
    simp [monAt, monitor] at active
  exact {
    record := fun atRecord => (kept.off atRecord.1).elim
    serving := fun cur => (kept.off cur).elim
    send := fun cur => (kept.off cur).elim
    paused := fun cur => (kept.off cur).elim
    terminalPause := arrival_terminalPause inv kept mon
    createOpen := fun sel => (kept.notSelected sel).elim
    sendPending := by
      unfold SendPendingCut
      rw [mon]
      exact inv.endpoint.memory.sendPending
    lowPagesClear := arrival_lowPages inv kept
    wire := fun _ => wire_kept kept taskSpace mon out off core (inv.endpoint.refined.wire nonempty)
    attempts := arrival_attempts inv.endpoint.refined.attempts notPid1 mon
      (attempts inv mi gate act other step frame emit facts)
    machine := Successor.machine_of_layout (arrival_images inv kept)
      (arrival_scrub inv kept mon off) (arrival_dispatcher inv kept) (arrival_privateWrites inv kept)
      (arrival_backing inv kept) (fun sel => (kept.notSelected sel).elim)
      (fun sel => (kept.notSelected sel).elim)
    kill := arrival_kill kept
    lifetime := arrival_lifetime inv kept notPid1 }

/-- `GateChildArrival`: the shared emitting-arrival assembly applied to the arrival facts,
from the premises `ChildEmitKeepsPid1` and `ChildEmitAttempts`. -/
theorem gate_child_arrival (marker : GateChildMarker) (keeps : ChildEmitKeepsPid1)
    (attempts : ChildEmitAttempts) : GateChildArrival :=
  fun inv mi gate act other step frame emit facts target =>
    Cleanup.child_arrival_of_facts inv mi target step emit facts
      (child_arrival_facts marker keeps attempts inv mi gate act other step frame emit facts target)

end ProvableZdr.Gate.Proof.Sub.PhaseWindows

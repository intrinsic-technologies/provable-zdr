import ProvableZdr.Gate.Proof.Engine
import LinuxUserProofs.VM.Quiet
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- Filesystem facts at the endpoint, including during creation and truncation. -/
structure ModelFileShape (fs : FileSystem) : Prop where
  root : fs.root? = some 0
  directory : (fs.directories.get? 0).isSome = true
  model : ∀ md, fs.metadata.get? 7 = some md →
    md.kind = .regular ∧ md.mode = 0o444 ∧ md.owner = 0 ∧ md.group = 0 ∧
      ∃ dir, fs.directories.get? 0 = some dir ∧ dir.entries.get? Llama2c.ckptName = some (.known 7)
  capacity : fs.contents.toList.foldl (fun n kv => n + kv.2.pages.length * BackingStore.pageSize) 0 ≤ rootCapacityBytes
  name : ∀ dir, fs.directories.get? 0 = some dir → ∀ entry,
    dir.entries.get? Llama2c.ckptName = some entry → entry = .known 7

theorem shape_after {e} (files : OnlyModelFile e) : ModelFileShape e.after.external.fileSystem := by
  obtain ⟨_, ⟨_,root,dir⟩, _, model, cap, _, _, _, names, _⟩ := files
  refine ⟨root, dir, model, cap, ?_⟩
  intro d hd
  obtain ⟨_,_,_,_,_,name⟩ := names d hd
  exact name

theorem onlyModelFile_of_frame {e} (shape : ModelFileShape e.before.external.fileSystem)
    (frame : FileSystemUnchanged e.before e.after) : OnlyModelFile e := by
  obtain ⟨tree, backing⟩ := frame
  have bytes (id c) (found : e.before.external.fileSystem.contents.get? id = some c) :
      ∀ p ∈ c.pages, ∀ off < BackingStore.pageSize,
        e.before.external.backing.read p off = e.after.external.backing.read p off := by
    intro p hp off bound
    apply (backing p _ off bound).symm
    exact List.mem_flatMap.mpr ⟨(id,c), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, hp⟩
  unfold OnlyModelFile UnchangedModel
  dsimp only
  rw [tree]
  refine ⟨.inl ⟨rfl, bytes 7⟩, ⟨shape.root,shape.root,shape.directory⟩, .inl rfl, shape.model,
    shape.capacity, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, fun id c _ => bytes id c⟩
  intro d hd
  exact ⟨d, hd, rfl, rfl, fun _ _ => rfl, shape.name d hd⟩

private theorem init_socket_none {p exe argv envp cfg boot choice s}
    (h : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) (id : SocketId) :
    s.external.socket? id = none := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build h
  rfl

theorem boot_socket_none {b s} (loaded : sBoot installed gateElf b = some s) (id : SocketId) :
    s.external.socket? id = none := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    exact init_socket_none (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) loaded id

theorem shape_with_socket {h s w id sock} (inv : Invariant installed h s w)
    (found : s.external.socket? id = some sock) : ModelFileShape s.external.fileSystem := by
  cases inv.reached with
  | boot _ loaded => rw [boot_socket_none loaded] at found; contradiction
  | @snoc h before d _ es _ _ => exact shape_after (inv.edges ⟨before,d,s,es⟩ (by simp)).files

/-- The socket view normalizes the private state of epoll descriptions. Socket
and pipe targets, including their identities, survive that normalization. -/
private def ioTarget (f : OpenFile) : Option (SocketId ⊕ PipeId) :=
  match f.target with | .socket id => some (.inl id) | .pipe id => some (.inr id) | _ => none

private def maskFile (f : OpenFile) : OpenFile :=
  match f.target.testEpoll with | .is _ => {f with target := .epoll {}} | .isNot | .unknown => f

private theorem io_mask (f : OpenFile) : ioTarget (maskFile f) = ioTarget f := by
  obtain ⟨t, fields⟩ := f
  cases t <;> rfl

private theorem bind_mask (f : Option OpenFile) :
    (f.map maskFile).bind ioTarget = f.bind ioTarget := by
  cases f with
  | none => rfl
  | some x => exact io_mask x

private theorem descriptor_io {s u : KernelState} (view : engineSocketView u = engineSocketView s)
    (tid : Tid) (fd : DescriptorNumber) :
    (descriptorFile? u tid fd).bind ioTarget = (descriptorFile? s tid fd).bind ioTarget := by
  have machine := congrArg EngineSocketView.machine view
  have task := congrArg (fun x : KernelState => x.external.task? tid) machine
  have table (id : FileTableId) := congrArg (fun x : KernelState => x.external.fileTable? id) machine
  change u.external.task? tid = s.external.task? tid at task
  have files (id : OpenFileId) : (u.external.openFiles.openFiles.get? id).bind ioTarget =
      (s.external.openFiles.openFiles.get? id).bind ioTarget := by
    have eq := congrArg (fun x : EngineSocketView => (x.file id).bind ioTarget) view
    change ((u.external.openFiles.openFiles.get? id).map maskFile).bind ioTarget =
      ((s.external.openFiles.openFiles.get? id).map maskFile).bind ioTarget at eq
    simpa only [bind_mask] using eq
  unfold descriptorFile?
  rw [task]
  cases ht : s.external.task? tid with
  | none => rfl
  | some t =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    change ((u.external.fileTable? t.fileTable).bind _).bind ioTarget =
      ((s.external.fileTable? t.fileTable).bind _).bind ioTarget
    have same : u.external.fileTable? t.fileTable = s.external.fileTable? t.fileTable := table _
    rw [same]
    cases hf : s.external.fileTable? t.fileTable with
    | none => rfl
    | some tab =>
      change ((tab.descriptors.get? fd).bind _).bind ioTarget = ((tab.descriptors.get? fd).bind _).bind ioTarget
      cases hx : tab.descriptors.get? fd with
      | none => rfl
      | some entry => exact files entry.openFileId

theorem socketFree_of_view {s u : KernelState} (view : engineSocketView u = engineSocketView s)
    (free : EngineSocketFree s) : EngineSocketFree u := by
  intro tid task space ht hs exe fd opened hf sid socket
  have machine := congrArg EngineSocketView.machine view
  have tasks : u.external.task? tid = s.external.task? tid :=
    congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine) (fun (x : KernelState) => x.external.task? tid) machine
  have spaces : u.external.space? task.space = s.external.space? task.space :=
    congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine) (fun (x : KernelState) => x.external.space? task.space) machine
  have io := descriptor_io view tid fd
  rw [hf] at io
  have key : ioTarget opened = some (.inl sid) := by simp [ioTarget, socket]
  change ioTarget opened = _ at io
  rw [key] at io
  cases src : descriptorFile? s tid fd with
  | none => rw [src] at io; contradiction
  | some f =>
    rw [src] at io
    change some (.inl sid) = ioTarget f at io
    have no := free tid task space (tasks ▸ ht) (spaces ▸ hs) exe fd f src
    unfold ioTarget at io
    split at io <;> simp_all

theorem network_pid1Quiet {s u} (quiet : Cleanup.Pid1SignalsQuiet s.external)
    (view : engineSocketView u = engineSocketView s) : Cleanup.Pid1SignalsQuiet u.external := by
  have frame := congrArg EngineSocketView.machine view
  exact quiet.of_tables
    (congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun k : KernelState => k.external.tasks) frame)
    (congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun k : KernelState => k.external.processes) frame)

theorem network_pid1Process {s u} (facts : Pid1ProcessFacts s.external)
    (view : engineSocketView u = engineSocketView s) : Pid1ProcessFacts u.external := by
  have frame := congrArg EngineSocketView.machine view
  apply facts.of_tables
  · exact congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun x : KernelState => x.external.hostFacts.nestedPidNamespace) frame
  · exact congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun x : KernelState => x.external.namespaceReaper) frame
  · exact congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun x : KernelState => x.external.tasks) frame
  · exact congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun x : KernelState => x.external.processes) frame

theorem network_edge {h s w id event u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.network id event) = .next u es)
    (view : engineSocketView u = engineSocketView s) : EdgeFacts installed ⟨s,.network id event,u,es⟩ := by
  have machine := congrArg EngineSocketView.machine view
  obtain ⟨sock, found, _⟩ := network_enabled_of_step step
  have tree : u.external.fileSystem = s.external.fileSystem :=
    congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine) (fun (x : KernelState) => x.external.fileSystem) machine
  have backing : u.external.backing = s.external.backing :=
    congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine) (fun (x : KernelState) => x.external.backing) machine
  have frame : FileSystemUnchanged s u := ⟨tree, fun _ _ _ _ => by rw [backing]⟩
  refine ⟨onlyModelFile_of_frame (shape_with_socket inv found) frame, inv.endpoint.sockets,
    socketFree_of_view view inv.endpoint.sockets, ?_, by intro c eq; contradiction, by intro tid eq; contradiction⟩
  intro tid
  have same : u.external.tty? tid = s.external.tty? tid :=
    congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine) (fun (x : KernelState) => x.external.tty? tid) machine
  change ttyWritten s u tid = []
  unfold ttyWritten
  rw [same]
  cases eq : s.external.tty? tid <;> simp

/-- A network decision emits no events. (In the proofs package every socket is VSOCK and the handler
logs nothing; the hypothesis is kept for its callers.) -/
theorem network_no_events {s id event u es}
    (_protocols : ∀ id sock, s.external.socket? id = some sock → ∃ st, sock.protocolState = .vsock st)
    (step : Engine.step P s (.network id event) = .next u es) :
    es = [] := by
  obtain ⟨sock, found, enabled⟩ := network_enabled_of_step step
  exact (network_step found enabled step).2

theorem network_silent {s id event u es}
    (step : Engine.step P s (.network id event) = .next u es) (empty : es = []) :
    ChildFrame ⟨s,.network id event,u,es⟩ := by
  apply ChildFrame.other
  · change es.filterMap installed.vsock.output = []
    rw [empty]
    rfl
  · exact congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine) (fun (k : KernelState) => k.external.drivers.nsmRequests)
      (congrArg EngineSocketView.machine (network_view step))

theorem network_observations {h : List Edge} {s id event u es}
    (quiet : ChildFrame ⟨s,.network id event,u,es⟩)
    (noEvents : es = []) :
    let e := Edge.mk s (.network id event) u es
    rxAt installed (h ++ [e]) = rxAt installed h ∧
    monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos + 1} := by
  subst es
  let e := Edge.mk s (.network id event) u []
  have ns := nsm_silent quiet.isolated.2
  have call : e.call = none := rfl
  have actor : e.actor = none := rfl
  have out : e.events = [] := rfl
  change installed.nsm.observe e = ([], []) at ns
  have same (a : Monitor) : observe installed a e = a := by
    simp [observe, call, out, ns, Id.run, bind, pure, forIn]
    rfl
  constructor
  · change rxAt installed (h ++ [e]) = _
    simp [rxAt, received, List.filterMap_append, call, actor, out, ns, bind, Option.bind]
  · change monAt installed (h ++ [e]) = _
    simp [monAt, monitor, List.foldl_append, same]

private theorem memory_of_view {s u : KernelState} (view : engineSocketView u = engineSocketView s)
    (addr n : Nat) : memory u pid1 addr n = memory s pid1 addr n := by
  have eq := congrArg (fun x : KernelState => memory x pid1 addr n) (congrArg EngineSocketView.machine view)
  exact eq

theorem cuts_of_view {h s w id event u es} (inv : Invariant installed h s w)
    (view : engineSocketView u = engineSocketView s)
    (inputs : rxAt installed (h ++ [⟨s,.network id event,u,es⟩]) = rxAt installed h)
    (session : (monAt installed (h ++ [⟨s,.network id event,u,es⟩])).session =
      (monAt installed h).session) :
    (attempted : (monAt installed (h ++ [⟨s,.network id event,u,es⟩])).truncateAttempted =
      (monAt installed h).truncateAttempted) →
    MachineCuts installed (h ++ [⟨s,.network id event,u,es⟩]) u w := by
  intro attempted
  have phase := congrArg Session.phase session
  have machine := congrArg EngineSocketView.machine view
  have cur : u.external.current = s.external.current := (congrArg (a₁ := (engineSocketView u).machine)
    (a₂ := (engineSocketView s).machine) (fun x => x.external.current) machine)
  have rip := congrArg (fun x : KernelState => x.RIP) machine
  change u.RIP = s.RIP at rip
  have task := congrArg (fun x : KernelState => x.external.task? pid1) machine
  change u.external.task? pid1 = s.external.task? pid1 at task
  have reg := congrArg (fun x : KernelState => x.regValue .rdx) machine
  change u.regValue .rdx = s.regValue .rdx at reg
  have mem (addr : Nat) (bs : ByteArray) : bytesAt u addr bs ↔ bytesAt s addr bs := by
    unfold bytesAt
    rw [memory_of_view view]
  have keys (k : Keys) : keysAt u k ↔ keysAt s k := by simp only [keysAt, mem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, SendPendingCut.frame inv.endpoint.memory.sendPending session,
    fun a lo hi => (congrArg (fun state => Control.gateByte state a) machine).trans
      (inv.endpoint.memory.lowPagesClear a lo hi)⟩
  · intro atRec
    have old : AtRecord s := by simpa only [AtRecord, cur, task, rip] using atRec
    have info := inv.endpoint.memory.record old
    rw [inputs, phase]
    cases hp : (monAt installed h).session.phase <;> rw [hp] at info <;>
      simp only [RecordMemory, mem, keys] at info ⊢ <;> exact info
  · intro who pc
    rw [cur] at who
    rw [rip] at pc
    simpa only [inputs, mem, keys] using inv.endpoint.memory.serving who pc
  · intro who pc
    rw [cur] at who
    rw [rip] at pc
    simpa only [phase, mem, reg] using inv.endpoint.memory.send who pc
  · intro who pc off bound
    rw [cur] at who
    rw [rip] at pc
    exact (mem _ _).mpr (inv.endpoint.memory.paused who pc off bound)

  · intro ctx
    have context := congrArg Control.scrubContext machine
    change Control.scrubContext u = Control.scrubContext s at context
    have prior : TerminalPauseContext s := by
      simpa only [TerminalPauseContext, context, task] using ctx
    apply (terminalPause_of_pauseGuard inv.endpoint.refined.machine.scrub.pauseGuard prior).frame _ attempted phase
    exact congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun k => k.external.fileSystem.contents.get? 7) machine
  · exact inv.endpoint.memory.createOpen.frame
      (fun selected => by simpa only [Control.selected, cur, task] using selected) rip phase

theorem overflow_of_view {h s w id event u es} (inv : Invariant installed h s w)
    (view : engineSocketView u = engineSocketView s)
    (mon : monAt installed (h ++ [⟨s,.network id event,u,es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos + 1}) :
    OverflowCleanup installed (h ++ [⟨s,.network id event,u,es⟩]) u := by
  intro seen
  have previous : OverflowSeen h := by
    obtain ⟨e, mem, late⟩ := seen
    rcases List.mem_append.mp mem with old | last
    · exact ⟨e, old, late⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨c, _, call, _⟩ := late
      contradiction
  obtain ⟨phase, attempt, closed⟩ := inv.endpoint.overflow previous
  rw [mon]
  refine ⟨phase, attempt, ?_⟩
  intro cleanup
  have machine := congrArg EngineSocketView.machine view
  have rip := congrArg (fun (x : KernelState) => x.RIP) machine
  change u.RIP = s.RIP at rip
  have cur := congrArg (fun (x : KernelState) => x.external.current) machine
  change u.external.current = s.external.current at cur
  have old := closed (by simpa only [cur, rip] using cleanup)
  intro fd file hu pipe same
  have eq := descriptor_io view pid1 fd
  rw [hu] at eq
  change ioTarget file = _ at eq
  have key : ioTarget file = some (.inr pipe) := by simp [ioTarget, same]
  rw [key] at eq
  cases src : descriptorFile? s pid1 fd with
  | none => rw [src] at eq; contradiction
  | some f =>
    rw [src] at eq
    change some (.inr pipe) = ioTarget f at eq
    have no := old fd f src
    unfold ioTarget at eq
    split at eq <;> simp_all

end ProvableZdr.Gate.Proof

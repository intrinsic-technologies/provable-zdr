import ProvableZdr.Gate.Contracts.Boot.AttestPhase
import ProvableZdr.Gate.Contracts.Boot.SocketAction
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.Cleanup.ChildFlag
import ProvableZdr.Gate.Contracts.Wire.InitialRecord

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Loader Control

private def tagBss : LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩

set_option maxRecDepth 6000 in
private theorem boot_backing_zero {arg cfg choice} {m : AddressSpace.Mapping} {p : Nat}
    (mp : (Loader.image Qemu.image arg cfg choice).space.mappingAt? 0x5510e0 = some m)
    (bp : m.backing = some p) : (Loader.image Qemu.image arg cfg choice).backing.read p 0xe0 = 0 := by
  obtain ⟨d, page, db⟩ := VM.backingPage_page (show VM.backingPage (Loader.image Qemu.image arg cfg choice).space 0x5510e0 = some p by
    simp [VM.backingPage, mp, bp])
  rw [Std.TreeMap.get?_eq_getElem?] at page
  let bss := tagBss
  let pre := Qemu.image.loads.take 5
  let tail := Qemu.image.loads.drop 6
  have split : Qemu.image.loads = pre ++ bss :: tail := rfl
  let img := pre.foldl (mapSegment Qemu.image) (VM.stackImage Qemu.image arg cfg choice)
  let mapped := mapFresh img 0x408000 333 bss.permissions [] .privateAnonymous false
  have load : mapSegment Qemu.image img bss = mapped :=
    (privconst% ProvableZdr.Gate.Contracts.Cleanup.ChildFlag ProvableZdr.Gate.Proof.Cleanup.flag_segment) img
  rw [VM.image_eq_stack] at page ⊢
  dsimp only at page ⊢
  rw [Qemu.foldl_unshifted,split,List.foldl_append,List.foldl_cons] at page ⊢
  change (tail.foldl (mapSegment Qemu.image) (mapSegment Qemu.image img bss)).space.pages[0x551]? = some d at page
  change (tail.foldl (mapSegment Qemu.image) (mapSegment Qemu.image img bss)).backing.read p 0xe0 = 0
  rw [load] at page ⊢
  have later : ∀ sg ∈ tail, sg.filesz ≤ sg.memsz ∧
      (0x551 * pageSize < pageStart sg.vaddr ∨ sg.bssEnd ≤ 0x551 * pageSize) := by decide +kernel
  rw [VM.foldl_page_eq _ _ _ _ later] at page
  let phys := img.backing.nextPage + 0x149
  have fresh : mapped.space.pages[0x551]? = some ({backing := some phys} : AddressSpace.Page) := by
    dsimp only [mapped]; rw [VM.mapFresh_space]; unfold AddressSpace.mapPages
    rw [VM.mapRegion_pages _ _ _ _ (by decide), ite_eq_left (by decide)]
    rfl
  have dval := Option.some.inj (page.symm.trans fresh)
  rw [dval] at db
  change some phys = some p at db
  have peq := Option.some.inj db
  rw [← peq]
  have below : phys < mapped.backing.nextPage := by
    dsimp only [mapped]; rw [VM.mapFresh_nextPage]; exact Nat.add_lt_add_left (by decide : 329 < 333) _
  rw [VM.read_foldl_below _ _ _ _ _ (by decide) below]
  apply VM.read_clearPages_inside _ _ _ _ _ (by decide)
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by decide : 329 < 333) _⟩

private theorem tag_mapping {h s} (layout : ImageLayout h s) :
    ∃ sp m p, s.external.space? ⟨0⟩ = some sp ∧ sp.mappingAt? 0x5510e0 = some m ∧
      m.backing = some p ∧ m.permissions.allows .read = true := by
  have member : tagBss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  obtain ⟨sp,m,p,vm,mp,back,perm,_⟩ := layout.segment member (show 0x1490e0 < tagBss.memsz by decide)
  exact ⟨sp,m,p,vm,mp,back,by rw [perm]; decide⟩

private theorem tag_read {s : KernelState} {t : Task} {sp : AddressSpace} {m : AddressSpace.Mapping} {p : Nat} {b : UInt8} (ht : s.external.task? pid1 = some t)
    (hs : s.external.space? t.space = some sp) (mp : sp.mappingAt? 0x5510e0 = some m)
    (back : m.backing = some p) (allow : m.permissions.allows .read = true)
    (read : s.external.backing.read p 0xe0 = b) : gateByte s 0x5510e0 = some b := by
  simp [gateByte, ht, hs, AddressSpace.readByte?, AddressSpace.resolve, mp, back, allow,
    show AddressSpace.isUserAddress 0x5510e0 = true by decide,
    show 0x5510e0 % BackingStore.pageSize = 0xe0 by decide, read]

private theorem tag_loaded {arg cfg choice s} (start : s = Loader.build P Qemu.image arg cfg choice pid1)
    (layout : ImageLayout [] s) : gateByte s 0x5510e0 = some 0 := by
  obtain ⟨t,ht,_,sid,_⟩ := VM.build_task Qemu.image arg cfg choice pid1
  rw [← start] at ht
  obtain ⟨sp,m,bp,found,mp,back,allow⟩ := tag_mapping layout
  apply tag_read ht (sid ▸ found) mp back allow
  have imageSpace := VM.build_space P Qemu.image arg cfg choice pid1
  rw [← start] at imageSpace
  rw [← Option.some.inj (imageSpace.symm.trans found)] at mp
  rw [start, VM.build_backing]
  exact boot_backing_zero mp back

/-- The zero is supplied by the ELF loader, for every accepted boot configuration. -/
theorem loaded_tag {b s} (loaded : sBoot installed gateElf b = some s) :
    gateByte s 0x5510e0 = some 0 := by
  have layout := ImageLayout.boot loaded
  obtain ⟨arg,cfg,choice,_,start,_⟩ := layout.source
  exact tag_loaded (arg := arg) (cfg := cfg) (choice := choice) start layout


/-- Observations needed before PID 1 sets ACTIVE and calls readFrame. -/
structure InitialRecordFacts (h : List Edge) (s : KernelState) : Prop where
  tag : bytesAt s 0x5510e0 (octets [0])
  phase : (monAt installed h).session.phase = .attest
  session : rawAt installed h = ByteArray.empty

/-- With no session bytes there is neither a partial frame nor a used nonce. -/
theorem cursor_of_session_empty {m h s w} (inv : Invariant m h s w)
    (empty : rawAt m h = ByteArray.empty) :
    w.tail = none ∧ w.ready = false ∧ w.next = 0 := by
  have frames : framesAt m h = [] := by change records (rawAt m h) = []; rw [empty]; rfl
  have tail := inv.endpoint.tail
  have none : w.tail = none := by
    cases found : w.tail with
    | none => rfl
    | some f =>
      unfold TailSource at tail
      rw [found,empty] at tail
      exact (Nat.not_lt_zero _ tail.1).elim
  have budget := inv.ledger.budget
  simp only [planned, frames, none, Option.toList_none, List.nil_append, List.filterMap_nil] at budget
  refine ⟨none, ?_⟩
  suffices fresh : ∀ {ns r n}, NonceSchedule ns r n → ns = [] → r = false ∧ n = 0 from fresh budget rfl
  intro ns r n sched eq
  cases sched <;> simp_all

/-- Every measured initialization store preserves all three boot observations. -/
theorem initial_record_store {h s w u es} (row : GateCase.MainRipStore)
    (boot : row.pc.toNat ≤ 0x400b56)
    (inv : Invariant installed h s w) (active : gateUser s) (pc : s.RIP = row.pc)
    (facts : InitialRecordFacts h s) (i : StepInputs) (step : Engine.step P s (.run i) = .next u es) :
    InitialRecordFacts (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨v,actual,_,_,held,_⟩ := row.run inv active pc i
  cases Step.Result.next.inj (actual.symm.trans step)
  subst v; subst es
  obtain ⟨_,frame⟩ := held.agrees.grow
  have mon := (Successor.run_observations (h := h) (i := i) active.1
    (show u.external.drivers.nsmRequests = s.external.drivers.nsmRequests by rw [frame])).2
  refine ⟨?_, ?_, ?_⟩
  · change memory u pid1 0x5510e0 1 = some (octets [0])
    rw [GateCase.initialization_store_tag row boot inv active pc i step]
    exact facts.tag
  · rw [mon]; exact facts.phase
  · simpa [rawAt, vsockOut, history] using facts.session

/-- Events in the pre-session protocol. The heartbeat may produce stream output;
the port and socket ID distinguish it from a framed session send. -/
inductive InitialRecordAction (h : List Edge) (e : Edge) : Prop where
  | idle (call : e.call = none) (empty : e.events.filterMap installed.vsock.output = [])
  | marker {c f} (call : e.call = some c) (parent : c.tid = pid1) (nr : c.nr = 0)
      (fd : e.callFile c = some f) (kind : f.target = .file 6)
      (empty : e.events.filterMap installed.vsock.output = [])
  | openFile {c} (call : e.call = some c) (parent : c.tid = pid1) (nr : c.nr = 2)
      (flags : c.args.arg2 ≠ 0x80201) (empty : e.events.filterMap installed.vsock.output = [])
  | paging {c} (call : e.call = some c) (parent : c.tid = pid1) (nr : c.nr = 9)
      (empty : e.events.filterMap installed.vsock.output = [])
  | socketQuiet {c} (call : e.call = some c) (parent : c.tid = pid1)
      (nr : c.nr = 41 ∨ c.nr = 42 ∨ c.nr = 3) (empty : e.events.filterMap installed.vsock.output = [])
  | heartbeatQuiet {c f id} (call : e.call = some c) (parent : c.tid = pid1)
      (nr : c.nr = 0 ∨ c.nr = 1) (fd : e.callFile c = some f) (kind : f.target = .socket id)
      (peer : installed.vsock.peer e.before f = some (3,9000))
      (empty : e.events.filterMap installed.vsock.output = [])
  | socket {c} (call : e.call = some c) (parent : c.tid = pid1) (actor : e.actor = some pid1)
      (action : SocketAction h e c)

theorem InitialRecordAction.observations {h e} (action : InitialRecordAction h e)
    (channels : ChannelFacts installed h) (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (phase : (monAt installed h).session.phase = .attest) :
    (monAt installed (h ++ [e])).session.phase = .attest ∧ rawAt installed (h ++ [e]) = rawAt installed h := by
  have silent := nsm_silent (e := e) log
  obtain ⟨idle,live⟩ := attest_phase phase
  have same (observed : observe installed (monAt installed h) e = monAt installed h) :
      (monAt installed (h ++ [e])).session.phase = .attest := by
    simpa only [monAt, monitor, history, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      (congrArg (fun a : Monitor => a.session.phase) observed).trans phase
  have raw (empty : e.events.filterMap installed.vsock.output = []) :
      rawAt installed (h ++ [e]) = rawAt installed h := by simp [rawAt,vsockOut,empty]
  cases action with
  | idle call empty =>
    exact ⟨same (by simp [observe,call,empty,silent,Id.run,bind,pure,forIn]),raw empty⟩
  | marker call parent nr fd kind empty =>
    exact ⟨same (marker_monitor _ call parent nr fd kind phase idle empty silent),raw empty⟩
  | openFile call parent nr flags empty =>
    exact ⟨same (open_monitor call parent nr flags phase idle empty silent),raw empty⟩
  | @paging c call parent nr empty =>
    refine ⟨same ?_,raw empty⟩
    cases res : c.result <;> simp [observe,call,parent,nr,phase,idle,empty,silent,res,
      boot_file_step_eq,Id.run,bind,pure,forIn]
  | socketQuiet call parent nr empty =>
    exact ⟨same (socket_control_monitor call parent nr phase idle silent (.inl empty)),raw empty⟩
  | @heartbeatQuiet c file sock call parent nr fd kind peer empty =>
    have id : installed.vsock.socketId file = some sock := by
      change (match file.target with | .socket s => some s | _ => none) = some sock
      rw [kind]
    exact ⟨same (heartbeat_monitor _ call parent nr fd kind peer id phase idle live silent (.inl empty)),raw empty⟩
  | socket call parent actor socket =>
    obtain ⟨_,bytes,_,observed,_⟩ := socket.observe channels call parent actor log phase idle live
    exact ⟨same observed,bytes⟩

/-- Entering readFrame at the initial call consumes only the three boot observations.
The prefix ledger supplies both cursor fields. -/
theorem initial_record_entry {h s w u es} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = 0x400b56) (facts : InitialRecordFacts h s)
    (i : StepInputs) (step : Engine.step P s (.run i) = .next u es) :
    let g := h ++ [Edge.mk s (.run i) u es]
    u.RIP = 0x400b5d ∧ InitialRecordFacts g u ∧
      RecordMemory u (rxAt installed g) (monAt installed g).session.phase w.ready w.next := by
  obtain ⟨v,actual,_,_,_,_⟩ := GateCase.MainRipStore.at400b56.run inv active pc i
  cases Step.Result.next.inj (actual.symm.trans step)
  subst v; subst es
  have cursor := cursor_of_session_empty inv facts.session
  exact ⟨(GateCase.initial_record_tag inv active pc i step).1,
    initial_record_store .at400b56 (by decide) inv active pc facts i step,
    GateCase.initial_record_memory inv active pc i step facts.tag facts.phase cursor.2.1 cursor.2.2⟩

end ProvableZdr.Gate.Proof.Boot

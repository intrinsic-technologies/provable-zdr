import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Contracts.Wire.ScheduleWire

/-!
`WireRefinement` after a quiet scheduling decision.

A schedule of another task leaves PID 1 deselected (`KernelPc.schedule_other_current`), so every
clause of `WireRefinement` about a selected PID 1 is vacuous at the successor. The remaining ones
are the pending read and send of PID 1 and the attested key. PID 1 is not selected, so such a call
can only be resumed, and a schedule keeps a blocked call of PID 1 (`schedule_carried_phase`), the
open files, the sockets and PID 1's bytes (`schedule_memory`): the witnesses of the source carry.

A schedule of the selected PID 1 is the same state (`schedule_current_same`), so its whole effect
is `Boot.schedule_stutter` (`reselect_quiet`). What remains is the schedule that switches PID 1
back in (`SwitchIn`, `wire_schedule`); the empty history is `Boot.initial_quiet`.
-/

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup
open ProvableZdr.Gate.Contracts.Attempt

private theorem callFile_lookup (e : Edge) (c : Call) :
    e.callFile c = (callFileId e c).bind e.before.external.openFiles.openFiles.get? := by
  cases d : e.decision <;>
    simp [Edge.callFile,callFileId,d,descriptorId,descriptorFile?,Option.bind_assoc] <;> rfl

private theorem lastWire_schedule {h pre : List Edge} {call : Edge} {s u : KernelState} {tid es}
    {api live} (old : LastWireCall h pre call api live) :
    LastWireCall (h ++ [⟨s,.schedule tid,u,es⟩]) pre call api live := by
  apply old.snoc
  · rintro _ ⟨_,bad⟩; contradiction
  · intro _ bad; contradiction
  · intro _; rfl

/-- The call a resume of PID 1 completes reads PID 1's blocked entry before the edge. -/
private theorem resume_call {s u v : KernelState} {a es} {ts tu : Task} {entry wait}
    (hs : s.external.task? pid1 = some ts) (hu : u.external.task? pid1 = some tu)
    (ps : ts.phase = .blocked entry wait) (pu : tu.phase = .blocked entry wait) :
    (Edge.mk u (.resume pid1 a) v es).call = (Edge.mk s (.resume pid1 a) v es).call := by
  simp [Edge.call, hs, hu, ps, pu]

/-- The open file a resume of PID 1 uses is the one its wait holds. -/
private theorem resume_fileId {s u v : KernelState} {a es} {c : Call} {ts tu : Task} {entry wait}
    (hs : s.external.task? pid1 = some ts) (hu : u.external.task? pid1 = some tu)
    (ps : ts.phase = .blocked entry wait) (pu : tu.phase = .blocked entry wait) :
    callFileId ⟨u,.resume pid1 a,v,es⟩ c = callFileId ⟨s,.resume pid1 a,v,es⟩ c := by
  simp [callFileId, hs, hu, Task.heldWait, ps, pu]

private theorem peer_of_sockets {s u : KernelState}
    (socks : ∀ t, u.external.socketForTarget? t = s.external.socketForTarget? t) (file : OpenFile) :
    installed.vsock.peer u file = installed.vsock.peer s file := by
  rw [LinuxLemmas.peer_eq, LinuxLemmas.peer_eq]
  change ((do
    let a ← u.external.socketForTarget? file.target
    let .connected remote _ ← a.vsockState? | none
    return (remote.cid.toNat,remote.port.toNat)) : Option (Nat × Nat)) = (do
    let a ← s.external.socketForTarget? file.target
    let .connected remote _ ← a.vsockState? | none
    return (remote.cid.toNat,remote.port.toNat))
  rw [socks]

private theorem call_kept {s u v : KernelState} {a es} {c : Call} {ch : SessionFd}
    (ident : callFileId ⟨u,.resume pid1 a,v,es⟩ c = callFileId ⟨s,.resume pid1 a,v,es⟩ c)
    (opened : u.external.openFiles = s.external.openFiles)
    (peer : ∀ file, installed.vsock.peer u file = installed.vsock.peer s file)
    (old : SessionFd.call ch installed ⟨s,.resume pid1 a,v,es⟩ c) :
    SessionFd.call ch installed ⟨u,.resume pid1 a,v,es⟩ c := by
  obtain ⟨fd, ofd, file, found, sock, near⟩ := old
  refine ⟨fd, ident.trans ofd, file, ?_, sock, (peer file).trans near⟩
  have lu := callFile_lookup ⟨u,.resume pid1 a,v,es⟩ c
  have ls := callFile_lookup ⟨s,.resume pid1 a,v,es⟩ c
  change _ = (callFileId ⟨u,.resume pid1 a,v,es⟩ c).bind u.external.openFiles.openFiles.get? at lu
  change _ = (callFileId ⟨s,.resume pid1 a,v,es⟩ c).bind s.external.openFiles.openFiles.get? at ls
  rw [lu, ident, opened, ← ls]
  exact found

private theorem sendRecord_kept {s u : KernelState}
    (bytes : ∀ addr v, bytesAt u addr v = bytesAt s addr v) {rx f next w}
    (old : SendRecord s rx f next w) : SendRecord u rx f next w := by
  cases next with
  | paused => simp only [SendRecord, bytes] at old ⊢; exact old
  | ready k j =>
    by_cases reply : f.kind = 0x82
    · simp only [SendRecord, ite_eq_left reply, RecordMemory, keysAt, bytes] at old ⊢ <;> exact old
    · simp only [SendRecord, ite_eq_right reply, RecordMemory, keysAt, bytes] at old ⊢ <;> exact old
  | _ => simp only [SendRecord, RecordMemory, keysAt, bytes] at old ⊢ <;> exact old

/-- A blocked call of PID 1 after a scheduling decision was blocked on the same wait before it. -/
theorem schedule_blocked_before {h s w u es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es)
    {tu : Task} {entry wait} (hu : u.external.task? pid1 = some tu)
    (pu : tu.phase = .blocked entry wait) :
    ∃ ts, s.external.task? pid1 = some ts ∧ ts.phase = .blocked entry wait := by
  have frame := Pid1Phase.schedule inv mi step
  obtain ⟨prev, was, keptPhase | ⟨_, parked⟩⟩ := frame.task tu hu
  · rw [pu] at keptPhase
    have carries : Coverage.Carries prev.phase entry := by
      rcases keptPhase with ⟨other, q⟩ | ⟨q, _⟩
      · exact .inr (.inl ⟨other, q⟩)
      · exact .inl q
    have same := schedule_carried_phase mi was carries step hu
    exact ⟨prev, was, same ▸ pu⟩
  · rw [pu] at parked
    cases parked

/-- When PID 1 stays off the CPU, the only live wire observations concern a
blocked call, its saved bytes and channel, and the attested key. -/
theorem wire_off_of_frames {h s w d u es} (inv : Invariant installed h s w) (hist : h ≠ [])
    (quiet : NoEmission h s d u es) (off : u.external.current ≠ some pid1)
    (memoryEq : ∀ a n, memory u pid1 a n = memory s pid1 a n)
    (opened : u.external.openFiles = s.external.openFiles)
    (peer : ∀ file, installed.vsock.peer u file = installed.vsock.peer s file)
    (blocked : ∀ {tu : Task} {entry wait}, u.external.task? pid1 = some tu →
      tu.phase = .blocked entry wait → ∃ ts, s.external.task? pid1 = some ts ∧ ts.phase = .blocked entry wait)
    (extend : ∀ {pre issued mode}, LastWireCall h pre issued installed.vsock mode →
      LastWireCall (h ++ [⟨s,d,u,es⟩]) pre issued installed.vsock mode) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  let e := Edge.mk s d u es
  have old := inv.endpoint.refined.wire hist
  have idle : ¬ gateUser u := fun active => off active.1
  have mon := quiet.2.2.2.2
  have rx := quiet.2.2.1
  have silent : es.filterMap installed.vsock.output = [] := quiet.1
  have obs : (monAt installed (h ++ [e])).session = (monAt installed h).session := by rw [mon]
  have outs : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut, e, silent]
  have frames : framesAt installed (h ++ [e]) = framesAt installed h := by
    simp only [framesAt, sessionFrames, outs]
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := by simp only [rawAt, outs]
  have bytes (addr : Nat) (v : ByteArray) : bytesAt u addr v = bytesAt s addr v := by
    unfold bytesAt
    rw [memoryEq]
  have noSite : enterSite u = none := by
    unfold enterSite
    simp [off]
  have site : siteAt (h ++ [e]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, noSite, e,
      Option.getD_none]
  have cursor {p base copied} (c : ReadCursor installed h s p base copied) :
      ReadCursor installed (h ++ [e]) u p base copied :=
    ⟨by rw [obs]; exact c.pending, c.remaining, (bytes _ _).symm ▸ c.buffer,
      by rw [obs]; exact c.header⟩
  constructor
  · intro header active
    exact (idle active).elim
  · intro d v es' c edge owner call who nr
    rcases call_cases call with ⟨a, _, cur⟩ | ⟨a, dec⟩
    · have cur' : u.external.current = some pid1 := by rw [← who]; exact cur
      exact (off cur').elim
    · have dec' : d = .resume pid1 a := by rw [← who]; exact dec
      subst dec'
      obtain ⟨_, tu, entry, wait, hu, pu, _⟩ :=
        call_resume (e := ⟨u,.resume pid1 a,v,es'⟩) rfl call
      obtain ⟨ts, hs, ps⟩ := blocked hu pu
      have callEq := resume_call (v := v) (a := a) (es := es') hs hu ps pu
      obtain ⟨pre,issued,p,base,copied,chan,origin,pc,cur,fd,baseEq,ptr,len⟩ :=
        old.reading (.resume pid1 a) v es' c (site ▸ owner) (callEq ▸ call) who nr
      exact ⟨pre,issued,p,base,copied,chan,extend origin,pc,cursor cur,
        call_kept (resume_fileId hs hu ps pu) opened peer fd,baseEq,ptr,len⟩
  · intro active
    exact (idle active).elim
  · intro d v es' c edge owner call who nr
    rcases call_cases call with ⟨a, _, cur⟩ | ⟨a, dec⟩
    · have cur' : u.external.current = some pid1 := by rw [← who]; exact cur
      exact (off cur').elim
    · have dec' : d = .resume pid1 a := by rw [← who]; exact dec
      subst dec'
      obtain ⟨_, tu, entry, wait, hu, pu, _⟩ :=
        call_resume (e := ⟨u,.resume pid1 a,v,es'⟩) rfl call
      obtain ⟨ts, hs, ps⟩ := blocked hu pu
      have callEq := resume_call (v := v) (a := a) (es := es') hs hu ps pu
      obtain ⟨pre,issued,oldCursor,chan,f,next,b,j,p⟩ :=
        old.sending (.resume pid1 a) v es' c (site ▸ owner) (callEq ▸ call) who nr
      refine ⟨pre,issued,oldCursor,chan,f,next,b,j,extend p.origin,p.pc,?_,p.prepared,?_,
        p.args,call_kept (resume_fileId hs hu ps pu) opened peer p.fd,?_,?_,
        frames.trans p.completeFrames,p.oldBoundary,?_,?_,?_,?_,?_,?_⟩
      · exact (congrArg Site.output site).trans p.owner
      · rw [mon]; exact p.phase
      · change (channels (vsockOut installed.vsock (history (h ++ [e])))).active.lookup _ = _
        rw [outs]; exact p.channel
      · exact (bytes _ _).symm ▸ p.source
      · rw [raw, mon]; exact p.prefixBytes
      · rw [mon]; exact p.bounds
      · rw [mon]; exact p.cursor
      · rw [mon]; exact p.replyAttempt
      · obtain ⟨task, ent, it, found, ph, file, done, total, bufs⟩ := p.iterator
        obtain rfl := Option.some.inj (hs.symm.trans found)
        rw [mon]
        exact ⟨tu, ent, it, hu, (pu.trans ps.symm).trans ph, file, done, total, bufs⟩
      · rw [rx]
        exact sendRecord_kept bytes p.record
  · intro active
    exact (idle active).elim
  · intro active
    exact (idle active).elim
  · intro active
    exact (idle active).elim
  · intro active
    exact (idle active).elim
  · intro active
    exact (idle active).elim
  · intro key owner phase
    rw [mon] at phase
    have keyAt := old.attested key (site ▸ owner) phase
    obtain ⟨pre,z,post,doc,parsed,split,seen,found,secret⟩ := keyAt.atResponse
    refine ⟨⟨pre,z,post ++ [e],doc,parsed,by simp [split, e],seen,found,secret⟩,?_,keyAt.scalarSize,
      (bytes _ _).symm ▸ keyAt.scalar⟩
    rw [rx]
    exact keyAt.derived

/-- `WireRefinement` after a quiet schedule of another task: PID 1 is not selected, and its
pending read or send and its attested key carry from the source. -/
theorem wire_schedule_other {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (hist : h ≠ []) (other : tid ≠ pid1)
    (step : Engine.step P s (.schedule tid) = .next u es)
    (quiet : NoEmission h s (.schedule tid) u es) :
    WireRefinement installed (h ++ [⟨s,.schedule tid,u,es⟩]) u w := by
  have sched := KernelFrame.schedule mi step
  apply wire_off_of_frames inv hist quiet (KernelPc.schedule_other_current mi other step)
    (schedule_memory mi step).memory sched.rows.opened _ (schedule_blocked_before inv mi step)
    (fun origin => lastWire_schedule origin)
  apply peer_of_sockets
  intro t
  have stored := congrArg (fun k : KernelData => k.socketForTarget? t) sched.stored.fields
  exact stored

/-- `WireRefinement` after a quiet scheduling decision on a history with an edge, except when the
decision switches PID 1 back in. -/
theorem wire_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (hist : h ≠ []) (step : Engine.step P s (.schedule tid) = .next u es)
    (quiet : NoEmission h s (.schedule tid) u es)
    (rest : SwitchIn s (.schedule tid) →
      WireRefinement installed (h ++ [⟨s,.schedule tid,u,es⟩]) u w) :
    WireRefinement installed (h ++ [⟨s,.schedule tid,u,es⟩]) u w := by
  by_cases toPid1 : tid = pid1
  · subst toPid1
    by_cases cur : s.external.current = some pid1
    · obtain ⟨rfl, rfl⟩ := schedule_current_same mi cur step
      exact GateCase.wire_schedule (inv.endpoint.refined.wire hist)
    · exact rest ⟨rfl, cur⟩
  · exact wire_schedule_other inv mi hist toPid1 step quiet

/-- A schedule of the selected PID 1 after a history with an edge is the same state, so the
whole effect of the edge is `Boot.schedule_stutter`. -/
theorem reselect_quiet {h s w u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (hist : h ≠ []) (cur : s.external.current = some pid1)
    (step : Engine.step P s (.schedule pid1) = .next u es) :
    GateCase.Quiet h s w (.schedule pid1) := by
  obtain ⟨rfl, rfl⟩ := schedule_current_same mi cur step
  have shape : ModelFileShape u.external.fileSystem := by
    cases inv.reached with
    | boot => contradiction
    | @snoc pre source d _ es _ _ => exact shape_after (inv.edges ⟨source,d,u,es⟩ (by simp)).files
  exact Boot.schedule_stutter inv (inv.endpoint.refined.wire hist) shape step

end ProvableZdr.Gate.Proof.QuietRest

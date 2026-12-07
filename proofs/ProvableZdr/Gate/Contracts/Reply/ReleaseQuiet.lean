import ProvableZdr.Gate.Contracts.Reply.QuietDecisions
import ProvableZdr.Gate.Contracts.Reply.QuietKernel
import ProvableZdr.Gate.Contracts.Wire.PacketAttempts
import ProvableZdr.Gate.Contracts.Wire.ReadyMachine
import ProvableZdr.Gate.Contracts.Wire.AttestParkedWire
import ProvableZdr.Gate.Contracts.Wire.PacketSources
import ProvableZdr.Gate.Proof.Files.Caller

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude LinuxUserProofs Wire

set_option maxRecDepth 2048

/-- The wake at the release deadline retains the pending byte buffer while
handing precisely the waiting frame to the sender. -/
private theorem wake_pending {s : Session} {k n due f} (waiting : s.phase = .waitingToReply k n due f) :
    (step s (.wake due)).pending = s.pending := by
  obtain ⟨life,ph,bytes,actions⟩ := s
  cases waiting
  simp! only [step, Nat.lt_irrefl, ↓reduceIte]
  rfl

/-- The parked return at the measured sleep wrapper preserves the machine and
the child lifetime, even when a different process owns the CPU. -/
theorem release_wake_control {h s w d u es answers task entry timer} (inv : Invariant installed h s w)
    (decision : d = .resume pid1 answers) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep timer)) (off : s.external.current ≠ some pid1)
    (ret : entry.returnPoint.rip = 0x40034b) (nr : (Engine.syscallNumber entry.context).toNat = 230)
    (ran : Engine.step P s d = .next u es) :
    PacketKernelFacts s u ∧ ReturningCut u 0x40034b 0 ∧ Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u ∧
      KillCut installed (h ++ [⟨s,d,u,es⟩]) u ∧ ChildLifetime (h ++ [⟨s,d,u,es⟩]) u := by
  subst d
  let e := Edge.mk s (.resume pid1 answers) u es
  obtain ⟨time,update,empty⟩ := release_sleep_kernel inv rfl found blocked off ran
  obtain ⟨_,_,_,_,_,_,_,_,call,_⟩ := release_sleep_packet inv rfl found blocked off nr ran
  let ctx := entry.complete 0
  let parent := {task with phase := .parked ctx}
  have live : u.external.task? pid1 = some parent := by rw [update,task?_setTask]; rfl
  have away : u.external.current ≠ some pid1 := by rw [update]; exact off
  have saved : ctx.RIP = 0x40034b := ret
  have frame := clock_kernel_facts (current := s.external.current) (sockets := s.external.sockets)
    (time := time) (phase := .parked ctx) inv.endpoint found rfl update
  have captured : Control.scrubContext u = some ctx := by simp [Control.scrubContext,live,parent]
  have pc (other) (hpc : Control.scrubContext u = some other) : other.RIP = 0x40034b :=
    (Option.some.inj (hpc.symm.trans captured)) ▸ saved
  refine ⟨frame,.parked away live rfl saved (by simp [ctx,SyscallEntry.complete,Machine.ThreadContext.get,Machine.ThreadContext.set]),?_,?_,?_⟩
  · apply away_wrapper_machine (e := e) (old := task) (ph := .parked ctx) inv found live
      (by change u.external.spaces = _; rw [update]; rfl)
      (by change u.external.backing = _; rw [update]; rfl)
      (by change u.external.fileSystem = _; rw [update]; rfl) away (.inr rfl) pc
    rintro (⟨other,hpc,isPause | loop⟩ | ⟨t,ent,ht,pend,_⟩)
    · rw [pc other hpc] at isPause; contradiction
    · exact (by decide : (0x40034b : BitVec 64).toNat ∉ ReleasePC.pauseLoop) (pc other hpc ▸ loop)
    · cases Option.some.inj (ht.symm.trans live)
      rcases pend with bad | bad <;> cases bad
  · refine ⟨fun sel => (away sel.1).elim,fun sel => (away sel.1).elim,?_⟩
    intro t ent ht pend
    cases Option.some.inj (ht.symm.trans live)
    rcases pend with bad | ⟨_,bad⟩ <;> cases bad
  · apply inv.endpoint.refined.lifetime.advance (e := e) _ frame.taskKeys frame.groupKeys
    · exact fun _ _ cur => (away cur).elim
    · simp [childAfter,show e.call = _ from call]

/-- The accepted release sleep of the waiting reply satisfies all five quiet
edge obligations, with the same cursor and the measured parked return PC. -/
theorem release_sleep_quiet {h s w d u es answers task entry timer idx q t killAt due k n f}
    (inv : Invariant installed h s w)
    (decision : d = .resume pid1 answers) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep timer)) (off : s.external.current ≠ some pid1)
    (ret : entry.returnPoint.rip = 0x40034b)
    (number : (Engine.syscallNumber entry.context).toNat = 230)
    (clock : (Engine.syscallArguments entry.context).arg1 = 1)
    (absolute : (Engine.syscallArguments entry.context).arg2 = 1)
    (active : (monAt installed h).active = some idx) (atIdx : (monAt installed h).attempts[idx]? = some q)
    (start : q.t = some t) (deadlines : requestDeadlines t (monAt installed h).session.lifetimeMs = some (killAt,due))
    (requested : timespec s (Engine.syscallArguments entry.context).arg3 = some due)
    (waiting : (monAt installed h).session.phase = .waitingToReply k n due f)
    (site : siteAt h s = .reply)
    (ran : Engine.step P s d = .next u es) :
    let e := Edge.mk s d u es
    Engine.step P s d = .next u es ∧ es.filterMap installed.vsock.output = [] ∧ Effect installed h w e w ∧
      planned installed (h ++ [e]) w = planned installed h w ∧ (installed.nsm.observe e).1 = [] := by
  subst d
  obtain ⟨_,_,_,_,_,_,_,rfl,call,log,raw,plan⟩ := release_sleep_packet inv rfl found blocked off number ran
  let e := Edge.mk s (.resume pid1 answers) u []
  let a := monAt installed h
  obtain ⟨frame,cut,machine,kill,life⟩ := release_wake_control inv rfl found blocked off ret number ran
  have observed := observed_release_state a found blocked call clock absolute log active atIdx start deadlines requested waiting
  have mon : monAt installed (h ++ [e]) =
      {a with
        pos := a.pos + 1
        session := step a.session (.wake due)
        attempts := a.attempts.modify idx (fun x => {x with releaseSleep := true})} := by
    simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change {observe installed a e with pos := a.pos + 1} = _
    rw [observed]
  have silent := nsm_silent (e := e) log
  have actor : e.actor = some pid1 := rfl
  have empty : e.events = [] := rfl
  have input : rxAt installed (h ++ [e]) = rxAt installed h := by
    simp [rxAt,received,List.filterMap_append,show e.call = _ from call,silent,actor,empty,bind,Option.bind,guard,failure,Alternative.failure]
  have bound : SendPendingCut installed (h ++ [e]) := by
    intro _
    change (monAt installed (h ++ [e])).session.pending.size < 8
    rw [mon]
    change (step a.session (.wake due)).pending.size < 8
    rw [wake_pending waiting]
    exact inv.endpoint.memory.sendPending (by rw [waiting]; intro reading; cases reading)
  have cuts := returning_machine_cuts (w := w) cut (by decide +kernel) bound
    (fun addr lo hi => (frame.gateByte addr).trans (inv.endpoint.memory.lowPagesClear addr lo hi))
  obtain ⟨time,update,_⟩ := release_sleep_kernel inv rfl found blocked off ran
  have away : u.external.current ≠ some pid1 := by rw [update]; exact off
  have after : u.external.task? pid1 = some {task with phase := .parked (entry.complete 0)} := by
    rw [update,task?_setTask]; rfl
  have wire : WireRefinement installed (h ++ [e]) u w := by
    apply wire_at_parked_return away after rfl
    intro key owner _
    have same : siteAt (h ++ [e]) u = siteAt h s := by simp [siteAt,List.foldl_append,enterSite,away,e]
    simp [same,site] at owner
  have attempts := release_sleep_attempts (idx := idx) inv.endpoint.refined.attempts frame call rfl
    (show (monAt installed (h ++ [e])).attempts = _ by rw [mon])
  have noOverflow : ¬OverflowSeen h := by
    intro late
    have invalid := (inv.endpoint.overflow late).1
    rw [waiting] at invalid
    exact invalid
  have shape := Files.shape_before_pid1_call inv call rfl
  have edge : EdgeFacts installed e := by
    refine ⟨onlyModelFile_of_frame shape ?_,inv.endpoint.sockets,frame.sockets,?_,?_,?_⟩
    · exact ⟨by change u.external.fileSystem = _; rw [update]; rfl,fun _ _ _ _ => by dsimp [e]; rw [update]; rfl⟩
    · intro tty
      have unchanged : u.external.tty? tty = s.external.tty? tty := by rw [update]; rfl
      change ttyWritten s u tty = []
      unfold ttyWritten
      rw [unchanged]
      cases s.external.tty? tty <;> simp
    · intro c seen
      cases Option.some.inj (seen.symm.trans call)
      simp [permittedCall]
    · intro tid ex
      change false = true at ex
      cases ex
  have historyEq : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    unfold socketHistory
    rw [List.foldl_append]
    generalize List.foldl _ _ h = past
    simp only [List.foldl_cons,List.foldl_nil,show e.call = _ from call]
    rfl
  have obs : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by simp [e,vsockOut]
  obtain ⟨count,sockets,valid,connects,heartbeat,echo⟩ := inv.endpoint.channels
  have channel : ChannelFacts installed (h ++ [e]) := ⟨by simpa [List.filter_append,show e.call = _ from call] using count,
    historyEq ▸ sockets,obs ▸ valid,obs ▸ connects,obs ▸ heartbeat,obs ▸ echo⟩
  refine ⟨ran,rfl,⟨edge,⟨cuts,tailSource_quiet inv.endpoint.tail (congrArg records raw) raw,channel,?_,?_,?_,
      frame.sockets,?_,⟨fun _ => wire,attempts,machine,kill,life⟩,frame.quiet,frame.process,frame.kvm⟩,
    packet_sources_extend ..,fun late => (noOverflow late).elim,plan ▸ .keep rfl rfl,
    inv.index_of_keep plan (.noSent plan (.of_nonwrite call (by decide : (230 : Nat) ≠ 1)))⟩,plan,congrArg Prod.fst silent⟩
  · rw [mon]; exact inv.endpoint.monitor
  · rw [raw,plan]; exact inv.endpoint.bytes
  · apply same_nsm (e := e) _ (congrArg Prod.fst silent) inv.endpoint.nsm
    rw [input]
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨prior,mem,overflow⟩
    rcases List.mem_append.mp mem with earlier | last
    · exact (noOverflow ⟨prior,earlier,overflow⟩).elim
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨other,_,lookup,_,nr,_⟩ := overflow
      have equal := congrArg Call.nr (Option.some.inj (lookup.symm.trans call))
      exact ((by decide : (230 : Nat) ≠ 228) (equal.symm.trans nr)).elim

end ProvableZdr.Gate.Contracts.Reply

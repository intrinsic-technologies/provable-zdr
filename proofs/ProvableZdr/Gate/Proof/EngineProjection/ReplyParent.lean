import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Observer
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.KernelEffects
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildArrival
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationAt
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsPhaseFinal
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.SetupSiteWindow
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra.EngineReplay

/-- A syscall or exit completion by the selected engine cannot select PID 1. -/
theorem replyParentOff {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es) :
    u.external.current ≠ some pid1 := by
  obtain ⟨tid,_,_,current,other,_⟩ := activeOfTurn inv turn
  change s.external.current = some tid at current
  intro on
  have impossible (kept : Coverage.Kept s.external u.external) :=
    other (Option.some.inj (current.symm.trans (kept.selected on)))
  cases KernelFrame.reply src.machine step with
  | syscall call r pending ran done_ _ kept ready noRestore =>
    exact impossible (kept.trans (Coverage.Kept.complete ready noRestore done_))
  | exit r selected found phase ran done_ =>
    obtain ⟨⟨kept,ready,noRestore⟩,_⟩ := Pid1Phase.exit_kept inv src.machine selected found phase ran
    exact impossible (kept.trans (Coverage.Kept.complete ready noRestore done_))
  | start selected found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

/-- The engine has no fork row and its replies keep the outstanding child index. -/
theorem replyLifetime {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es) :
    ChildLifetime (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨tid,_,_,current,other,_⟩ := activeOfTurn inv turn
  change s.external.current = some tid at current
  have off := replyParentOff inv src turn step
  obtain ⟨_, facts⟩ := src.machine.procs
  let old : Procs.Facts s.external (outstandingChild h) :=
    {facts with domain := inv.endpoint.refined.lifetime.domain}
  have plain : ¬ ∃ call : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some call ∧ Engine.syscallNumber call.entry.context = 57 :=
    fun ⟨call,_,_⟩ => other (Option.some.inj (current.symm.trans call.selected))
  have domain : ProcessDomain u.external (outstandingChild h) := by
    apply Fields.Procs.reply_facts_with_fork inv src.machine old (current ▸ Option.some_ne_none tid) step
    · exact fun kept => kept.domain
    · intro id r call pending nr _ _
      by_cases who : id = pid1
      · subst id
        exact (plain ⟨call,pending,nr⟩).elim
      · have listed := src.machine.childCalls.pending_number who call
        rw [nr] at listed
        exact absurd listed (by decide)
  apply QuietRest.lifetime_of_frames (e := ⟨s,.reply answers,u,es⟩) inv.endpoint.refined.lifetime _ domain
    (QuietRest.reply_back src.machine step old.domain domain plain) (fun _ _ cur _ => (off cur).elim)
  cases seen : (Edge.mk s (.reply answers) u es).call with
  | none => simp [childAfter,seen]
  | some c => simp [childAfter,seen,childCaller turn seen]

/-- All task phases of the dormant parent read its saved registers in the same way. -/
private theorem scrubOff {s : KernelState} (off : s.external.current ≠ some pid1) :
    Control.scrubContext s = ((s.external.task? pid1).map Task.phase).bind
      (fun phase => match phase with | .parked ctx => some ctx | _ => none) := by
  cases found : s.external.task? pid1 with
  | none => simp [Control.scrubContext,found,bind,Option.bind]
  | some t =>
    cases phase : t.phase <;> simp [Control.scrubContext,found,phase,off,bind,Option.bind,guard,pure,failure,Alternative.failure]

theorem replyParentContext {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es) :
    Control.scrubContext u = Control.scrubContext s := by
  obtain ⟨tid,_,_,current,other,_⟩ := activeOfTurn inv turn
  have off : s.external.current ≠ some pid1 := fun on => other (Option.some.inj (current.symm.trans on))
  have phase := Sub.PhaseWindows.reply_phase Sub.PhaseWindows.childRowsPhase inv src.machine step off
  rw [scrubOff (replyParentOff inv src turn step),scrubOff off,phase]

/-- A child reply cannot be the model writer observed by the file invariant. -/
theorem replyModelInode {s answers u es} (turn : engineTurn s (.reply answers) = true)
    (edge : EdgeFacts installed ⟨s,.reply answers,u,es⟩) :
    u.external.fileSystem.contents.get? 7 = s.external.fileSystem.contents.get? 7 := by
  rcases edge.files.1 with unchanged | ⟨c,seen,who,_⟩
  · exact unchanged.1.symm
  · exact (childCaller turn seen who).elim

/-- The terminal-pause cut depends on PID 1's saved phase, the model inode, and the monitor. -/
theorem replyTerminalPause {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es)
    (edge : EdgeFacts installed ⟨s,.reply answers,u,es⟩)
    (mon : monAt installed (h ++ [⟨s,.reply answers,u,es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos + 1}) :
    TerminalPauseContext u → TerminalPauseGuard installed (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨tid,_,_,current,other,_⟩ := activeOfTurn inv turn
  have off : s.external.current ≠ some pid1 := fun on => other (Option.some.inj (current.symm.trans on))
  have phases := Sub.PhaseWindows.reply_phase Sub.PhaseWindows.childRowsPhase inv src.machine step off
  intro pause
  apply TerminalPauseGuard.frame (h := h) _ (replyModelInode turn edge) (by rw [mon]) (by rw [mon])
  apply inv.endpoint.memory.terminalPause
  rcases pause with ⟨ctx,shown,pc⟩ | ⟨t,entry,found,pending,nr⟩
  · exact .inl ⟨ctx,(replyParentContext inv src turn step).symm.trans shown,pc⟩
  · change (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase at phases
    rw [found,Option.map_some] at phases
    obtain ⟨old,lookup,eq⟩ := Option.map_eq_some_iff.mp phases.symm
    exact .inr ⟨old,entry,lookup,eq ▸ pending,nr⟩

/-- A live or exiting engine still belongs to the launch site. This edge cannot
enter a new parent site, even when exit notification removes the child task. -/
theorem replyWire {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es) :
    WireRefinement installed (h ++ [⟨s,.reply answers,u,es⟩]) u w := by
  obtain ⟨tid,_,_,current,other,_⟩ := activeOfTurn inv turn
  obtain ⟨t,found⟩ := Sub.ExecIsolation.actor_task src.machine current step
  have tracked : outstandingChild h = some tid :=
    ((inv.endpoint.refined.lifetime.domain.task tid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other).symm
  have site := (Sub.ChildReadEnds.liveChild_header Sub.ChildReadEnds.ForkSlot.cleanupNonzeroBranch inv src tracked found).1
  have off := replyParentOff inv src turn step
  have noSite : enterSite u = none := by simp [enterSite,off]
  have next : siteAt (h ++ [⟨s,.reply answers,u,es⟩]) u = .launch := by
    simpa [siteAt,noSite,List.foldl_append] using site
  have noUser : ¬ gateUser u := fun active => off active.1
  refine ⟨fun _ active => (noUser active).elim, ?_, fun active => (noUser active).elim, ?_,
    fun active => (noUser active).elim, fun active => (noUser active).elim,
    fun active => (noUser active).elim, fun active => (noUser active).elim,
    fun active => (noUser active).elim, ?_⟩
  · intro _ _ _ _ _ owner
    simp [next] at owner
  · intro _ _ _ _ _ owner
    simp [next,Site.writes] at owner
  · intro _ owner
    simp [next] at owner

/-- The source's only non-init process survives a peer reply. The one exception
in process survival requires a wait4 call from PID 1. -/
theorem replyKill {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es)
    (target : MachineInv u)
    (same : QuietRest.SameAttempts (monAt installed h) (monAt installed (h ++ [⟨s,.reply answers,u,es⟩]))) :
    KillCut installed (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨tid,i,q,current,other,active,row,child⟩ := activeOfTurn inv turn
  have off := replyParentOff inv src turn step
  refine ⟨fun user => (off user.1).elim, fun user => (off user.1).elim, ?_⟩
  intro t entry found phase nr
  have beforeOff : s.external.current ≠ some pid1 := fun on => other (Option.some.inj (current.symm.trans on))
  have phases := Sub.PhaseWindows.reply_phase Sub.PhaseWindows.childRowsPhase inv src.machine step beforeOff
  change (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase at phases
  rw [found,Option.map_some] at phases
  obtain ⟨old,was,eq⟩ := Option.map_eq_some_iff.mp phases.symm
  obtain ⟨aimed,signal⟩ := inv.endpoint.refined.kill.pending old entry was (eq ▸ phase) nr
  refine ⟨QuietRest.target_kept same target ?_ aimed,signal⟩
  intro kid different present
  obtain ⟨actorTask,actorFound⟩ := Sub.ExecIsolation.actor_task src.machine current step
  have tracked := (inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some actorFound))).resolve_left other
  have group := inv.endpoint.refined.lifetime.domain.group kid.toProcessId (Std.TreeMap.mem_iff_isSome_getElem?.mpr present)
  rw [← tracked] at group
  have id : kid = tid := by
    rcases group with init | peer
    · exact (different (by cases kid; exact congrArg (fun p : ProcessId => Tid.mk p.val) init)).elim
    · exact congrArg (fun p : ProcessId => Tid.mk p.val) (Option.some.inj peer)
  subst kid
  obtain ⟨_,small,_⟩ := (inv.endpoint.refined.attempts.processes i q row).child tid child
  rcases Sub.MTruncate.Survive.replyEdge inv src.machine (Sub.MTruncate.InitSig.initActionsEmpty inv)
      (kid := tid) (Std.TreeMap.mem_iff_isSome_getElem?.mpr present) small step with kept | ⟨c,_,seen,who,_⟩
  · exact Std.TreeMap.mem_iff_isSome_getElem?.mp kept
  · exact (childCaller turn seen who).elim

theorem parentBssReply {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es) :
    BssFrame s.external u.external := by
  obtain ⟨tid,_,_,cur,other,_⟩ := activeOfTurn inv turn
  have off : s.external.current ≠ some pid1 := fun on => other (Option.some.inj (cur.symm.trans on))
  let mi := src.machine
  exact BssStep.reply_peer (src.extra.prefixData mi) (ready_of_mi mi) src.extra.noKvmDevice
    (callerTargets_of_mi mi) off (fun _ call _ _ => nrIn_of_mi mi call)
    (fun _ call _ _ hn => vsock_of_mi mi call hn) (fun _ call _ _ hn => ioctlSite_of_mi mi call hn)
    (peerGroup_of_mi mi) (execveShape_of_mi mi) step mi.peerPages.2

/-- Every byte readable by PID 1 before an engine reply retains its value. -/
theorem replyReadable {h s w answers u es a b} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es)
    (read : Control.gateByte s a = some b) : Control.gateByte u a = some b := by
  obtain ⟨tid,_,_,cur,other,_⟩ := activeOfTurn inv turn
  have off : s.external.current ≠ some pid1 := fun on => other (Option.some.inj (cur.symm.trans on))
  let mi := src.machine
  by_cases inside : Pid1BssAddress a
  · exact (BssStep.gateByte inv mi.peerPages (.of_frame (parentBssReply inv src turn step)) inside).trans read
  · have pk := src.extra.prefixData mi
    have iso := src.extra.parentIsolation
    have prefixAt : Sub.PhaseWindows.PrefixAt := fun old m => ⟨old.sourceFacts.extra.prefixData m,old.sourceFacts.extra.noKvmDevice⟩
    exact Sub.PhaseWindows.hidden_reply_readable inv mi pk step off read (fun _ => iso.readonly a)
      (KernelFrame.HandlerRead.of_remaining inv mi read
        (Sub.PhaseWindows.childHandlersReadAt_of_prefix prefixAt inv mi iso answers a b inside read))

theorem replyDispatcher {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es) :
    Control.DispatcherFrame u := by
  obtain ⟨tid,_,_,current,other,_⟩ := activeOfTurn inv turn
  obtain ⟨t,found⟩ := Sub.ExecIsolation.actor_task src.machine current step
  have tracked := ((inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other).symm
  have position := Sub.ChildReadEnds.forkWaitState_of_boundaries Sub.ChildReadEnds.ForkSlot.cleanupNonzeroBranch
    Sub.ChildReadEnds.waitReapBoundary inv src tracked found
  have ctxEq := replyParentContext inv src turn step
  have old := inv.endpoint.refined.machine.dispatcher
  have outside (ctx) (shown : Control.scrubContext u = some ctx) (pc : Nat)
      (mem : pc ∈ [0x401547,0x401319,0x403af3,0x40659f]) (value : ctx.RIP.toNat = pc) : False := by
    obtain ⟨p,live,lo,hi,_⟩ := position ctx (.inl (ctxEq.symm.trans shown))
    have apart : ∀ p ∈ Sub.ChildReadEnds.forkWaitSpans, ∀ n ∈ [0x401547,0x401319,0x403af3,0x40659f],
        n < p.lo ∨ p.hi < n := by decide
    have bounds := apart p live pc mem
    omega
  refine ⟨fun ctx shown => old.stack ctx (ctxEq.symm.trans shown),
    fun ctx shown => old.clockSession ctx (ctxEq.symm.trans shown), ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ a lo hi
    exact Cut.lowPagesClear_arrival inv src.machine step a lo hi
  all_goals intro ctx shown pc
  all_goals exact False.elim (outside ctx shown _ (by decide) (congrArg BitVec.toNat pc))

theorem replyScrub {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es)
    (edge : EdgeFacts installed ⟨s,.reply answers,u,es⟩)
    (mon : monAt installed (h ++ [⟨s,.reply answers,u,es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos + 1}) :
    Control.ScrubProgress (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have old := inv.endpoint.refined.machine.scrub
  have context := replyParentContext inv src turn step
  have keep (start stop byte) (filled : Control.filled s start stop byte) : Control.filled u start stop byte :=
    fun addr lo hi => replyReadable inv src turn step (filled addr lo hi)
  have readable (addr) (hit : (Control.gateByte s addr).isSome = true) : (Control.gateByte u addr).isSome = true := by
    obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp hit
    exact Option.isSome_of_eq_some (replyReadable inv src turn step read)
  refine ⟨?_,?_,?_,?_⟩
  · intro ctx shown pc
    obtain ⟨start,count,byte,p⟩ := old.stos ctx (context.symm.trans shown) pc
    refine ⟨start,count,byte,Sub.PhaseWindows.region_other p.region ⟨s,.reply answers,u,es⟩
      (fun _ h => nomatch h),p.fixedPositive,p.forward,p.fillByte,p.lower,p.remaining,p.noWrap,
      keep _ _ _ p.observed,fun more i hi => readable _ (p.nextReadable more i hi),
      fun addr lo hi => readable _ (p.readableRest addr lo hi)⟩
  · intro pre x tail split other ctx found pc start count byte p
    rcases Sub.PhaseWindows.snoc_split split with ⟨rfl,rfl,rfl⟩ | ⟨rest,_,strict⟩
    · exact keep _ _ _ p.observed
    · exact old.peer pre x rest strict other ctx found pc start count byte p
  · intro pause
    apply keep _ _ _ (old.terminal ?_)
    rcases pause with atU | ⟨x,member,paused⟩
    · exact .inl (by simpa [Control.AtPause,context] using atU)
    · rcases List.mem_append.mp member with prior | last
      · exact .inr ⟨x,prior,paused⟩
      · obtain rfl := List.mem_singleton.mp last
        exact .inl paused
  · apply pauseGuard_of_terminalPause (replyTerminalPause inv src turn step edge mon)
    intro task entry found blocked nr
    obtain ⟨tid,_,_,current,other,_⟩ := activeOfTurn inv turn
    have off : s.external.current ≠ some pid1 := fun on => other (Option.some.inj (current.symm.trans on))
    have phases := Sub.PhaseWindows.reply_phase Sub.PhaseWindows.childRowsPhase inv src.machine step off
    change (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase at phases
    rw [found,Option.map_some] at phases
    obtain ⟨t,was,eq⟩ := Option.map_eq_some_iff.mp phases.symm
    apply (old.pauseGuard (.inr ⟨t,entry,was,.inr (eq.trans blocked),nr⟩)).of_frame (replyModelInode turn edge)
    · change (monAt installed (h ++ [⟨s,.reply answers,u,es⟩])).truncateAttempted = _
      rw [mon]
    · change (monAt installed (h ++ [⟨s,.reply answers,u,es⟩])).session.phase = _
      rw [mon]

end ProvableZdr.Gate.Proof.EngineProjectionCases

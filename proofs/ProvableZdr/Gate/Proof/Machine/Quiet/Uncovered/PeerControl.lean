import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.PeerContext
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem peer_reply_child {h s u es answers} (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ tid t, s.external.current = some tid ∧ tid ≠ pid1 ∧ s.external.task? tid = some t := by
  cases cur : s.external.current with
  | none => exact (reply_without_current cur src.machine.procs.choose_spec.noNotification step).elim
  | some tid =>
    obtain ⟨t, found⟩ := current_task src.machine cur
    exact ⟨tid, t, rfl, fun same => off (same ▸ cur), found⟩

/-- Every byte that PID 1 could read before the peer reply retains its value. -/
theorem peer_reply_readable {h s w u es answers a b} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (off : s.external.current ≠ some pid1)
    (step : Engine.step P s (.reply answers) = .next u es) (read : Control.gateByte s a = some b) :
    Control.gateByte u a = some b := by
  obtain ⟨tid, _, cur, other, _⟩ := peer_reply_child src off step
  let e := Edge.mk s (.reply answers) u es
  let mi := src.machine
  let pk := src.extra.prefixData mi
  by_cases inside : Pid1BssAddress a
  · have child : ChildDecision e := ⟨tid, cur, other⟩
    cases shown : Control.scrubContext s with
    | none =>
      exact (Sub.PhaseWindows.hidden_bss_byte (e := e) inv mi pk src.extra.noKvmDevice step shown child inside).trans read
    | some ctx =>
      exact (KernelFrame.peer_bss_byte (e := e) inv mi pk src.extra.noKvmDevice step shown rfl inside).trans read
  · have iso := src.extra.parentIsolation.readonly a
    exact Sub.PhaseWindows.hidden_reply_readable inv mi pk step off read (fun _ => iso)
      (KernelFrame.HandlerRead.of_remaining inv mi read
        (KernelFrame.HandlerReadOn.of_io_mmap_exec_exit inv mi pk read iso
          (Sub.ParkedPid1.switchIn_childReads inv src read)))

/-- While a peer exists, saved PID-1 registers lie on the measured fork-to-wait path. -/
theorem peer_reply_dispatcher {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.reply answers) = .next u es)
    (cut : CutArrival h s (.reply answers) u es w) : Control.DispatcherFrame u := by
  obtain ⟨tid,t,_,other,found⟩ := peer_reply_child src off step
  have tracked := ((inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other).symm
  have position := Sub.ChildReadEnds.forkWaitState_of_boundaries Sub.ChildReadEnds.ForkSlot.cleanupNonzeroBranch
    Sub.ChildReadEnds.waitReapBoundary inv src tracked found
  have context := peer_reply_context inv src off step
  have old := inv.endpoint.refined.machine.dispatcher
  have outside (ctx) (shown : Control.scrubContext u = some ctx) (pc : Nat)
      (mem : pc ∈ [0x401547,0x401319,0x403af3,0x40659f]) (value : ctx.RIP.toNat = pc) : False := by
    obtain ⟨p,live,lo,hi,_⟩ := position ctx (.inl (context.symm.trans shown))
    have apart : ∀ p ∈ Sub.ChildReadEnds.forkWaitSpans, ∀ n ∈ [0x401547,0x401319,0x403af3,0x40659f],
        n < p.lo ∨ p.hi < n := by decide
    have bounds := apart p live pc mem
    omega
  refine ⟨fun ctx shown => old.stack ctx (context.symm.trans shown),
    fun ctx shown => old.clockSession ctx (context.symm.trans shown), ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ a lo hi
    exact (cut inv.endpoint.memory).lowPagesClear a lo hi
  all_goals intro ctx shown pc
  all_goals exact (outside ctx shown _ (by decide) (congrArg BitVec.toNat pc)).elim

/-- The endpoint cuts cover terminal pause. The exact saved phase and the live-child
wait classification exclude a blocked pause at this reply. -/
theorem peer_reply_scrub {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.reply answers) = .next u es)
    (cut : CutArrival h s (.reply answers) u es w) :
    Control.ScrubProgress (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let e := Edge.mk s (.reply answers) u es
  have old := inv.endpoint.refined.machine.scrub
  have ctx := peer_reply_context inv src off step
  have keep {start stop byte} (filled : Control.filled s start stop byte) : Control.filled u start stop byte :=
    fun a lo hi => peer_reply_readable inv src off step (filled a lo hi)
  have readable {a : Nat} (was : (Control.gateByte s a).isSome = true) : (Control.gateByte u a).isSome = true := by
    obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp was
    exact Option.isSome_of_eq_some (peer_reply_readable inv src off step read)
  constructor
  · intro c shown pc
    obtain ⟨start,count,byte,p⟩ := old.stos c (ctx.symm.trans shown) pc
    exact ⟨start,count,byte,(privconst% ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
      ProvableZdr.Gate.Proof.QuietRest.region_kept) (e := e) (fun _ eq => nomatch eq) p.region,
      p.fixedPositive,p.forward,p.fillByte,p.lower,p.remaining,p.noWrap,keep p.observed,
      fun more i hi => readable (p.nextReadable more i hi),fun a lo hi => readable (p.readableRest a lo hi)⟩
  · intro pre z tail split other c shown pc start count byte p
    rcases List.eq_nil_or_concat tail with rfl | ⟨prior,last,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
      exact keep p.observed
    · have eq : h ++ [e] = (pre ++ z :: prior) ++ [last] := by
        simpa only [List.concat_eq_append,List.append_assoc,List.cons_append] using split
      exact old.peer pre z prior (List.append_singleton_inj.mp eq).1 other c shown pc start count byte p
  · rintro (⟨c,shown,pc⟩ | ⟨z,member,paused⟩)
    · exact keep (old.terminal (.inl ⟨c,ctx.symm.trans shown,pc⟩))
    · rcases List.mem_append.mp member with earlier | last
      · exact keep (old.terminal (.inr ⟨z,earlier,paused⟩))
      · obtain rfl := List.mem_singleton.mp last
        exact keep (old.terminal (.inl paused))
  · apply pauseGuard_of_terminalPause (cut inv.endpoint.memory).terminalPause
    intro t entry found blocked _
    obtain ⟨tid,child,_,other,live⟩ := peer_reply_child src off step
    have phase := (peer_reply_parent inv src off step).2
    rw [found, Option.map_some] at phase
    obtain ⟨parent,was,eq⟩ := Option.map_eq_some_iff.mp phase.symm
    rcases Sub.ChildReadEnds.ForkSlot.pid1ChildWaits inv src other live was (eq.trans blocked) with
      ⟨_, impossible⟩ | ⟨_, _, _, impossible⟩ <;> cases impossible

end ProvableZdr.Gate.Proof.QuietRest.Uncovered

import ProvableZdr.Gate.TraceProofs.Replay
import ProvableZdr.Gate.TraceProofs.ReplyDispatch
import LinuxUserProofs.VM.Decisions
import ProvableZdr.Gate.LinuxLemmas.SpecSafety
import ProvableZdr.Gate.Proof.EnginePendingCall

/-! Consequences of the finite solo prefix at the next child kernel decision. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUserProofs.VM

/-- Replay may extend the solo prefix until its first exit. Each call in the suffix
retains the concrete machine state where the observer recorded it. -/
theorem extend_solo_prefix {initial atChild : KernelState} {es : List Edge}
    (run : AdmittedEdges initial es atChild) (live : ∀ e ∈ es, Ladder.exitStatus? e.events = none)
    (suffix : List Decision) :
    (Ladder.trace P initial (es.map Edge.decision ++ suffix)).state = (Ladder.trace P atChild suffix).state ∧
      (∀ c ∈ Llama2c.syscallsAt atChild suffix, c ∈ Llama2c.syscallsAt initial (es.map Edge.decision ++ suffix)) := by
  induction es generalizing initial with
  | nil => subst atChild; exact ⟨rfl,fun _ m => m⟩
  | cons e es ih =>
    obtain ⟨rfl,step,tail⟩ := run
    obtain ⟨state,calls⟩ := ih tail (fun x m => live x (List.mem_cons_of_mem _ m))
    have continues := live e List.mem_cons_self
    simp only [List.map_cons, List.cons_append, Ladder.trace, Llama2c.syscallsAt, step,
      continues, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ⟨state,fun c m => List.mem_append_right _ (calls c m)⟩

/-- An admitted prefix advances the standalone trace to the actual replay state before
the suffix runs. A prior child exit would have stopped the ladder at that earlier edge. -/
theorem live_prefix_ending {initial s history} (run : AdmittedEdges initial history s)
    (live : ∀ e ∈ history, Ladder.exitStatus? e.events = none) (suffix : List Decision) :
    (Ladder.trace P initial (history.map Edge.decision ++ suffix)).ending = (Ladder.trace P s suffix).ending := by
  induction history generalizing initial with
  | nil => subst s; rfl
  | cons e tail ih =>
    obtain ⟨rfl,step,rest⟩ := run
    simpa only [List.map_cons,List.cons_append,Ladder.trace,step,live e List.mem_cons_self,
      Option.isSome_none,Bool.false_eq_true,ite_false] using
      ih rest (fun e h => live e (List.mem_cons_of_mem _ h))

/-- All next standalone decisions are covered by the published finite-prefix theorem,
including refused packets and modeled failures of the kernel's internal invariants. The decision
is not the outside reader's (`PassiveOutsideList`); for a concrete decision instance search
finds it (`LinuxLemmas.NotOutside`). -/
theorem no_stop_after_prefix {initial s tid ports history}
    (safe : Llama2c.PrefixSafe initial tid ports) (run : AdmittedEdges initial history s)
    (live : ∀ e ∈ history, Ladder.exitStatus? e.events = none) (d : Decision)
    [passive : ProvableZdr.Gate.LinuxLemmas.NotOutside d] :
    (∀ g, Engine.step P s d ≠ .gap g) ∧ ∀ why, Engine.step P s d ≠ .brokenInvariant why := by
  have observed := safe (history.map Edge.decision ++ [d])
    (ProvableZdr.Gate.LinuxLemmas.passive_append (ProvableZdr.Gate.LinuxLemmas.passive_of_admitted run)
      (ProvableZdr.Gate.LinuxLemmas.passive_singleton passive.ne))
  obtain ⟨gap,broken,_⟩ := observed
  rw [live_prefix_ending run live [d]] at gap broken
  exact ⟨fun g h => gap g (by simp [Ladder.trace,h]),fun why h => broken why (by simp [Ladder.trace,h])⟩

theorem no_gap_after_prefix {initial s tid ports history}
    (safe : Llama2c.PrefixSafe initial tid ports) (run : AdmittedEdges initial history s)
    (live : ∀ e ∈ history, Ladder.exitStatus? e.events = none) (d : Decision)
    [ProvableZdr.Gate.LinuxLemmas.NotOutside d] (g : Gap) :
    Engine.step P s d ≠ .gap g :=
  (no_stop_after_prefix safe run live d).1 g

/-- The actual handler's successful result preserves registered rseq areas.
A failure would be a kernel gap on the same decision at the reached solo state. -/
theorem PendingEntry.areasKept_of_prefix {initial s tid t e ports history answers result}
    (site : PendingEntry s tid t e) (safe : Llama2c.PrefixSafe initial tid ports)
    (before : AdmittedEdges initial history s) (live : ∀ edge ∈ history, Ladder.exitStatus? edge.events = none)
    (handler : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok result) : Rseq.areasKept s.external result.kernel = true := by
  cases kept : Rseq.areasKept s.external result.kernel with
  | true => rfl
  | false =>
    obtain ⟨ref,pending,task,entry⟩ := LinuxUserProofs.pendingSyscall?_of site.current site.found site.phase
    apply False.elim (no_gap_after_prefix safe before live (.reply answers) (.feature Rseq.areaChangeGapReason) ?_)
    simp only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
      Engine.replySyscall,Engine.seccompVerdict,task,site.filters,entry,syscallNumber_eq,handler,
      Engine.completeSyscall,Rseq.guardTransition,kept]

/-- Applying prefix safety to one more admitted solo decision excludes blocked
and interrupted returns, also when that decision is a fatal exit. -/
theorem safe_after_decision {loaded s u tid ports es d events}
    (safe : Llama2c.PrefixSafe loaded tid ports) (run : AdmittedEdges loaded es s)
    (live : ∀ e ∈ es, Ladder.exitStatus? e.events = none)
    (step : Engine.step P s d = .next u events) : Llama2c.Safe loaded u tid ports := by
  have observed := ProvableZdr.Gate.LinuxLemmas.prefix_state safe (es.map Edge.decision ++ [d])
  rw [(extend_solo_prefix run live [d]).1] at observed
  cases h : (Ladder.exitStatus? events).isSome <;> simpa [Ladder.trace,step,h] using observed

/-- A call saved at a live standalone prefix meets the engine rules before any reply: the
engine's pending-call fact (`Engine.pendingCallOk`), read at the replay state. -/
theorem pending_at_prefix {loaded s tid l lim body sys user ports es}
    (launch : Llama2c.LaunchFor engineElf loaded tid l lim body sys user ports) (run : AdmittedEdges loaded es s)
    (live : ∀ e ∈ es, Ladder.exitStatus? e.events = none) : ProvableZdr.Gate.Proof.Engine.PendingCallOk s tid := by
  have reached := (extend_solo_prefix run live []).1
  simp only [List.append_nil,Ladder.trace] at reached
  have pending := ProvableZdr.Gate.Proof.Engine.pendingCallOk launch (es.map Edge.decision)
    (ProvableZdr.Gate.LinuxLemmas.passive_of_admitted run)
  rw [reached] at pending
  exact pending

end ProvableZdr.Gate.FrameProofs

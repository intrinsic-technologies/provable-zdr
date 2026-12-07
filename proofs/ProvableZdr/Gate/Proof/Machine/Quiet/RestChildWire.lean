import ProvableZdr.Gate.Proof.Machine.Quiet.RestPeerResponse
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive
import ProvableZdr.Gate.Proof.Sub.MTruncate.Routed
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsRetry
import ProvableZdr.Gate.Proof.Invariant.TimerWaitSource

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- With a live child, a blocked PID 1 can only be sleeping or waiting for the child.
The source and successor therefore cannot share a blocked wire read or write. -/
theorem no_blocked_wire_peer {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a)
    (peer : PeerDecision s d) : ¬BlockedWire (h ++ [⟨s,d,u,es⟩]) u := by
  rintro ⟨task,entry,wait,found,blocked,issue⟩
  have wire : (Engine.syscallNumber entry.context).toNat ∈ [0,1] := by
    rcases issue with ⟨_,nr⟩ | ⟨_,nr⟩ <;> simp [nr]
  have exclude {tid other init prev} (child : tid ≠ pid1) (live : s.external.task? tid = some other)
      (row : s.external.task? pid1 = some init) (phase : init.phase = .blocked entry prev) : False := by
    have args := src.extra.stop.pid1WaitArgs row phase
    rcases Sub.ChildReadEnds.ForkSlot.pid1ChildWaits inv src child live row phase with
      ⟨sl,rfl⟩ | ⟨tg,a,usage,rfl⟩
    · rw [args.1] at wire
      exact (by decide : (230#64).toNat ∉ ([0,1] : List Nat)) wire
    · rw [args.1] at wire
      exact (by decide : (61#64).toNat ∉ ([0,1] : List Nat)) wire
  rcases kind with ⟨ans,rfl⟩ | ⟨tid,ans,rfl⟩
  · cases cur : s.external.current with
    | none =>
      obtain ⟨_,facts⟩ := src.machine.procs
      exact reply_without_current cur facts.noNotification step
    | some tid =>
      have child : tid ≠ pid1 := fun eq => peer (eq ▸ cur)
      obtain ⟨other, live⟩ := current_task src.machine cur
      obtain ⟨init, row, kept | ⟨_, parked⟩⟩ := (Pid1Phase.reply inv src.machine step).task task found
      · rw [blocked] at kept
        change (∃ prev, init.phase = .blocked entry prev) ∨ _ at kept
        rcases kept with ⟨prev,phase⟩ | ⟨pending,_⟩
        · exact exclude child live row phase
        · exact peer (Sub.MTruncate.pendingCurrent inv src.prefixMachine row pending)
      · simp_all
  · obtain ⟨other,_,_,live,_,_⟩ := Timerfd.resume_source step
    have same := Sub.PhaseWindows.childRetryPhase inv src.machine peer step
    change (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase at same
    rw [found, Option.map_some, blocked] at same
    obtain ⟨init,row,phase⟩ := Option.map_eq_some_iff.mp same.symm
    exact exclude peer live row phase

theorem wire_peer_response_deselected {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a)
    (peer : PeerDecision s d) (off : u.external.current ≠ some pid1) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w :=
  wire_peer_response_off inv src hist step quiet kind peer off (no_blocked_wire_peer inv src step kind peer)

end ProvableZdr.Gate.Proof.QuietRest

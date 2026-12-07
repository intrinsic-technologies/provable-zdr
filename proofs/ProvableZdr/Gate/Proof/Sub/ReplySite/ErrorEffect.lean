import ProvableZdr.Gate.Proof.Sub.ReplySite.Error
import ProvableZdr.Gate.Proof.Sub.ReplySite.ErrorArrival
import ProvableZdr.Gate.Proof.Sub.ReplySite.Deadline
import ProvableZdr.Gate.Proof.Sub.ReplySite.Initial

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser Contracts.Wire
open Contracts.Attempt (advance_def drain_def pause_def reading_def)

private theorem fatal_pending {s : Session} {k i due f} (waiting : s.phase = .waitingToReply k i due f) :
    (step s .fatal).pending = .empty := by
  obtain ⟨life, phase, pending, actions⟩ := s
  cases waiting
  unfold step
  rw [advance_def]
  simp only [pause_def]
  rw [drain_def]
  simp only [reading_def, Bool.not_false, Bool.true_or, ↓reduceIte, pure, Id.run]

/-- An immediate errno emits no wire bytes. An interruption keeps the waiting session.
Every other negative return enters truncation and preserves validity, attempts, cursor and plan. -/
theorem error_reply (deadline : SavedDeadline) : ErrorReply := by
  intro h s w answers u c n inv owner ran _ call pid nr result neg log
  obtain ⟨tid, number, args, returned⟩ := c
  dsimp only at pid nr result
  subst tid number returned
  let e := Edge.mk s (.reply answers) u []
  obtain ⟨p, pending, clock, absolute, arg3, update, rip⟩ := error_return inv owner ran call
  obtain ⟨ref, seen, nr, _, _⟩ := Contracts.Attempt.call_reply rfl call
  cases Option.some.inj (seen.symm.trans pending)
  obtain ⟨found, saved, _⟩ := Contracts.Attempt.ref_task p
  obtain ⟨k, i, due, f, waiting, bytes⟩ := deadline inv owner ⟨p.task, found, .inl saved⟩ nr.symm
  obtain ⟨j, q, t, killAt, active, atIdx, start, dls⟩ := SealSite.waiting_deadline inv.endpoint.monitor waiting
  have obs := observe_error (monAt installed h) call neg clock absolute log active atIdx start dls
    (arg3 ▸ bytes) waiting
  let a := monAt installed h
  have mon : monAt installed (h ++ [e]) =
      {(if n = -4 then a else {a with session := step a.session .fatal}) with pos := a.pos + 1} := by
    simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (fun b : Monitor => {b with pos := a.pos + 1}) obs
  have valid : (monAt installed (h ++ [e])).valid = true := by
    rw [mon]; split <;> exact inv.endpoint.monitor
  have attempts : (monAt installed (h ++ [e])).attempts = a.attempts := by
    rw [mon]; split <;> rfl
  have bound : SendPendingCut installed (h ++ [e]) := by
    intro _
    change (monAt installed (h ++ [e])).session.pending.size < 8
    rw [mon]
    split
    · exact inv.endpoint.memory.sendPending (by rw [waiting]; intro receiving; cases receiving)
    · change (step a.session .fatal).pending.size < 8
      rw [fatal_pending waiting]; decide
  obtain ⟨cuts, refined⟩ := error_arrival inv owner ran call p update rip bound attempts
  have mi := reached_machineInv inv
  have target := machineInv_step inv mi ran
  have edge := effect_edge_facts inv mi target ran
  have silent := nsm_silent (e := e) log
  have actor : e.actor = some pid1 := p.selected
  have inputs : rxAt installed (h ++ [e]) = rxAt installed h := by
    simp [rxAt, received, List.filterMap_append, show e.call = _ from call, silent, actor, e,
      bind, Option.bind, guard, failure, Alternative.failure]
  have output : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [e, vsockOut]
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := congrArg (fun x => (channels x).session) output
  have frames : framesAt installed (h ++ [e]) = framesAt installed h := congrArg records raw
  have plan : planned installed (h ++ [e]) w = planned installed h w := by simp only [planned, frames]
  have sock : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    unfold socketHistory
    rw [List.foldl_append]
    generalize List.foldl _ _ h = past
    simp only [List.foldl_cons, List.foldl_nil, show e.call = _ from call]
    rfl
  obtain ⟨count, sockets, ok, connects, heartbeat, echo⟩ := inv.endpoint.channels
  have channel : ChannelFacts installed (h ++ [e]) :=
    ⟨by simpa [List.filter_append, show e.call = _ from call] using count,
      sock ▸ sockets, output ▸ ok, output ▸ connects, output ▸ heartbeat, output ▸ echo⟩
  have noOverflow : ¬ OverflowSeen h := by
    intro earlier
    have phase := (inv.endpoint.overflow earlier).1
    rw [waiting] at phase
    exact phase
  refine .quiet ran rfl ⟨edge, ⟨cuts, tailSource_quiet inv.endpoint.tail frames raw,
    channel, valid, ?_, ?_, target.engineSockets, ?_, refined, target.pid1.pid1Quiet,
    target.pid1.pid1Process, target.pid1.noKvm⟩, packet_sources_extend ..,
    fun earlier => (noOverflow earlier).elim, plan ▸ .keep rfl rfl,
    inv.index_of_keep plan (.noSent plan (.of_nonwrite call (by decide : (230 : Nat) ≠ 1)))⟩
    plan (congrArg Prod.fst silent)
  · rw [raw, plan]; exact inv.endpoint.bytes
  · apply same_nsm (e := e) _ (congrArg Prod.fst silent) inv.endpoint.nsm
    rw [inputs]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨prior, member, overflow⟩
    rcases List.mem_append.mp member with earlier | last
    · exact (noOverflow ⟨prior, earlier, overflow⟩).elim
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨other, _, lookup, _, nr, _⟩ := overflow
      have eq := congrArg Call.nr (Option.some.inj (lookup.symm.trans call))
      exact ((by decide : (230 : Nat) ≠ 228) (eq.symm.trans nr)).elim

/-- The REP site is covered once the copied deadline and monitor phase are identified. -/
theorem coverage_of_copy (phase : WaitingAtCopy) (bytes : SealSite.ReplyDeadlineBytes)
    (h s w d) (inv : Invariant installed h s w)
    (net : NetworkDecision d = false) (turn : engineTurn s d = false)
    (site : gateSite h s d = .reply) : DecisionCoverage h s w d (SendCall h w) := by
  have saved : SavedDeadline := saved_deadline phase bytes
  exact coverage (sleep_reply (error_reply saved)) (sleep_resume saved) h s w d inv net turn site

end ProvableZdr.Gate.Proof.Sub.ReplySite

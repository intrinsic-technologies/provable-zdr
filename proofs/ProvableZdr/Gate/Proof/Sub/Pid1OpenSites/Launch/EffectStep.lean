import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Effect
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # The effect of a PID-1 call at the launch site: the induction step

Split from `Launch/Effect.lean` so that the static lemmas there (and `Launch/Observe.lean`) do
not import the history induction. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls

/-- The successor effect of one PID-1 call at the launch site, from its record. The cursor and
the plan stay, and the NSM is asked nothing. -/
theorem launch_call_effect {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (tid : c.tid = pid1)
    (facts : LaunchCall h ⟨s, d, u, es⟩) :
    Effect installed h w ⟨s, d, u, es⟩ w ∧
      planned installed (h ++ [⟨s, d, u, es⟩]) w = planned installed h w ∧
      (installed.nsm.observe ⟨s, d, u, es⟩).1 = [] := by
  let e : Edge := ⟨s, d, u, es⟩
  change LaunchCall h e at facts
  change e.call = some c at call
  change Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
    (installed.nsm.observe e).1 = []
  have mi' : MachineInv u := machineInv_step inv mi step
  have edgeFacts : EdgeFacts installed e := effect_edge_facts inv mi mi' step
  have number := facts.number c call
  have actor : e.actor = some pid1 := tid ▸ actor_of_call call
  -- The wire state is the old one.
  have ns : installed.nsm.observe e = ([], []) := nsm_silent (e := e) facts.nsm
  have ops : vsockOut installed.vsock (history (h ++ [e])) =
      vsockOut installed.vsock (history h) := by
    simp [vsockOut, facts.quiet]
  have raw : rawAt installed (h ++ [e]) = rawAt installed h :=
    congrArg (fun o => (channels o).session) ops
  have frames : framesAt installed (h ++ [e]) = framesAt installed h := congrArg records raw
  have plan : planned installed (h ++ [e]) w = planned installed h w := by
    simp only [planned, frames]
  have noPeer : ∀ f, e.callFile c = some f → c.nr = 0 →
      installed.vsock.peer e.before f = none := by
    intro f file nr
    obtain ⟨id, pipe⟩ := facts.files c f call (by rw [nr]; decide) file
    exact peer_pipe _ pipe
  have sources : SameSources (rxAt installed h) (rxAt installed (h ++ [e])) := by
    refine ⟨?_, ?_, ?_⟩
    · have none : (do
          let c ← e.call
          guard (c.tid == pid1 && c.nr == 0)
          let f ← e.callFile c
          guard (installed.vsock.peer e.before f == some (3, 5000))
          returnedBytes e c c.args.arg2) = (none : Option ByteArray) := by
        by_cases nr : c.nr = 0
        · cases file : e.callFile c with
          | none =>
            simp only [call, file, bind, Option.bind]
            split <;> rfl
          | some f =>
            simp only [call, file, noPeer f file nr, bind, Option.bind, guard, failure,
              Alternative.failure, reduceCtorEq, beq_iff_eq, ite_false]
            split <;> rfl
        · simp [call, nr, bind, Option.bind, guard, failure, Alternative.failure]
      simp only [rxAt, received, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, none, List.append_nil]
    · have nr : c.nr ≠ 318 := by
        intro eq
        rw [eq] at number
        exact absurd number (by decide)
      simp [rxAt, received, List.filterMap_append, call, nr, bind, Option.bind, guard,
        failure, Alternative.failure]
    · simp [rxAt, received, List.flatMap_append, ns]
  have no41 : c.nr ≠ 41 := by
    intro eq
    rw [eq] at number
    exact absurd number (by decide)
  have sockHist : socketHistory installed (history (h ++ [e])) =
      socketHistory installed (history h) := by
    have noId : c.nr = 0 → (e.callFile c).bind installed.vsock.socketId = none := by
      intro nr
      cases file : e.callFile c with
      | none => rfl
      | some f =>
        obtain ⟨id, pipe⟩ := facts.files c f call (by rw [nr]; decide) file
        exact socketId_pipe pipe
    rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute
      ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append)]
    simp only [facts.quiet, List.foldl_nil, Boot.boot_acquire_eq, call, Id.run, pure]
    by_cases nr : c.nr = 0
    · cases live : (socketHistory installed (history h)).live with
      | some id => simp [nr, noId nr]
      | none =>
        have off : (socketHistory installed (history h)).connected = false := by
          cases connected : (socketHistory installed (history h)).connected with
          | false => rfl
          | true =>
            have present := Boot.connected_has_live installed h
              inv.endpoint.channels.sockets connected
            simp [live] at present
        simp [nr, off]
    · simp [nr, no41]
  have channelsOk : ChannelFacts installed (h ++ [e]) := by
    obtain ⟨count, valid, ch, conn, hb, echo⟩ := inv.endpoint.channels
    refine ⟨by simpa [List.filter_append, call, no41] using count, sockHist ▸ valid,
      ops ▸ ch, ops ▸ conn, ops ▸ hb, ops ▸ echo⟩
  -- PID 1's position after the edge.
  have uSite : siteAt (h ++ [e]) u = .launch :=
    (siteAt_ret (h := h) (e := e) facts.after.user).trans site
  have userRet : gateUser u → u.RIP.toNat ∈ wrapperRets := fun user => facts.after.user user
  have savedNumber : ∀ t entry, u.external.task? pid1 = some t → Saved t.phase entry →
      (Engine.syscallNumber entry.context).toNat ∈ [0, 1, 61, 230] := facts.after.saved
  have cuts : MachineCuts installed (h ++ [e]) u w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => facts.pending, facts.low⟩
    · intro record
      obtain ⟨current, user, pc⟩ := record
      have at_ : u.RIP.toNat = ReleasePC.readFrame := by rw [pc]; rfl
      exact ((ret_away _ (userRet ⟨current, user⟩)).1 at_).elim
    · intro current pc
      exact ((live_away _ (facts.after.live current)).1 pc).elim
    · intro current pc
      exact ((live_away _ (facts.after.live current)).2.1 pc).elim
    · intro current pc
      exact ((live_away _ (facts.after.live current)).2.2 pc).elim
    · rintro (⟨ctx, found, pc⟩ | ⟨t, entry, lookup, pending, nr⟩)
      · exact ((ret_away _ (facts.after.scrub found)).2.2.1 pc).elim
      · have saved : Saved t.phase entry := by
          cases phase : t.phase <;> simp_all [Task.Phase.syscallEntry?, Saved]
        have mem := savedNumber t entry lookup saved
        rw [nr] at mem
        exact absurd mem (by decide)
    · intro selected pc
      have at_ : u.RIP.toNat = 0x4003b0 := by rw [pc]; rfl
      exact ((ret_away _ (facts.after.user selected)).2.1 at_).elim
  have wireRef : WireRefinement installed (h ++ [e]) u w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro header user pc
      have away := ret_away _ (userRet user)
      cases header
      · exact (away.2.2.2.2.1 pc).elim
      · exact (away.2.2.2.1 pc).elim
    · intro _ _ _ _ _ atRead
      rw [uSite] at atRead
      contradiction
    · intro user pc
      exact ((ret_away _ (userRet user)).2.2.2.2.2.1 pc).elim
    · intro _ _ _ _ _ sends
      rw [uSite] at sends
      simp [Site.writes] at sends
    · intro _ atRead
      rw [uSite] at atRead
      contradiction
    · intro _ sends
      rw [uSite] at sends
      simp [Site.writes] at sends
    · intro _ atRead
      rw [uSite] at atRead
      contradiction
    · intro _ sends
      rw [uSite] at sends
      simp [Site.writes] at sends
    · intro user lo hi
      exact ((ret_away _ (userRet user)).2.2.2.2.2.2.1 ⟨lo, hi⟩).elim
    · intro _ atSite
      rw [uSite] at atSite
      simp at atSite
  have killOk : KillCut installed (h ++ [e]) u := by
    refine ⟨?_, ?_, ?_⟩
    · intro user pc
      exact ((ret_away _ (userRet user)).2.2.2.2.2.2.2.1 pc).elim
    · intro user pc
      exact ((ret_away _ (userRet user)).2.2.2.2.2.2.2.2 pc).elim
    · intro t entry lookup phase nr
      have mem := savedNumber t entry lookup phase
      rw [nr] at mem
      exact absurd mem (by decide)
  have endpointOk : Endpoint installed (h ++ [e]) u w :=
    ⟨cuts, tailSource_quiet inv.endpoint.tail frames raw, channelsOk, facts.valid,
      by rw [raw, plan]; exact inv.endpoint.bytes,
      same_nsm sources (congrArg Prod.fst ns) inv.endpoint.nsm,
      edgeFacts.after, facts.overflow,
      ⟨fun _ => wireRef, facts.attempts, facts.machine, killOk, facts.lifetime⟩,
      mi'.pid1.pid1Quiet, mi'.pid1.pid1Process, mi'.pid1.noKvm⟩
  have afterOverflow : OverflowSeen h → AfterOverflow installed e := by
    intro seen
    refine ⟨facts.noFork seen, ?_, ?_⟩
    · intro c' call' _ nr
      cases Option.some.inj (call.symm.trans call')
      rw [nr] at number
      exact absurd number (by decide)
    · intro id bytes mem
      rw [facts.quiet] at mem
      exact absurd mem List.not_mem_nil
  have noSent : Pid1Entries.Reply.NoSentCall installed e := by
    apply Pid1Entries.Reply.NoSentCall.of_peer
    intro other found _ write
    cases Option.some.inj (call.symm.trans found)
    cases file : e.callFile c with
    | none => simp
    | some f =>
      obtain ⟨id, pipe⟩ := facts.files c f call (by simp [write]) file
      simp [peer_pipe _ pipe]
  exact ⟨⟨edgeFacts, endpointOk, sources.extend, afterOverflow, by rw [plan]; exact .keep rfl rfl,
    inv.index_of_keep plan (.noSent plan noSent)⟩,
    plan, congrArg Prod.fst ns⟩

/-- The claim from the records of the two parts of the launch site. -/
theorem parentCalls (pre : PreClockCalls) (post : PostForkCalls) : ParentCalls := by
  intro h s w d u es c inv mi _ _ site parent _ step call
  have tid : c.tid = pid1 := parent c.tid (by
    have actor := actor_of_call call
    cases d <;> first | exact actor | simp [Edge.call] at call)
  have record : LaunchCall h ⟨s, d, u, es⟩ := by
    by_cases early : Prepare h s
    · exact pre inv mi site step call tid early
    · exact post inv mi site step call tid early
  obtain ⟨effect, plan, quiet⟩ := launch_call_effect inv mi site step call tid record
  exact ⟨w, effect, .inl plan, quiet⟩

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch

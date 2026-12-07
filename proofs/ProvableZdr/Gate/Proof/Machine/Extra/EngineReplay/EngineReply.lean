import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.PremiseTypes
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentTurn
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentActive

/-!
# The engine's own syscall replies

A reply that completes a live engine's pending call other than `exit_group` appends the joint
edge to the current projection. The paired solo reply (`ReplyOutcome`, from the per-call
handlers of `ProvableZdr/Gate/TraceProofs/ChildReplySite`) extends the matched prefix (`replyPrefix`) and
gives every next-source field at the successors (`replySource`). The edge leaves every other
record alone: the engine is the only child task, its call neither forks nor kills, and it stays
live with no fatal status, so no deadline cut moves (`engineReplyStep`).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
  Extra.ChildTrack
open ProvableZdr.Gate.Contracts.Attempt (inv_bind_forIn)

set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

/-- An exit-free list of events contains no exit. -/
theorem exit_not_mem {es : List Event} (quiet : Ladder.exitStatus? es = none) {p st} :
    Event.exit p st ∉ es := by
  intro hit
  unfold Ladder.exitStatus? at quiet
  have := List.findSome?_eq_none_iff.mp quiet _ hit
  simp at this

/-- An exit-free edge after which the child is live and its group has no fatal status cannot
deliver a deadline kill. -/
theorem noDeliveryOfAlive {e : Edge} {tid : Tid} (quiet : Ladder.exitStatus? e.events = none)
    (alive : Unkilled e.after tid) (live : ∀ t, e.after.external.task? tid = some t → t.exitWork = none) :
    Delivery tid e = false := by
  have noExits : ∀ ev ∈ e.events, ∀ p st, ev ≠ Event.exit p st := by
    intro ev mem p st eq
    subst eq
    exact exit_not_mem quiet mem
  rw [Contracts.Attempt.deliveredKill_def,skipped_dying,skipped_exits]
  have exitsNil : e.events.filterMap (fun
      | Event.exit p s => if p == tid.toProcessId then some s else none
      | _ => none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro ev mem
    cases ev with
    | exit p st => exact (noExits _ mem p st rfl).elim
    | _ => rfl
  unfold Unkilled at alive
  cases proc : e.after.external.process? tid.toProcessId with
  | none => simp [proc] at alive
  | some p =>
    simp only [proc,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none] at alive
    obtain ⟨⟨g,x⟩,_⟩ := alive
    cases row : e.after.external.task? tid with
    | none =>
      simp [proc,row,g,x,exitsNil]
      intro _ ev mem
      cases ev <;> first | rfl | exact (noExits _ mem _ _ rfl).elim
    | some t =>
      simp [proc,row,g,x,live t row,exitsNil]
      intro _ ev mem
      cases ev <;> first | rfl | exact (noExits _ mem _ _ rfl).elim

/-- The next source after a paired reply. -/
theorem replySource {run : ChildRun} {past : List Edge} {j s finish next answers events}
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (out : ReplyOutcome run j s finish next answers events)
    (output : ∀ t, finish.external.task? run.tid = some t → t.exitWork = none →
      SinkPair run.sink finish next)
    (files : ∀ t, finish.external.task? run.tid = some t → t.exitWork = none →
      FilePair run finish next) :
    NextSource {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]}
      (past ++ [⟨s,.reply answers,next,events⟩]) finish next := by
  have allLive : ∀ x ∈ past ++ [⟨s,.reply answers,next,events⟩], Ladder.exitStatus? x.events = none := by
    intro x mem
    rcases List.mem_append.mp mem with old | last
    · exact live x old
    · obtain rfl := List.mem_singleton.mp last
      exact out.quiet
  refine ⟨fun _ _ _ => allLive,out.context,out.reply,out.waits,out.trap,out.input,?_,?_,output,files⟩
  · intro t w found exiting
    have none := out.live t found
    simp [Task.exitWork,exiting] at none
  · intro last status _ paid
    have seen : Event.exit run.tid.toProcessId status ∈
        (past ++ [Edge.mk s (.reply answers) next events]).flatMap Edge.events := by
      rw [paid]; simp
    obtain ⟨x,mem,hit⟩ := List.mem_flatMap.mp seen
    exact (exit_not_mem (allLive x mem) hit).elim

/-- The matched prefix after a paired reply. -/
theorem replyPrefix {run joint loaded past j s finish next answers events}
    (held : ProjectionPrefix run joint loaded run.steps past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (clear : NoChildNotification ⟨j,.reply answers,finish,events⟩)
    (current : j.external.current = some run.tid)
    (actual : Engine.step P j (.reply answers) = .next finish events)
    (out : ReplyOutcome run j s finish next answers events) :
    ProjectionPrefix {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} joint loaded
      (run.steps ++ [⟨j,.reply answers,finish,events⟩]) (past ++ [⟨s,.reply answers,next,events⟩]) next := by
  have walk := held.advance live clear (by simp [ChildSink.selected,current]) actual (.paired out.solo out.same)
    out.same.2.2.2.2.1 (.equal (by simp))
  exact ⟨walk.history,walk.sink,walk.ledger,walk.ends⟩

/-- The paired solo reply of a live engine's call other than `exit_group` (`EngineReplyPair`; plan:
ProvableZdr.Gate.TraceProofs `ReplyHandlers` at `ChildSyscallSite`, with the joint
site from `MachineInv.engineSiteFrame` and the source pipe kept by every engine call). -/
def EngineReplyPair : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved},
    Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past s →
    NextSource run past j s → j.external.current = some run.tid → j.external.task? run.tid = some t →
    t.phase = .syscall saved → (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_exit_group →
    Unkilled j run.tid → Engine.step P j (.reply answers) = .next finish events →
    ∃ next, ReplyOutcome run j s finish next answers events

/-- The stdout pipe relation at the two successors of a paired reply. A write or writev moves
the same bytes into the same chunks on both sides; every other call leaves both pipes alone. -/
def EngineReplyOutput : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved next},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past s →
    NextSource run past j s → j.external.current = some run.tid → j.external.task? run.tid = some t →
    t.phase = .syscall saved → (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_exit_group →
    Unkilled j run.tid → Engine.step P j (.reply answers) = .next finish events →
    ReplyOutcome run j s finish next answers events →
    ∀ t', finish.external.task? run.tid = some t' → t'.exitWork = none →
      ∃ p q, finish.external.pipe? run.sink = some p ∧ next.external.pipe? soloPorts.sink = some q ∧
        p.buffers = q.buffers ∧ p.cachedPages = q.cachedPages ∧
        finish.external.pipeHasReader run.sink = true ∧ next.external.pipeHasReader soloPorts.sink = true

set_option hygiene false in
/-- Close a leaf of `observe` for `ActiveAt`, for an edge whose call by PID 1 is not a write. -/
macro "active_leaf'" : tactic => `(tactic| repeat' (first
  | assumption
  | (apply_assumption; done)
  | (apply active_modify)
  | (apply active_accept)
  | (apply active_file)
  | (apply active_request)
  | (apply active_feed <;> first
      | assumption
      | (intro _ h; cases h; done)
      | (intro _ _; exact not_write_of_ne (calls _ (by assumption) (tid_of_not_bne (by assumption)))
          (by assumption))
      | skip)))

set_option maxHeartbeats 4000000 in
/-- An edge whose call is not a `write` of PID 1 keeps a set active index. -/
theorem observe_active' (a : Monitor) (e : Edge) (i : Nat) (act : ActiveAt i a)
    (calls : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 1) : ActiveAt i (observe installed a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ act ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals active_leaf'
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact active_feed hb' (.nsm raw) (by intro _ h; cases h)
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | active_leaf'
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

/-- The descriptor relation at the two successors of a paired reply: `open` and `close` change
the same slots of both tables, a `read` of the input consumes the same chunks on both sides, and
every other call leaves the engine's tables and the input pipe alone. -/
def EngineReplyFiles : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved next},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past s →
    NextSource run past j s → j.external.current = some run.tid → j.external.task? run.tid = some t →
    t.phase = .syscall saved → (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_exit_group →
    Unkilled j run.tid → Engine.step P j (.reply answers) = .next finish events →
    ReplyOutcome run j s finish next answers events →
    ∀ t', finish.external.task? run.tid = some t' → t'.exitWork = none → FilePair run finish next

/-- A reply that completes a live engine's call other than `exit_group` retains the replay. -/
theorem engineReplyStepFromSource (frame : SourceImageFrame) (pair : EngineReplyPair)
    (output : EngineReplyOutput) (files : EngineReplyFiles) {h s w answers u es tid t saved}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (current : s.external.current = some tid)
    (child : tid ≠ pid1) (found : s.external.task? tid = some t) (phase : t.phase = .syscall saved)
    (number : (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_exit_group)
    (engine : childExecutable s tid = some 4) (noExec : ∀ x, executed ⟨s,.reply answers,u,es⟩ x = false)
    (step : Engine.step P s (.reply answers) = .next u es) :
    EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have held := src.extra.replay
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨_,factsU⟩ := Fields.Procs.step_reply inv mi step
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have live : t.exitWork = none := by simp [Task.exitWork,phase]
  have awake : ∀ ctx, t.phase ≠ .parked ctx := by intro ctx parked; rw [phase] at parked; cases parked
  have alive0 := held.unkilled child found live engine awake
  obtain ⟨i,q,run,joint,b,req,weights,loaded,who,rec,cur,origin,launch⟩ :=
    held.locateCurrent child found live engine alive0
  subst who
  obtain ⟨past,solo,pre,source⟩ := held.walk rec origin launch
  obtain ⟨_,out⟩ := pair inv src rec cur launch pre (source cur) current found phase number alive0 step
  have act : actor s (.reply answers) = some run.tid := by simp [actor,current]
  have calls (c : Call) (hc : (Edge.mk s (.reply answers) u es).call = some c) : c.tid ≠ pid1 := by
    have whoCall := call_actor hc
    rw [act] at whoCall
    rw [← Option.some.inj whoCall]
    exact child
  have memTid : run.tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have absentAt (x : Tid) (ne : x ≠ pid1) (other : x ≠ run.tid) : s.external.task? x = none := by
    cases row : s.external.task? x with
    | none => rfl
    | some _ =>
      have memX : x ∈ s.external.tasks :=
        Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
      have hx := (facts.domain.task x memX).resolve_left ne
      have ht := (facts.domain.task run.tid memTid).resolve_left child
      exact (other (Option.some.inj (hx.trans ht.symm))).elim
  have image (x : Tid) (ne : x ≠ pid1) : ImageStep ⟨s,.reply answers,u,es⟩ x :=
    frame inv src ne step (fun c n hc parent _ _ => calls c hc parent)
  have onlyU (x : Tid) (t' : Task) (ne : x ≠ pid1) (row : u.external.task? x = some t') : x = run.tid := by
    apply Classical.byContradiction
    intro other
    have gone := (image x ne).absent (absentAt x ne other)
    rw [gone] at row
    cases row
  have noDelivery : Delivery run.tid ⟨s,.reply answers,u,es⟩ = false :=
    noDeliveryOfAlive out.quiet out.alive out.live
  have pastLive := source cur |>.live t found live
  have clear : NoChildNotification ⟨s,.reply answers,u,es⟩ := ⟨facts.noNotification,factsU.noNotification⟩
  apply retainedRowsStepWith inv held
  · exact observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act)
      (fun c hc parent => (calls c hc parent).elim)
  · intro x out'
    rw [outstandingChild_snoc,childAfter_other calls] at out'
    exact out'
  · intro x t' i' ne row _ _ active
    exact observe_active' _ _ i' active (fun c hc parent => (calls c hc parent).elim)
  · intro x t' ne row _ _ outX
    rw [outstandingChild_snoc,childAfter_other calls]
    exact outX
  · intro x ne relevant win
    have same : x = run.tid := by
      rcases relevant with ⟨t',row,_,_⟩ | ⟨i',q',y,attempt,active,childAt,_,_⟩
      · exact onlyU x t' ne row
      · cases Option.some.inj (active.symm.trans cur.1)
        cases Option.some.inj (attempt.symm.trans rec.attempt)
        exact Option.some.inj (childAt.symm.trans rec.channels.1)
    subst same
    apply ignoredCut win
    · change Option.any _ _ = false
      cases hc : (Edge.mk s (.reply answers) u es).call with
      | none => rfl
      | some c => simp [calls c hc]
    · exact noDelivery
  · exact noExec
  · intro x t' ne row liveX engineX
    have same := onlyU x t' ne row
    subst same
    refine ⟨t,found,live,engine,⟨fun _ => alive0,fun _ => out.alive⟩,fun dead => (dead alive0).elim⟩
  · intro x lo picked
    have same := selected_actor act picked
    subst same
    exact cur.2.1
  · intro i' q' run' joint' b' req' weights' loaded' past' solo' rec' cur' launch' pre' source'
    have sameIdx := Option.some.inj (cur'.1.symm.trans cur.1)
    subst sameIdx
    have sameTid : run'.tid = run.tid := Option.some.inj (cur'.2.1.symm.trans cur.2.1)
    have found' : s.external.task? run'.tid = some t := sameTid ▸ found
    have current' : s.external.current = some run'.tid := sameTid ▸ current
    have alive' : Unkilled s run'.tid := sameTid ▸ alive0
    obtain ⟨next,out'⟩ := pair inv src rec' cur' launch' pre' source' current' found' phase number alive' step
    have pick : appendSelected run' ⟨s,.reply answers,u,es⟩ =
        {run' with steps := run'.steps ++ [⟨s,.reply answers,u,es⟩]} := by
      simp [appendSelected,ChildSink.selected,current']
    rw [pick]
    have live' := source'.live t found' live
    exact ⟨_,_,replyPrefix pre' live' clear current' step out',replySource live' out'
      (output inv src rec' cur' launch' pre' source' current' found' phase number alive' step out')
      (files inv src rec' cur' launch' pre' source' current' found' phase number alive' step out')⟩

/-- The engine's other replies: the reply completing `exit_group` and the replies that advance
its exit stages (`EngineReplyExit`; plan: Claims-E `align_cleanup`,
`align_resource_release` and `ExitSource.lean`'s `continue*` for the paid case). -/
def EngineReplyExit : Prop :=
  ∀ {h s w answers u es tid t}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some tid → tid ≠ pid1 → s.external.task? tid = some t →
    (t.exitWork = none → childExecutable s tid = some 4) →
    (∀ saved, t.phase = .syscall saved → (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_exit_group) →
    (∀ x, executed ⟨s,.reply answers,u,es⟩ x = false) →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

theorem advanceEngineReplyOfFromSource (frame : SourceImageFrame) (pair : EngineReplyPair)
    (output : EngineReplyOutput) (files : EngineReplyFiles) (exits : EngineReplyExit) :
    AdvanceEngineReply := by
  intro h s w answers u es tid t inv src current child found image noExec step
  by_cases main : ∃ saved, t.phase = .syscall saved ∧
      (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_exit_group
  · obtain ⟨saved,phase,number⟩ := main
    have live : t.exitWork = none := by simp [Task.exitWork,phase]
    exact engineReplyStepFromSource frame pair output files inv src current child found phase number (image live) noExec step
  · exact exits inv src current child found image
      (fun saved phase => Classical.byContradiction fun ne => main ⟨saved,phase,ne⟩) noExec step

end ProvableZdr.Gate.Proof.Extra.EngineReplay

import ProvableZdr.Gate.Proof.Pid1Prov.PrepFork
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Contracts.Attempt.InputClose

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserPrelude Launch Contracts.Attempt

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The attempt at this index has already received its clock sample. -/
private def Sampled (i : Nat) (a : Monitor) : Prop :=
  ∃ q, a.attempts[i]? = some q ∧ q.t.isSome = true

private theorem Sampled.congr {i a b} (prev : Sampled i a) (eq : b.attempts = a.attempts) : Sampled i b := by
  unfold Sampled; rw [eq]; exact prev

private theorem Sampled.modify {i a} (prev : Sampled i a) (f : Spec.Gate.Attempt → Spec.Gate.Attempt)
    (keep : ∀ q, q.t.isSome = true → (f q).t.isSome = true) : Sampled i (ModifyAttempt a f) := by
  obtain ⟨q,atQ,sample⟩ := prev
  unfold Sampled
  rw [modifyAttempt_get]
  split
  · exact ⟨f q,by simp [atQ],keep q sample⟩
  · exact ⟨q,atQ,sample⟩

private theorem Sampled.push {i a b} {new : Spec.Gate.Attempt} (prev : Sampled i a)
    (arr : b.attempts = a.attempts.push new) : Sampled i b := by
  obtain ⟨q,atQ,sample⟩ := prev
  have bound := (Array.getElem?_eq_some_iff.mp atQ).1
  exact ⟨q,by rw [arr,Array.getElem?_push,ite_eq_right (by omega)]; exact atQ,sample⟩

private theorem Sampled.finish {i a b} (prev : Sampled i a) {k pos : Nat}
    (eq : b.attempts = a.attempts.modify k (fun q => {q with finishAt := some pos})) : Sampled i b := by
  obtain ⟨q,record,stamp⟩ := prev
  unfold Sampled
  rw [eq,Array.getElem?_modify]
  split
  · exact ⟨{q with finishAt := some pos},by simp [record],stamp⟩
  · exact ⟨q,record,stamp⟩

private theorem Sampled.feed {i a} (prev : Sampled i a) (input : Input) : Sampled i (Feed a input) := by
  rw [feed_def]
  simp only [Id.run,modifyAttempt_def]
  repeat' split
  all_goals first
    | exact prev.congr rfl
    | exact prev.push rfl
    | exact prev.finish rfl

private theorem Sampled.accept {i a} (prev : Sampled i a) (bs : ByteArray) : Sampled i (acceptBytes a bs) := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first | exact prev.congr rfl | (apply Sampled.modify; exact prev.congr rfl; exact fun _ => id)

private theorem Sampled.file {i a} (prev : Sampled i a) (e c n) : Sampled i (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first | exact prev.congr rfl | (apply Sampled.feed; exact prev.congr rfl)

set_option maxHeartbeats 3000000 in
private theorem Sampled.request {i a} (prev : Sampled i a) (q e c n) : Sampled i (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = ds
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact prev.congr rfl
    | (apply Sampled.modify prev; exact fun _ => id)
    | exact prev.feed _
    | (apply Sampled.feed; apply Sampled.modify prev; exact fun _ => id)
    | (apply Sampled.feed; apply Sampled.modify prev; exact fun _ _ => rfl)
    | (apply Sampled.feed; apply Sampled.congr _ rfl; exact prev.modify _ (fun _ => id))

set_option maxHeartbeats 4000000 in
private theorem Sampled.observe {i a} (prev : Sampled i a) (m : Model) (e : Edge) : Sampled i (observe m a e) := by
  unfold Spec.Gate.observe Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ prev ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first | exact hb.congr rfl | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' prior
        exact prior.feed (.nsm raw)
      · intro b hb
        repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
        all_goals first
          | exact hb.congr rfl
          | exact hb.feed _
          | (apply Sampled.feed; exact hb.congr rfl)
          | (apply Sampled.feed; exact (hb.feed .fatal).congr rfl)
          | exact hb.file _ _ _
          | exact hb.request _ _ _ _
          | apply_assumption
    · intro J hj
      split
      · repeat inv_have_step
        exact hj _ _ (hb.congr rfl)
      · exact hj _ _ hb

private theorem Sampled.along {i h} (start : Sampled i (monAt installed h)) (tail : List Edge) :
    Sampled i (monAt installed (h ++ tail)) := by
  induction tail generalizing h with
  | nil => simpa using start
  | cons e rest ih =>
    have one := (start.observe installed e).congr (b := monAt installed (h ++ [e])) (by simp [monAt,monitor])
    simpa using ih one

/-- An observed fork has passed the monitor's sample guard for its active row,
including when the return value is negative. -/
private theorem sampledForkRequest {a : Monitor} {i : Nat} {q : Spec.Gate.Attempt} (act : a.active = some i)
    (rec : a.attempts[i]? = some q) (e : Edge) (args : Syscalls.RawArguments) (n : Int) :
    let b := RequestStep a q e ⟨pid1,57,args,some n⟩ n
    b.valid = true → ∃ j, b.active = some j ∧ Sampled j b := by
  dsimp only
  rw [requestStep_def]
  dsimp only [Id.run,pure,bind]
  split <;> try (intro h; contradiction)
  split <;> try (intro h; contradiction)
  split <;> try (intro h; contradiction)
  intro _
  have prior : Sampled i a := ⟨q,rec,started_of (by assumption : ¬ ((n == 0 || q.t.isNone || q.child.isSome) = true))⟩
  let update := fun (x : Spec.Gate.Attempt) => {x with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := n < 0}
  let b := ModifyAttempt a update
  have sample : Sampled i b := prior.modify _ (fun _ => id)
  have active : b.active = some i := (modifyAttempt_active a update).trans act
  have stay := LoopStay.feed_non_sent_step b (.forkResult (n > 0)) (by trivial)
  exact ⟨i,stay.active_stays i active,sample.feed _⟩

set_option maxHeartbeats 2500000 in
private theorem observedForkSample (m : Model) (a : Monitor) (e : Edge) {args n}
    (fork : e.call = some ⟨pid1,57,args,some n⟩) :
    (observe m a e).valid = true → ∃ j, (observe m a e).active = some j ∧ Sampled j (observe m a e) := by
  unfold observe
  dsimp only [Id.run,pure,bind]
  rw [fork]
  generalize output : forIn (m := Id) (e.events.filterMap m.vsock.output) a _ = b
  let reqs := (m.nsm.observe e).1
  by_cases queries : (!reqs.isEmpty) = true
  all_goals first | rw [ite_eq_left queries] | rw [ite_eq_right queries]
  all_goals
    generalize replies : forIn (m := Id) (m.nsm.observe e).2 _ _ = next
    clear replies output
    cases active : next.active with
    | none => simp
    | some i =>
      cases attempt : next.attempts[i]? with
      | none => simp [attempt]
      | some q =>
        cases next.session.phase <;> simp [attempt] <;> exact sampledForkRequest active attempt e args n

/-- A completed PID-1 fork within the active attempt's window would have left
that attempt sampled at every later prefix. -/
private theorem noForkAtIndex {h s w pre e i q k args n} (inv : Invariant installed h s w)
    (rec : (monAt installed h).attempts[i]? = some q) (active : (monAt installed h).active = some i)
    (inside : q.beginAt < k) (inPre : k < pre.length) (before : pre <+: h)
    (seen : h[k]? = some e) (fork : e.call = some ⟨pid1,57,args,some n⟩) : Sampled i (monAt installed pre) := by
  obtain ⟨rest,rfl⟩ := before
  have quiet := fun j (lt : j < (pre ++ rest).length) => send82Quiet_of_invariant inv j (Nat.le_of_lt lt)
  have open_ := (strictWindowInv_monAt installed (pre ++ rest) quiet).win.open_iff i q rec
  have birth := (attempt_birth_and_active installed _ inv.endpoint.monitor quiet rec).2.2.2
  have atK := (birth (k+1) (by omega) (by simp; omega) (fun f hit => by rw [open_.mpr active] at hit; cases hit)).1
  have where_ : pre[k]? = some e := (List.getElem?_append_left inPre).symm.trans seen
  have same : (pre ++ rest).take (k+1) = pre.take (k+1) := List.take_append_of_le_length (by omega)
  rw [same] at atK
  have valid := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory ProvableZdr.Gate.Proof.Launch.monAt_valid_take)
    inv.endpoint.monitor (k+1)
  rw [same] at valid
  have one := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory ProvableZdr.Gate.Proof.Launch.monAt_take_succ)
    installed pre where_
  rw [one] at valid atK
  obtain ⟨j,activeJ,sampled⟩ := observedForkSample installed _ e fork valid
  cases Option.some.inj (activeJ.symm.trans atK)
  have now : Sampled i (monAt installed (pre.take (k+1))) := sampled.congr (by rw [one])
  simpa using now.along (pre.drop (k+1))

/-- The preceding edges of this attempt contain no completed PID-1 fork,
including a failed fork followed by a retry. -/
theorem noEarlierFork_at_fork {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ i q, (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
      ∀ e ∈ attemptEdges (history h) q, ∀ args n, e.call ≠ some ⟨pid1,57,args,some n⟩ := by
  obtain ⟨pre,r,mid,origin,tail,_,cut,⟨front,push,body,split,on,ip,_,quiet⟩,seen,_,_,_,_,later⟩ :=
    preparedClockSample_at_pendingFork inv src pending nr
  have cutPush : h = front ++ push :: (body ++ r :: (mid ++ origin :: tail)) := by simp [cut,split]
  obtain ⟨⟨_,atPush⟩,facts,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs)
      inv src (preparationHistory_of_source inv src) cutPush
  obtain ⟨keys,i,starting,ready⟩ := (prepClockEntry_of_source atPush facts on ip).starting
  obtain ⟨v,archive⟩ := inv.prefix pre.length r (by simp [cut])
  have prior : Invariant installed pre r.before v := by simpa [cut] using archive
  obtain ⟨ss,arr,_⟩ := quietMonitor (split ▸ prior.endpoint.monitor) quiet
  rw [← split] at ss arr
  have phase := ss ▸ starting
  obtain ⟨_,act,old,oldAt,_,_,unsampled,_⟩ := monAt_starting_invariants prior.endpoint.monitor phase
  obtain ⟨saved,ans,decision,_,arg,_,empty,clock,ns⟩ := seen
  have shape : r = ⟨r.before,.reply ans,r.after,[]⟩ := by cases r; simp_all
  have observed : (Edge.mk r.before (.reply ans) r.after []).call =
      some ⟨pid1,228,Engine.syscallArguments saved.entry.context,some 0⟩ := shape ▸ clock
  have kept := ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite ProvableZdr.Gate.Proof.Launch.clock_observe_eq)
    (v := 0) prior (call := saved) observed arg ns phase act oldAt (ready old (arr ▸ oldAt))).2.1
  rw [← shape] at kept
  have suffix : h = (pre ++ [r]) ++ (mid ++ origin :: tail) := by simpa using cut
  obtain ⟨_,_,same⟩ := quietMonitor (suffix ▸ inv.endpoint.monitor) later
  have active : (monAt installed h).active = some i := suffix ▸ same.trans kept
  obtain ⟨q,rec⟩ := (Contracts.Attempt.monitor_inv installed (history h)).weak.active i active
  refine ⟨i,q,active,rec,?_⟩
  intro e member args n fork
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp member
  let k := q.beginAt + 1 + j
  change (((h.take _).drop (q.beginAt+1))[j]?) = some e at atJ
  rw [List.getElem?_drop] at atJ
  have mem : h[k]? = some e := by
    rw [List.getElem?_take] at atJ
    split at atJ
    · exact atJ
    · contradiction
  by_cases earlier : k < pre.length
  · obtain ⟨q',row,stamp⟩ := noForkAtIndex inv rec active (by dsimp [k]; omega) earlier ⟨_,cut.symm⟩ mem fork
    cases Option.some.inj (row.symm.trans oldAt)
    simp [unsampled] at stamp
  · rw [cut,List.getElem?_append_right (by omega)] at mem
    rcases List.mem_cons.mp (List.mem_of_getElem? mem) with atClock | other
    · rw [atClock,clock] at fork
      exact (by decide : (228 : Nat) ≠ 57) (congrArg Call.nr (Option.some.inj fork))
    · rw [(later e other).1] at fork; contradiction

end ProvableZdr.Gate.Proof.Pid1Prov

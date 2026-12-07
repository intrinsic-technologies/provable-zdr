import ProvableZdr.Gate.Proof.Sub.EmitCuts.WaitHistory

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.KillReads
open Spec Spec.Gate LinuxUser
open Contracts.Attempt Contracts.Reply

/-- Before wait4 records a status, neither the drain bit nor the recorded
output changes. Absent rows have the initial drain bit and output. -/
private def unread : Option Attempt → Option (Bool × ByteArray)
  | none => some (false, .empty)
  | some q => if q.waited.isSome then none else some (q.drained, q.output)

private structure Rows (a b : Monitor) : Prop where
  atIndex : ∀ i : Nat, unread b.attempts[i]? = none ∨ unread b.attempts[i]? = unread a.attempts[i]?

private theorem Rows.refl (a : Monitor) : Rows a a := ⟨fun _ => .inr rfl⟩

private theorem Rows.trans {a b c : Monitor} (h : Rows a b) (k : Rows b c) : Rows a c := by
  constructor
  intro i
  rcases k.atIndex i with waited | same
  · exact .inl waited
  · rw [same]; exact h.atIndex i

private theorem fields {a b : Monitor} (eq : b.attempts = a.attempts) : Rows a b :=
  ⟨fun _ => .inr (by rw [eq])⟩

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

private theorem push {a b : Monitor} {pos : Nat} (att : b.attempts = a.attempts.push {beginAt := pos}) :
    Rows a b := by
  constructor
  intro i
  right
  rw [att,Array.getElem?_push]
  split
  · subst i; rw [Array.getElem?_eq_none (by omega)]; rfl
  · rfl

private theorem modify {a : Monitor} {f : Attempt → Attempt}
    (keep : ∀ i q, a.active = some i → a.attempts[i]? = some q →
      unread (some (f q)) = none ∨ unread (some (f q)) = unread (some q)) : Rows a (ModifyAttempt a f) := by
  constructor
  intro i
  rw [modifyAttempt_get]
  split
  next active =>
    cases row : a.attempts[i]? with
    | none => exact .inr rfl
    | some q => exact keep i q active row
  · exact .inr rfl

private theorem feed (a : Monitor) (inp : Input) : Rows a (Feed a inp) := by
  rw [feed_def]
  dsimp only [Id.run,pure]
  repeat' split
  all_goals first | exact fields rfl | exact push rfl | skip
  all_goals
    constructor
    intro i
    dsimp only [pure]
    rw [modifyAttempt_get]
    split <;> cases row : a.attempts[i]? <;> exact .inr rfl

private theorem bytes (a : Monitor) (bs : ByteArray) : Rows a (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run,pure]
  repeat' split
  all_goals first | exact fields rfl | skip
  constructor
  intro i
  rw [modifyAttempt_get]
  split <;> cases row : a.attempts[i]? <;> exact .inr rfl

private theorem file (a : Monitor) (e c n) : Rows a (FileStep a e c n) := by
  rw [fileStep_def]
  dsimp only [Id.run,pure]
  repeat' split
  all_goals first | exact fields rfl | (apply Rows.trans _ (feed _ _); exact fields rfl)

set_option maxHeartbeats 1000000 in
private theorem request (a : Monitor) (q : Attempt) (e c n)
    (lookup : ∀ i, a.active = some i → a.attempts[i]? = some q) :
    Rows a (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run,pure]
  repeat' split
  all_goals first
    | exact fields rfl
    | (apply Rows.trans _ (feed _ _); exact fields rfl)
    | exact modify (fun _ _ _ _ => .inr rfl)
    | exact modify (fun _ _ _ _ => .inl rfl)
    | (apply Rows.trans _ (feed _ _); first | exact modify (fun _ _ _ _ => .inr rfl) | (apply Rows.trans _ (fields rfl); exact modify (fun _ _ _ _ => .inr rfl)))
    | (apply Rows.trans _ (feed _ _)
       constructor
       intro i
       dsimp only
       rw [modifyAttempt_get]
       split <;> cases row : a.attempts[i]? <;> exact .inr rfl)
    | skip
  all_goals
    first | apply modify | (apply Rows.trans _ (feed _ _); apply modify)
    intro i x act row
    cases Option.some.inj (row.symm.trans (lookup _ act))
    left
    simp_all [unread]

local macro "keepRows " h:ident : tactic => `(tactic| first
  | exact $h
  | exact Rows.trans $h (fields rfl)
  | exact Rows.trans $h (feed _ _)
  | (apply Rows.trans _ (feed _ _); exact Rows.trans $h (fields rfl))
  | exact Rows.trans $h (bytes _ _)
  | exact Rows.trans $h (file _ _ _ _)
  | (apply Rows.trans $h (request _ _ _ _ _ ?_); intro i hi; simp_all)
  | (apply Rows.trans _ (feed _ _); apply Rows.trans _ (fields rfl); exact Rows.trans $h (feed _ _))
  | (apply Rows.trans _ (feed _ _); apply Rows.trans _ (feed _ _); exact Rows.trans $h (fields rfl)))

private theorem observe_rows (m : Model) (a : Monitor) (e : Edge) : Rows a (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ (Rows.refl a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals keepRows hb
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' old
        exact old.trans (feed b' (.nsm raw))
      · intro b hb
        repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
        all_goals first | keepRows hb | (apply_assumption; done) | skip
        all_goals
          apply Rows.trans _ (feed _ _)
          exact (hb.trans (feed b .fatal)).trans (fields rfl)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.trans (fields rfl))
      · exact hJ _ _ hb

private theorem rows_between (h : List Edge) {k l : Nat} (lo : k ≤ l) (hi : l ≤ h.length) :
    Rows (monK h k) (monK h l) := by
  induction l with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact Rows.refl _
  | succ l ih =>
    by_cases eq : k = l+1
    · subst k; exact Rows.refl _
    · have atEdge := List.getElem?_eq_getElem (show l < h.length by omega)
      exact (ih (by omega) (by omega)).trans
        ((observe_rows installed _ _).trans (fields (monK_snoc atEdge).1))

/-- An attempt without a wait result still has the initial drain bit and output. -/
theorem unread_fields {h : List Edge} {i : Nat} {q : Attempt}
    (row : (monAt installed h).attempts[i]? = some q) (pending : q.waited = none) :
    q.drained = false ∧ q.output = .empty := by
  have r := (rows_between h (k := 0) (l := h.length) (by omega) (by omega)).atIndex i
  rw [monK_all,show (cutMon h).attempts[i]? = some q from row] at r
  have initial : (monK h 0).attempts[i]? = none := by simp [monK,cutMon,monitor]
  simpa [unread,initial,pending] using r

private theorem sink_fields {e r id bytes} (hit : sinkRead? r id e = some bytes) :
    ∃ c f, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧ e.callFile c = some f ∧
      f.target = .pipe id ∧ c.result = some (Int.ofNat bytes.size) := by
  unfold sinkRead? at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨c,call,_,test,f,file,_,opened,ret⟩ := hit
  simp only [guard] at test opened
  split at test <;> try contradiction
  split at opened <;> try contradiction
  rename_i yes
  have who := ‹(c.tid == pid1 && c.nr == 0 && c.args.arg3 != 0 && callFileId e c == some r) = true›
  simp only [Bool.and_eq_true,beq_iff_eq] at who yes
  refine ⟨c,f,call,who.1.1.1,who.1.1.2,file,?_,returned_count ret⟩
  have equal := yes.1
  cases target : f.target <;> rw [target] at equal <;> try contradiction
  exact congrArg OpenTarget.pipe (beq_iff_eq.mp (show (_ == id) = true from equal))

/-- Every successful pipe read in the active window requires a preceding wait.
In a row still eligible for kill, no edge in that window reads a sink. -/
theorem no_sink_read {h s w i q} (inv : Invariant installed h s w)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (pending : q.waited = none) {e : Edge} (mem : e ∈ attemptEdges (history h) q)
    (reader : OpenFileId) (sink : PipeId) : sinkRead? reader sink e = none := by
  cases read : sinkRead? reader sink e with
  | none => rfl
  | some bytes =>
    obtain ⟨c,f,call,who,nr,file,target,result⟩ := sink_fields read
    obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp mem
    have last := last_all h h.length
    rw [monK_all] at last
    have win := win_of_edge row (noEarlierNext_of row (.inr (Nat.le_of_eq (last i active).symm))) pos
    obtain ⟨act,existsRow⟩ := window_active win
    have earlier := Array.getElem?_eq_getElem existsRow
    have atEdge := (pos_of pos).2
    have waited := KfFields.SinkMonitor.observe_pipe_read act earlier call who nr file target result
      (Int.natCast_nonneg _) (valid_at atEdge inv.endpoint.monitor)
    have carry := (rows_between h (k := q.beginAt + 1 + j) (l := h.length) win.hi (by omega)).atIndex i
    rw [monK_all,show (cutMon h).attempts[i]? = some q from row,earlier] at carry
    simp [unread,pending,waited] at carry

end ProvableZdr.Gate.Proof.Sub.EmitCuts.KillReads

import ProvableZdr.Gate.Contracts.Reply.ObserveShape

/-! Draw provenance on one monitor edge: the session inputs of `observe` are
`observe_shape`'s, and any `.draw` among them is this edge's PID-1 getrandom
result. Every other feed in `observe`, `requestStep` and `fileStep` is not a draw. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Proof (installed)

/-- The draw an edge feeds the session: a PID-1 getrandom with a result. -/
def drawc (e : Edge) : Option ByteArray := do
  let c ← e.call
  guard (c.tid == pid1 && c.nr == 318)
  let _ ← c.result
  return (returnedBytes e c c.args.arg1).getD .empty

def NoDraw (i : Input) : Prop := ∀ b, i ≠ .draw b

/-- Every draw among the inputs is the edge's own. -/
def DrawOK (e : Edge) (ins : List Input) : Prop := ∀ b, Input.draw b ∈ ins → drawc e = some b

section EffectsD
open ProvableZdr.Gate.Contracts.Attempt (feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_session)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- At most one session input, which is neither a wire, an NSM reply nor a draw. -/
def Eff1D (b x : Monitor) : Prop :=
  x.session = b.session ∨
    ∃ input, (∀ raw, input ≠ .nsm raw) ∧ NoDraw input ∧ x.session = step b.session input

theorem feed_eff1D {b b' : Monitor} (s : b'.session = b.session) (input : Input)
    (n : ∀ raw, input ≠ .nsm raw) (d : NoDraw input) : Eff1D b (Feed b' input) := by
  obtain ⟨hs, _⟩ := feed_eff b' input
  rw [s] at hs
  exact .inr ⟨input, n, d, hs⟩

macro "eff1D_leaf" : tactic => `(tactic| first
  | exact .inl rfl
  | exact .inl (modifyAttempt_session _ _)
  | (apply feed_eff1D <;> (first | rfl | exact modifyAttempt_session _ _ | (simp [modifyAttempt_session]; done) | (intro _ h; cases h))))

theorem requestStep_effD (b : Monitor) (q : Attempt) (e : Edge) (c : Call) (n : Int) :
    Eff1D b (RequestStep b q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals eff1D_leaf

theorem fileStep_effD (b : Monitor) (e : Edge) (c : Call) (n : Int) : Eff1D b (FileStep b e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals eff1D_leaf

end EffectsD

section MainD
open ProvableZdr.Gate.Contracts.Attempt (inv_forIn modifyAttempt_session)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

/-- The edge's session effect with draw provenance. -/
def DoneD (a : Monitor) (e : Edge) (x : Monitor) : Prop :=
  ∃ ins, x.session = ins.foldl step a.session ∧ Shaped ins ∧ DrawOK e ins

private theorem drawOK_nsm {e : Edge} {ns : List Input} (nsm : ∀ i ∈ ns, ∃ raw, i = Input.nsm raw) :
    DrawOK e ns := by
  intro b mem
  obtain ⟨raw, h⟩ := nsm _ mem
  cases h

private theorem drawOK_snoc {e : Edge} {ns : List Input} {i : Input}
    (nsm : ∀ i ∈ ns, ∃ raw, i = Input.nsm raw) (d : ∀ b, i = .draw b → drawc e = some b) :
    DrawOK e (ns ++ [i]) := by
  intro b mem
  rcases List.mem_append.mp mem with m | m
  · exact drawOK_nsm nsm b m
  · exact d b (List.mem_singleton.mp m).symm

theorem done_of_eff1D {a e b x} (hb : PreCall a e b) (eff : Eff1D b x) : DoneD a e x := by
  obtain ⟨ns, nsm, _, sess, _⟩ := hb
  rcases eff with s | ⟨i, ni, di, s⟩
  · exact ⟨ns, s.trans sess, ⟨ns, [], by simp, nsm, .inl (by simp)⟩, drawOK_nsm nsm⟩
  · refine ⟨ns ++ [i], by rw [s, sess, List.foldl_append]; rfl, ⟨ns, [i], rfl, nsm, .inl (by simp)⟩,
      drawOK_snoc nsm (fun b h => (di b h).elim)⟩

theorem done_wireD {a e b b' bs} (hb : PreCall a e b) (s : b'.session = b.session) :
    DoneD a e (Feed b' (.wire bs)) := by
  obtain ⟨ns, nsm, _, sess, _⟩ := hb
  obtain ⟨fs, _⟩ := feed_eff b' (.wire bs)
  refine ⟨ns ++ [.wire bs], by rw [fs, s, sess, List.foldl_append]; rfl, ⟨ns, [.wire bs], rfl, nsm, .inl (by simp)⟩,
    drawOK_snoc nsm (fun b h => by cases h)⟩

theorem done_drawD {a e b b' bs} (hb : PreCall a e b) (s : b'.session = b.session)
    (hd : drawc e = some bs) : DoneD a e (Feed b' (.draw bs)) := by
  obtain ⟨ns, nsm, _, sess, _⟩ := hb
  obtain ⟨fs, _⟩ := feed_eff b' (.draw bs)
  refine ⟨ns ++ [.draw bs], by rw [fs, s, sess, List.foldl_append]; rfl, ⟨ns, [.draw bs], rfl, nsm, .inl (by simp)⟩,
    drawOK_snoc nsm (fun b h => by cases h; exact hd)⟩

theorem done_fatalD {a e b i} {y next : Monitor} (hb : PreCall a e b) (hy : y.session = step b.session .fatal)
    (s : next.session = y.session) (di : NoDraw i) : DoneD a e (Feed next i) := by
  obtain ⟨ns, nsm, _, sess, _⟩ := hb
  obtain ⟨fs, _⟩ := feed_eff next i
  have list : ns ++ [Input.fatal, i] = (ns ++ [Input.fatal]) ++ [i] := by simp
  refine ⟨ns ++ [Input.fatal, i], ?_, ⟨ns, [Input.fatal, i], rfl, nsm, .inr ⟨i, rfl⟩⟩, ?_⟩
  · rw [fs, s, hy, sess, list]; simp [List.foldl_append]
  · intro b mem
    rcases List.mem_append.mp mem with m | m
    · exact drawOK_nsm nsm b m
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at m
      rcases m with h | h
      · cases h
      · exact (di b h.symm).elim

theorem drawc_of {e : Edge} {c : Call} {n : Int} (hc : e.call = some c) (ht : ¬(c.tid != pid1) = true)
    (hn : (c.nr == 318) = true) (hr : c.result = some n) :
    drawc e = some ((returnedBytes e c c.args.arg1).getD .empty) := by
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at ht
  simp only [beq_iff_eq] at hn
  simp [drawc, hc, ht, hn, hr, guard]

set_option maxHeartbeats 1600000 in
theorem observe_draw_shape (a : Monitor) (e : Edge) :
    ∃ ins, (observe installed a e).session = ins.foldl step a.session ∧ Shaped ins ∧ DrawOK e ins := by
  suffices fin : DoneD a e (observe installed a e) from fin
  have pre0 : PreCall a e a := ⟨[], by simp, (fun _ m => nomatch m), rfl, (fun j lo hi => absurd hi (by omega))⟩
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := PreCall a e) _ _ _ _ pre0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.keep rfl rfl
      | exact hb.keep (acceptBytes_keep b _).1 (acceptBytes_keep b _).2
  · intro b hb
    inv_have_step
    split
    gen_jp_step (PreCall a e)
    · intro r b hb
      refine gen_bind_forIn_mem (Q := PreCall a e) _ _ _ _ hb ?_ ?_
      · intro raw mem b' hb'
        exact hb'.nsm raw (by rw [‹installed.nsm.observe e = _›]; exact mem)
      · intro b hb
        repeat' (first
          | gen_jp_step (PreCall a e)
          | gen_jp0_step True
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (with_reducible apply done_drawD
             case hb => assumption
             case s => rfl
             case hd => (apply drawc_of <;> assumption))
          | (apply done_of_eff1D
             case hb => assumption
             case eff => eff1D_leaf)
          | (apply done_of_eff1D
             case hb => assumption
             case eff => exact requestStep_effD _ _ _ _ _)
          | (apply done_of_eff1D
             case hb => assumption
             case eff => exact fileStep_effD _ _ _ _)
          | (apply done_fatalD
             case hb => assumption
             case hy => exact (feed_eff _ _).1
             case s => rfl
             case di => (intro _ h; cases h))
          | (apply done_wireD
             case hb => assumption
             case s => rfl)
          | exact (‹∀ r : PUnit, True → DoneD a e _› _ trivial)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.keep rfl rfl)
      · exact hJ _ _ hb

end MainD

end ProvableZdr.Gate.Contracts.Reply

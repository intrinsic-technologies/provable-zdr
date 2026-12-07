import ProvableZdr.Gate.Contracts.Reply.ParserSocket
import ProvableZdr.Gate.Contracts.Reply.EdgeCut
import ProvableZdr.Gate.Contracts.Wire.Sources

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

private theorem channel_append (base extra : List (Option Tid × SocketOp)) :
    ∃ bytes, (channels (base ++ extra)).session = (channels base).session ++ bytes := by
  induction extra generalizing base with
  | nil => exact ⟨.empty,by simp⟩
  | cons z tail ih =>
    obtain ⟨suffix,rest⟩ := ih (base ++ [z])
    suffices one : ∃ piece, (channels (base ++ [z])).session = (channels base).session ++ piece by
      obtain ⟨piece,copy⟩ := one
      exact ⟨piece ++ suffix,by simpa only [List.append_assoc,List.singleton_append,copy,ByteArray.append_assoc] using rest⟩
    unfold channels
    rw [List.foldl_append]
    obtain ⟨who,op⟩ := z
    generalize List.foldl _ _ base = st
    cases op <;> simp only [List.foldl_cons,List.foldl_nil]
    all_goals repeat' split
    all_goals first | exact ⟨_,rfl⟩ | exact ⟨.empty,by simp⟩

/-- The session stream grows by appending bytes for every channel history. -/
theorem raw_of_prefix {m : Model} {a b : List Edge} (isPrefix : a <+: b) :
    ∃ bytes, rawAt m b = rawAt m a ++ bytes := by
  obtain ⟨extra,rfl⟩ := isPrefix
  simpa only [rawAt,vsockOut,history,List.flatMap_append] using channel_append
    (vsockOut m.vsock (history a)) (vsockOut m.vsock (history extra))

theorem raw_size_of_prefix {m : Model} {a b : List Edge} (isPrefix : a <+: b) :
    (rawAt m a).size ≤ (rawAt m b).size := by
  obtain ⟨bytes,more⟩ := raw_of_prefix (m := m) isPrefix
  rw [more,ByteArray.size_append]
  omega

theorem frames_of_prefix {m : Model} {a b : List Edge} (isPrefix : a <+: b) :
    framesAt m a <+: framesAt m b := by
  obtain ⟨bytes,more⟩ := raw_of_prefix (m := m) isPrefix
  change records (rawAt m a) <+: records (rawAt m b)
  rw [more]
  exact Wire.records_prefix _ _

/-- The unique transmitting edge that first crosses a wire offset determines
the entire earlier history, including all peer decisions. -/
private theorem crossing_history {m : Model} {n : Nat} {h a b : List Edge} {x y : Edge} {xs ys : List Edge}
    (left : h = a ++ x :: xs) (right : h = b ++ y :: ys)
    (beforeL : (rawAt m a).size ≤ n) (afterL : n < (rawAt m (a ++ [x])).size)
    (beforeR : (rawAt m b).size ≤ n) (afterR : n < (rawAt m (b ++ [y])).size) : a = b := by
  have bound {p q : List Edge} {e k : Edge} {rest tail}
      (first : h = p ++ e :: rest) (second : h = q ++ k :: tail)
      (hi : n < (rawAt m (p ++ [e])).size) (lo : (rawAt m q).size ≤ n) : q.length ≤ p.length := by
    apply Nat.le_of_not_gt
    intro less
    have leftTake : h.take (p.length+1) = p ++ [e] := by simp [first,List.take_append,List.take_of_length_le (Nat.le_succ p.length)]
    have rightTake : h.take q.length = q := by simp [second]
    have le := raw_size_of_prefix (m := m) (List.take_prefix_take_left (l := h) less)
    rw [leftTake,rightTake] at le
    omega
  have len := Nat.le_antisymm (bound right left afterR beforeL) (bound left right afterL beforeR)
  calc
    a = h.take a.length := by simp [left]
    _ = h.take b.length := by rw [len]
    _ = b := by simp [right]

/-- At a given joint history, independently constructed endpoint cursors
reserve the same frame. The parser fixes its starting offset and the monitor
at its first transmitted byte fixes its identity. -/
theorem tail_unique {m h a b} (one : TailSource m h a) (two : TailSource m h b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some f => exact ((Nat.ne_of_lt two.1) one.symm).elim
  | some f =>
    cases b with
    | none => exact ((Nat.ne_of_lt one.1) two.symm).elim
    | some g =>
      obtain ⟨_,a,x,xs,next,left,beforeL,afterL,phase⟩ := one
      obtain ⟨_,b,y,ys,more,right,beforeR,afterR,phase'⟩ := two
      cases crossing_history left right beforeL afterL beforeR afterR
      exact congrArg some (Phase.sending.inj (phase.symm.trans phase')).1

theorem same_plan {m h s t w v} (one : Endpoint m h s w) (two : Endpoint m h t v) :
    planned m h w = planned m h v := by
  exact congrArg (fun tail : Option Frame => framesAt m h ++ tail.toList) (tail_unique one.tail two.tail)

/-- A new item in the reservation list requires an actual parent socket
event. Equal byte streams preserve both the parser and the reserved tail. -/
theorem actor_of_new_plan {m h e w v f} (old : Endpoint m h e.before w)
    (next : Endpoint m (h ++ [e]) e.after v) (fresh : f ∉ planned m h w)
    (present : f ∈ planned m (h ++ [e]) v) : e.actor = some pid1 := by
  apply actor_of_raw_change (m := m) (h := h)
  intro same
  have frames := congrArg records same
  change framesAt m (h ++ [e]) = framesAt m h at frames
  have keep := tail_unique (tailSource_quiet old.tail frames same) next.tail
  exact fresh (by simpa only [planned,frames,←keep] using present)

/-- The release case that appends this frame owns the sending site. -/
def NewPlanWriter (f : Frame) : Prop := ∀ {h : List Edge} {e : Edge} {w v}, Invariant installed h e.before w →
      Engine.step P e.before e.decision = .next e.after e.events →
      Endpoint installed (h ++ [e]) e.after v → e.actor = some pid1 →
      f ∉ planned installed h w → f ∈ planned installed (h ++ [e]) v → (siteAt h e.before).writes

/-- Within a segment whose release sites cannot reserve a REP, a frame
present at the end was already in the plan at the beginning. -/
theorem planned_before_segment {f : Frame}
    (reserve : NewPlanWriter f)
    {pre segment s t w v} (path : CallSetup.DispatcherPath s segment t)
    (inv : Invariant installed (pre ++ segment) t v) (start : Invariant installed pre s w)
    (quiet : ∀ a e b, segment = a ++ e :: b → ¬ (siteAt (pre ++ a) e.before).writes)
    (member : f ∈ planned installed (pre ++ segment) v) : f ∈ planned installed pre w := by
  induction path generalizing pre w with
  | @nil k =>
    have last : Endpoint installed pre k v := by simpa using inv.endpoint
    rw [same_plan start.endpoint last]
    simpa using member
  | @cons s d u es tail t step _ path ih =>
    let e : Edge := ⟨s,d,u,es⟩
    have split : pre ++ e :: tail = (pre ++ [e]) ++ tail := by simp
    obtain ⟨next,after⟩ := after_edge inv (show pre ++ e :: tail = pre ++ e :: tail from rfl)
    have right := ih (pre := pre ++ [e]) (split ▸ inv) after (fun a x b cut => by
      have silent := quiet (e :: a) x b (by simp [e,cut])
      simpa only [List.append_assoc,List.singleton_append] using silent) (split ▸ member)
    apply Classical.byContradiction
    intro fresh
    have actor := actor_of_new_plan start.endpoint after.endpoint fresh right
    exact quiet [] e tail rfl (by simpa using reserve start step after.endpoint actor fresh right)

end ProvableZdr.Gate.Contracts.Reply

import ProvableZdr.Gate.Contracts.Reply.Observation
import ProvableZdr.Gate.Contracts.Wire.Pending
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (modifyAttempt_def modifyAttempt_get feed_def)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

/-- The attempt at the original index holds every byte of the transmitted frame. -/
def FullRecord (i : Nat) (f : Frame) (qs : Array Spec.Gate.Attempt) : Prop :=
  ∃ q, qs[i]? = some q ∧ q.emittedReply = some (f,f.encode)

private abbrev Retained (i : Nat) (f : Frame) (a : Monitor) :=
  a.valid = true → FullRecord i f a.attempts

private theorem modify_valid (a : Monitor) (g : Spec.Gate.Attempt → Spec.Gate.Attempt) :
    (ModifyAttempt a g).valid = a.valid := by rw [modifyAttempt_def]; split <;> rfl

private theorem full_modify {a : Monitor} {i f} (g : Spec.Gate.Attempt → Spec.Gate.Attempt)
    (keep : ∀ q, (g q).emittedReply = q.emittedReply) (record : FullRecord i f a.attempts) :
    FullRecord i f (ModifyAttempt a g).attempts := by
  obtain ⟨q,atIndex,full⟩ := record
  unfold FullRecord
  rw [modifyAttempt_get, atIndex]
  split
  · exact ⟨g q,rfl,(keep q).trans full⟩
  · exact ⟨q,rfl,full⟩

private theorem full_push {qs : Array Spec.Gate.Attempt} {i f} (record : FullRecord i f qs) (q') :
    FullRecord i f (qs.push q') := by
  obtain ⟨q,atIndex,full⟩ := record
  exact ⟨q, by rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp atIndex).1), atIndex], full⟩

set_option maxHeartbeats 800000 in
private theorem retained_feed {a i f} (h : Retained i f a) (input : Input) : Retained i f (Feed a input) := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals intro ok
  all_goals dsimp only [pure] at ok ⊢
  all_goals try simp only [modify_valid] at ok
  all_goals first
    | contradiction
    | exact h ok
    | exact full_push (h ok) _
    | (refine full_modify _ (fun _ => rfl) ?_; exact h ok)

private theorem retained_change {a : Monitor} {i f} (h : Retained i f a)
    (q : Spec.Gate.Attempt) (frame : Frame) (bs : ByteArray)
    (found : a.active.bind (a.attempts[·]?) = some q) (nonempty : bs.isEmpty = false)
    (size : ((q.emittedReply.map Prod.snd).getD .empty).size = a.sentBytes)
    (same : q.emittedReply.any (fun prev => prev.1 != frame) = false) :
    let stop := a.sentBytes + bs.size
    let b := {a with valid := a.valid && stop ≤ frame.encode.size && bs == frame.encode.extract a.sentBytes stop, sentBytes := stop}
    Retained i f (ModifyAttempt b fun x => {x with emittedReply := some (frame, (q.emittedReply.map Prod.snd).getD .empty ++ bs)}) := by
  intro stop b valid
  rw [modify_valid] at valid
  change ((_ && _) && _) = true at valid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨old,pos,full⟩ := h valid.1.1
  by_cases active : a.active = some i
  · have eq : old = q := Option.some.inj ((show a.active.bind (a.attempts[·]?) = some old by simp [active,pos]).symm.trans found)
    subst q
    have equal : f = frame := by
      rw [full] at same
      obtain ⟨t,body⟩ := f
      obtain ⟨u,bytes⟩ := frame
      change (!(t == u && body == bytes)) = false at same
      simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨rfl,rfl⟩ := same
      rfl
    have len : f.encode.size = a.sentBytes := by simpa [full] using size
    have nz : bs.size ≠ 0 := fun zero => by
      change (bs.size == 0) = false at nonempty
      simp [zero] at nonempty
    have bound : a.sentBytes + bs.size ≤ f.encode.size := equal ▸ valid.1.2
    omega
  · refine ⟨old,?_,full⟩
    rw [modifyAttempt_get, ite_eq_right (show b.active ≠ some i from active)]
    exact pos

private theorem retained_accept {a i f} (h : Retained i f a) (bs : ByteArray) : Retained i f (acceptBytes a bs) := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | (apply retained_change h <;> first | assumption | (simp_all [Bool.or_eq_true]; done))
    | (intro ok; change false = true at ok; cases ok)
    | (intro ok; change (_ && _ && _) = true at ok
       rw [Bool.and_eq_true, Bool.and_eq_true] at ok
       exact h ok.1.1)

private theorem fullRule (i : Nat) (f : Frame) : ObserverRule (Retained i f) where
  keep := fun h same valid ok => same ▸ h (valid ok)
  invalid := fun bad ok => by simp [bad] at ok
  modifyOther := fun h g keep ok => full_modify g keep (h ((modify_valid _ _).symm ▸ ok))
  feed := retained_feed
  accept := retained_accept

/-- A full record present after the transport events survives the remaining
observations on the same valid edge. -/
theorem full_after_packets {m h e i f} (valid : (Proof.monAt m (h ++ [e])).valid = true)
    (record : FullRecord i f (packets m (Proof.monAt m h) e).attempts) :
    FullRecord i f (Proof.monAt m (h ++ [e])).attempts := by
  have keep := (fullRule i f).after_packets (model := m) (a := Proof.monAt m h) (e := e) (fun _ => record)
  simp only [Proof.monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] at valid ⊢
  exact keep valid

private theorem invalidRule : ObserverRule (fun a => a.valid = false) where
  keep := by
    intro a b bad _ valid
    cases hb : b.valid with
    | false => rfl
    | true => simpa [bad] using valid hb
  invalid := id
  modifyOther := fun h g _ => (modify_valid _ g).trans h
  feed := by
    intro a bad input
    rw [feed_def]
    dsimp only [Id.run]
    repeat' split
    all_goals simp_all [pure,modify_valid]
  accept := by
    intro a bad bs
    unfold acceptBytes
    dsimp only [Id.run]
    repeat' split
    all_goals simp_all [pure,modify_valid]

theorem valid_before_accept {a bs} (valid : (acceptBytes a bs).valid = true) : a.valid = true := by
  cases ok : a.valid with
  | true => rfl
  | false => exact Bool.noConfusion ((invalidRule.accept ok bs).symm.trans valid)

theorem valid_before_packets {m h e} (valid : (Proof.monAt m (h ++ [e])).valid = true) :
    (packets m (Proof.monAt m h) e).valid = true := by
  simp only [Proof.monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] at valid
  cases ok : (packets m (Proof.monAt m h) e).valid with
  | true => rfl
  | false =>
    have bad := invalidRule.after_packets ok
    exact Bool.noConfusion (bad.symm.trans valid)

theorem valid_prefix {m pre suffix} (valid : (Proof.monAt m (pre ++ suffix)).valid = true) :
    (Proof.monAt m pre).valid = true := by
  cases ok : (Proof.monAt m pre).valid with
  | true => rfl
  | false =>
    have bad := invalidRule.fold ok m suffix
    simp only [Proof.monAt,monitor,List.foldl_append] at valid
    exact Bool.noConfusion (bad.symm.trans valid)

theorem accepted_slice {a : Monitor} {f next bs}
    (phase : a.session.phase = .sending f next) (ok : (acceptBytes a bs).valid = true) :
    a.sentBytes + bs.size ≤ f.encode.size ∧ bs = f.encode.extract a.sentBytes (a.sentBytes + bs.size) := by
  unfold acceptBytes at ok
  simp only [phase,Id.run] at ok
  repeat' split at ok
  all_goals simp only [pure,modify_valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  all_goals first | contradiction | exact ⟨ok.1.2,ok.2⟩

/-- Completion belongs to the same attempt in every valid extension, including
a delayed syscall return, cleanup and subsequently accepted requests. -/
theorem full_record_suffix (model : Model) (before suffix : List Edge) {i f}
    (record : FullRecord i f (monitor model ⟨before,none⟩).attempts)
    (valid : (monitor model ⟨before ++ suffix,none⟩).valid = true) :
    FullRecord i f (monitor model ⟨before ++ suffix,none⟩).attempts := by
  unfold monitor at valid ⊢
  rw [List.foldl_append] at valid ⊢
  exact (fullRule i f).fold (fun _ => record) model suffix valid

/-- Pick the first edge whose post-state parser contains this frame. A later
repeated value would still retain the index chosen here. -/
private theorem first_parsed (m : Model) {f : Frame} (es : List Edge)
    (found : f ∈ sessionFrames m.vsock ⟨es,none⟩) :
    ∃ pre e post, es = pre ++ e :: post ∧ f ∉ sessionFrames m.vsock ⟨pre,none⟩ ∧
      f ∈ sessionFrames m.vsock ⟨pre ++ [e],none⟩ := by
  rw [← List.reverse_reverse es] at found ⊢
  generalize es.reverse = xs at found ⊢
  induction xs with
  | nil => simp [sessionFrames,vsockOut,channels,records,records.go] at found
  | cons e xs ih =>
    simp only [List.reverse_cons] at found ⊢
    by_cases old : f ∈ sessionFrames m.vsock ⟨xs.reverse,none⟩
    · obtain ⟨pre,first,post,split,absent,present⟩ := ih old
      exact ⟨pre,first,post ++ [e],by simp [split],absent,present⟩
    · exact ⟨xs.reverse,e,[],rfl,old,found⟩

/-- Only the write that crosses the parser boundary needs an actual packet
witness. All later decisions preserve the completed record at that index. -/
theorem complete_of_boundary {m : Model} {tr : Trace} {f : Frame}
    (valid : (monitor m tr).valid = true) (found : f ∈ sessionFrames m.vsock tr)
    (boundary : ∀ pre e post, tr.edges = pre ++ e :: post →
      f ∉ sessionFrames m.vsock ⟨pre,none⟩ → f ∈ sessionFrames m.vsock ⟨pre ++ [e],none⟩ →
      ∃ i, FullRecord i f (monitor m ⟨pre ++ [e],none⟩).attempts) :
    ∃ i, FullRecord i f (monitor m tr).attempts := by
  obtain ⟨pre,e,post,split,absent,present⟩ := first_parsed m tr.edges found
  obtain ⟨i,record⟩ := boundary pre e post split absent present
  have eq : tr.edges = (pre ++ [e]) ++ post := by simp [split]
  change (monitor m ⟨tr.edges,none⟩).valid = true at valid
  change ∃ i, FullRecord i f (monitor m ⟨tr.edges,none⟩).attempts
  rw [eq] at valid ⊢
  exact ⟨i,full_record_suffix m _ _ record valid⟩

end ProvableZdr.Gate.Contracts.Reply

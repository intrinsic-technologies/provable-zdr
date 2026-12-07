import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Observe
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Seal
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketClose
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeRows
import ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame

/-! The reply plaintext: the monitor along the collection.

From the deadline kill to the end of the output the session is in `.collecting`, and the monitor
records the child's wait status, the exec-status byte and the output in the active attempt. This
file has the three monitor facts the walk along PID 1's code needs, none of which assumes
validity:

* `unread_monAt`: before an attempt's child is collected, the attempt has neither a marker nor
  output. So the bytes the monitor records are exactly those of the reads after the `wait4`.
* `Coll.peer`: an edge that reports no call of PID 1 keeps a collecting session and its attempts.
* `step_engine`, `sealRep_collecting`: the input that ends the collection makes the session wait
  to send the seal of the frame of what was collected, and that seal exists.

This file does not import the "kept since" engine. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Gate.Contracts.Reply (gen_bind_forIn cutMon monInv_all cls)
open ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame (accept_shape feed_att Same)
open ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch (Active Outcome monAt_snoc feed_active)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

/-! ### Nothing is read before the child is collected -/

/-- Before its child is collected an attempt has neither a marker nor output. -/
def Unread (q : Attempt) : Prop := q.waited = none → q.marker = none ∧ q.output = ByteArray.empty

/-- Every attempt of the monitor is unread until collected. -/
structure AllUnread (a : Monitor) : Prop where
  all : ∀ (j : Nat) (q : Attempt), a.attempts[j]? = some q → Unread q

theorem AllUnread.congr {a b : Monitor} (h : AllUnread a) (att : b.attempts = a.attempts) : AllUnread b := by
  refine ⟨fun j q found => ?_⟩
  rw [att] at found
  exact h.all j q found

theorem AllUnread.same {a b : Monitor} (h : AllUnread a)
    (att : ∀ (j : Nat) (q' : Attempt), b.attempts[j]? = some q' → ∃ q, a.attempts[j]? = some q ∧ Same q q') :
    AllUnread b := by
  refine ⟨fun j q' found w => ?_⟩
  obtain ⟨q, was, same⟩ := att j q' found
  rw [same.waited] at w
  rw [same.marker, same.output]
  exact h.all j q was w

theorem AllUnread.accept {a : Monitor} (h : AllUnread a) (bs : ByteArray) : AllUnread (acceptBytes a bs) :=
  h.same (accept_shape a bs).2.2

theorem AllUnread.feed {a : Monitor} (h : AllUnread a) (input : Input) : AllUnread (Feed a input) := by
  rcases feed_att a input with ⟨keys, _, _, pushed⟩ | ⟨_, kept⟩
  · refine ⟨fun j q found => ?_⟩
    rw [pushed, Array.getElem?_push] at found
    split at found
    · cases found
      intro _
      exact ⟨rfl, rfl⟩
    · exact h.all j q found
  · exact h.same fun j q' found => (kept j q' found).imp fun q x => ⟨x.1, x.2.1⟩

theorem AllUnread.modify {a : Monitor} (h : AllUnread a) (f : Attempt → Attempt)
    (ok : ∀ (i : Nat) (q : Attempt), a.active = some i → a.attempts[i]? = some q → Unread (f q)) :
    AllUnread (ModifyAttempt a f) := by
  refine ⟨fun j q found => ?_⟩
  rw [modifyAttempt_get] at found
  split at found
  · rename_i act
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ok j old act was
  · exact h.all j q found

theorem AllUnread.feed_terminal {b : Monitor} (h : AllUnread b) (input : Input) :
    AllUnread (Feed {b with terminalKill := true} input) :=
  AllUnread.feed (AllUnread.congr (b := {b with terminalKill := true}) h rfl) input

set_option maxHeartbeats 4000000 in
theorem AllUnread.requestStep {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} {i : Nat}
    (h : AllUnread a) (act : a.active = some i) (found : a.attempts[i]? = some q) :
    AllUnread (RequestStep a q e c n) := by
  have keep : ∀ (f : Attempt → Attempt), (∀ x, Unread x → x = q → Unread (f x)) →
      AllUnread (ModifyAttempt a f) := by
    intro f ok
    refine h.modify f fun i' q' act' found' => ok q' (h.all i' q' found') ?_
    obtain rfl := Option.some.inj (act.symm.trans act')
    exact Option.some.inj (found'.symm.trans found)
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try dsimp only [pure])
  all_goals first
    | exact h
    | exact h.congr rfl
    | exact h.feed _
    | exact keep _ (fun x u _ => u)
    | (refine AllUnread.feed (keep _ ?_) _; exact fun x u _ => u)
    | (refine AllUnread.feed_terminal (keep _ ?_) _; exact fun x u _ => u)
    | exact keep _ (fun x _ _ w => Option.noConfusion w)
    | exact keep _ (fun x _ same w => by subst same; simp_all)
    | skip
  all_goals fail "leaf"

theorem AllUnread.fileStep {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : AllUnread a) :
    AllUnread (FileStep a e c n) := by
  rw [fileStep_def]
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl
    | exact h.feed _
    | (refine AllUnread.feed (AllUnread.congr h ?_) _; rfl)
    | skip
  all_goals fail "leaf"

set_option maxHeartbeats 4000000 in
/-- One edge keeps every attempt unread until collected. -/
theorem observe_unread {model : Model} {a : Monitor} {e : Edge} (h : AllUnread a) :
    AllUnread (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := AllUnread) _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.congr rfl
      | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    gen_jp_step AllUnread
    · intro x b hb
      refine gen_bind_forIn (Q := AllUnread) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        change AllUnread (Feed b' (.nsm raw))
        exact hb'.feed _
      · intro b hb
        repeat' (first
          | gen_jp_step AllUnread
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact hb.congr rfl
          | exact hb.feed _
          | exact hb.fileStep
          | exact hb.requestStep ‹_› ‹_›
          | (refine AllUnread.feed (AllUnread.congr hb ?_) _; rfl)
          | (refine AllUnread.feed (AllUnread.congr (AllUnread.feed hb .fatal) ?_) _; rfl)
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr rfl)
      · exact hJ _ _ hb

theorem unread_along : ∀ (rest h1 : List Edge), AllUnread (monAt Proof.installed h1) →
    AllUnread (monAt Proof.installed (h1 ++ rest))
  | [], h1, u => by simpa using u
  | x :: rest, h1, u => by
    have one : AllUnread (monAt Proof.installed (h1 ++ [x])) := by
      rw [monAt_snoc]
      exact (observe_unread u).congr rfl
    simpa using unread_along rest (h1 ++ [x]) one

/-- After any history, an attempt whose child is not collected has neither a marker nor output. -/
theorem unread_monAt (h : List Edge) : AllUnread (monAt Proof.installed h) := by
  have base : AllUnread (monAt Proof.installed []) := by
    refine ⟨fun j q found => ?_⟩
    simp [monAt, monitor] at found
  simpa using unread_along h [] base

/-! ### A collecting session on an edge without a call of PID 1 -/

variable {keys : Keys} {j r t : Nat}

/-- The inputs that leave a collecting session where it is. -/
def Calm : Input → Prop
  | .engine .. | .eof | .fatal | .clockError | .waitError => False
  | _ => True

theorem step_collecting {s : Session} {input : Input} (h : s.phase = .collecting keys j r)
    (st : Calm input) : (step s input).phase = .collecting keys j r := by
  have adv : (Advance s input).phase = .collecting keys j r := by
    rw [advance_def, h]
    cases input
    all_goals first
      | exact st.elim
      | exact h
      | (dsimp only; first | done | exact h)
  rw [step_eq_advance s input (by rw [adv, reading_def])]
  exact adv

/-- The monitor `b`, part-way through an edge that began at `a`: the session collects, attempt
`t` is active and no attempt has changed. -/
structure Mid (keys : Keys) (j r t : Nat) (a b : Monitor) : Prop where
  attempts : b.attempts = a.attempts
  active : b.active = some t
  phase : b.session.phase = .collecting keys j r

theorem Mid.congr {a b x : Monitor} (hb : Mid keys j r t a b) (att : x.attempts = b.attempts)
    (act : x.active = b.active) (ses : x.session = b.session) : Mid keys j r t a x :=
  ⟨att.trans hb.attempts, act.trans hb.active, by rw [ses]; exact hb.phase⟩

theorem Mid.accept {a b : Monitor} (hb : Mid keys j r t a b) (bs : ByteArray) :
    Mid keys j r t a (acceptBytes b bs) := by
  have ph := hb.phase
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run, ph]
  exact hb.congr rfl rfl rfl

theorem Mid.nsm {a b : Monitor} (hb : Mid keys j r t a b) (raw : ByteArray) :
    Mid keys j r t a (Feed b (.nsm raw)) := by
  rw [feed_active hb.active (by intro complete sent; cases sent)]
  exact ⟨hb.attempts, hb.active, step_collecting hb.phase trivial⟩

set_option maxHeartbeats 4000000 in
/-- One edge that reports no call of PID 1, from a collecting session with an active attempt. -/
theorem observe_collecting {model : Model} {a : Monitor} {e : Edge} (act : a.active = some t)
    (ph : a.session.phase = .collecting keys j r) (peer : ∀ c, e.call = some c → c.tid ≠ pid1) :
    Mid keys j r t a (observe model a e) := by
  have h : Mid keys j r t a a := ⟨rfl, act, ph⟩
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := Mid keys j r t a) _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.congr rfl rfl rfl
      | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    gen_jp_step (Mid keys j r t a)
    · intro x b hb
      refine gen_bind_forIn (Q := Mid keys j r t a) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        change Mid keys j r t a (Feed b' (.nsm raw))
        exact hb'.nsm raw
      · intro b hb
        repeat' (first
          | gen_jp_step (Mid keys j r t a)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact hb.congr rfl rfl rfl
          | (exfalso; exact peer _ ‹_› (by simpa using ‹¬(_ != pid1) = true›))
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr rfl rfl rfl)
      · exact hJ _ _ hb

/-- The collection as the monitor has it after `h`: the session collects for the reply `j` and
`q` is the active attempt, at index `t`. -/
structure Coll (h : List Edge) (keys : Keys) (j r t : Nat) (q : Attempt) : Prop where
  phase : (monAt Proof.installed h).session.phase = .collecting keys j r
  active : Active h t q

/-- An edge that reports no call of PID 1 keeps the collection. -/
theorem Coll.peer {h : List Edge} {e : Edge} {q : Attempt} (coll : Coll h keys j r t q)
    (peer : ∀ c, e.call = some c → c.tid ≠ pid1) : Coll (h ++ [e]) keys j r t q := by
  have mid := observe_collecting (model := Proof.installed) (e := e) coll.active.1 coll.phase peer
  refine ⟨?_, ?_, ?_⟩
  · rw [monAt_snoc]
    exact mid.phase
  · rw [monAt_snoc]
    exact mid.active
  · rw [monAt_snoc]
    change (observe Proof.installed (monAt Proof.installed h) e).attempts[t]? = some q
    rw [mid.attempts]
    exact coll.active.2

/-- The active attempt after an accepted call. -/
theorem active_after {h : List Edge} {e : Edge} {i : Nat} {q : Attempt} {f : Attempt → Attempt}
    {input : Option Input} {kill : Bool} (o : Outcome h e i f input kill) (act : Active h i q) :
    Active (h ++ [e]) i (f q) := by
  refine ⟨o.active.trans act.1, ?_⟩
  rw [o.attempts, Array.getElem?_modify]
  simp [act.2]

/-! ### The end of the collection -/

variable {f : Frame}

/-- The engine's result makes a collecting session wait to send the seal of its frame. -/
theorem step_engine {s : Session} {st : UInt32} {mk : Option UInt8} {out : ByteArray}
    (ph : s.phase = .collecting keys j r)
    (sealed : sealRep keys j (frameOf (observedEnding st mk) out) = some f) :
    (step s (.engine st mk out)).phase = .waitingToReply keys j r f := by
  have adv : (Advance s (.engine st mk out)).phase = .waitingToReply keys j r f := by
    rw [advance_def, ph]
    dsimp only
    rw [sealBeforeSleep_def, sealed]
    simp [emit_def]
  rw [step_eq_advance s _ (by rw [adv, reading_def])]
  exact adv

/-- Every reply record fills a whole frame. -/
theorem frameOf_size (ending : Ending) (out : ByteArray) : (frameOf ending out).size = frameSize := by
  have zs : ∀ n, (zeros n).size = n := fun n => by simp [zeros, ByteArray.size]
  have u : "ZR3".toUTF8.size = 3 := by decide
  simp only [frameOf, ByteArray.size_append, ByteArray.size_push, ProvableZdr.Gate.Proof.be_size, zs,
    frameSize, u, ByteArray.size_extract]
  omega

/-- A collecting session can seal any reply record: its keys come from an opened LOAD record and
its index from an accepted request. -/
theorem sealRep_collecting {h : List Edge} {m : ByteArray}
    (ph : (monAt Proof.installed h).session.phase = .collecting keys j r) (size : m.size = frameSize) :
    ∃ f, sealRep keys j m = some f := by
  obtain ⟨⟨g, pinv, _⟩, _⟩ := monInv_all h
  have serving : cls (cutMon h).session.phase = .serving keys j := by
    change cls (monAt Proof.installed h).session.phase = _
    rw [ph]
    rfl
  rcases pinv with done | ⟨cs, _, stage⟩
  · rw [serving] at done
    cases done
  rw [serving] at stage
  obtain ⟨kw, cs2, cs4, w, ⟨a, cs1, ld, sk, _, _, _, opened⟩, _, ⟨req, path⟩, _⟩ := stage
  exact Pid1OpenSites.NoChild.sealRep_some (Pid1OpenSites.NoChild.requestPath_lt (path [])) size
    (Pid1OpenSites.NoChild.openLoad_rep opened)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain

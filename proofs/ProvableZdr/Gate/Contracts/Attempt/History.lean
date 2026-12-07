import ProvableZdr.Gate.Contracts.Attempt.Observe
import ProvableZdr.Gate.Contracts.Attempt.Derive

/-! Where the request monitor's fork, kill and wait records come from.

`Witnessed edges pos q` says that each of `q.child`, `q.kill` and `q.waited` was written while
observing an edge of `edges` at or before position `pos`, with the call that the monitor checked
there. It holds of every attempt of every monitor state on a trace (`witnessed_monitor`), with no
validity assumption: the observer writes each field only after reading the call it names. From it
`recorded_of` gives `Recorded`, the monitor input of `childFacts_of`. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The exact returned bytes of PID 1's read of the exec-status pipe. -/
def MarkerRead (e : Edge) (status : PipeId) (bytes : ByteArray) : Prop :=
  ∃ c file, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧ c.args.arg3 ≠ 0 ∧ e.callFile c = some file ∧
    file.target = .pipe status ∧ returnedBytes e c c.args.arg2 = some bytes

/-- The observer returns exactly the readable bytes selected by the successful
syscall result, including the zero result. -/
theorem returned_count {e : Edge} {c : Call} {addr : BitVec 64} {bytes : ByteArray}
    (read : returnedBytes e c addr = some bytes) : c.result = some (Int.ofNat bytes.size) := by
  cases ret : c.result with
  | none => simp [returnedBytes,ret] at read
  | some n =>
    by_cases good : n ≥ 0
    · have buf : memory e.after c.tid addr.toNat n.toNat = some bytes := by
        simpa [returnedBytes,ret,good,guard] using read
      unfold memory at buf
      cases taskAt : e.after.external.task? c.tid with
      | none => simp [taskAt] at buf
      | some t =>
        cases vmAt : e.after.external.space? t.space with
        | none => simp [taskAt,vmAt] at buf
        | some vm =>
          let raw := (vm.readPrefix e.after.external.backing .read addr.toNat n.toNat).bytes
          by_cases full : raw.length = n.toNat
          · have eq : octets raw = bytes := by
              simpa [taskAt,vmAt,raw,guard,show (vm.readPrefix _ _ _ _).bytes.length = n.toNat from full] using buf
            rw [← eq]
            change some n = some (Int.ofNat raw.length)
            rw [full]
            exact congrArg some (Int.toNat_of_nonneg good).symm
          · simp [taskAt,vmAt,guard,raw,show (vm.readPrefix _ _ _ _).bytes.length ≠ n.toNat from full,
              failure,Alternative.failure] at buf
    · simp [returnedBytes,ret,good,guard,failure,Alternative.failure] at read

/-- The reap of the attempt's child (the wait4 that populated `waited`) before PID 1 read its
status pipe. -/
def EarlierReap (edges : List Edge) (start : Nat) (child : Option Tid) (stop : Nat) : Prop :=
  ∃ (j : Nat) (e : Edge) (c : Call) (tid : Tid), start < j ∧ j < stop ∧ edges[j]? = some e ∧
    e.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ child = some tid ∧ c.result = some (Int.ofNat tid.val)

/-- The recorded fields of attempt `q` and the edges they were read from. -/
structure Witnessed (edges : List Edge) (pos : Nat) (q : Attempt) : Prop where
  begin : q.beginAt ≤ pos
  finish : ∀ f, q.finishAt = some f → f ≤ pos
  child : ∀ tid, q.child = some tid → ∃ (F : Nat) (x : Edge) (c : Call) (n : Int), q.beginAt ≤ F ∧ F ≤ pos ∧
    edges[F]? = some x ∧ x.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some n ∧ tid = ⟨n.toNat⟩
  kill : ∀ n, q.kill = some n → ∃ (K : Nat) (x : Edge) (c : Call), q.beginAt < K ∧ K ≤ pos ∧
    (∀ f, q.finishAt = some f → K ≤ f) ∧ edges[K]? = some x ∧ x.call = some c ∧ c.tid = pid1 ∧
    c.nr = 62 ∧ c.result = some n
  waited : ∀ st, q.waited = some st → ∃ (W : Nat) (x : Edge) (c : Call) (bs : ByteArray) (tid : Tid),
    q.beginAt < W ∧ W ≤ pos ∧ (∀ f, q.finishAt = some f → W ≤ f) ∧ edges[W]? = some x ∧
    x.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ q.child = some tid ∧
    c.result = some (Int.ofNat tid.val) ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧ c.args.arg3 = 0 ∧
    memory x.after pid1 c.args.arg2.toNat 4 = some bs ∧ st = UInt32.ofNat (little bs)
  markerRead : ∀ m, q.marker = some m → ∃ id j e, q.pipes[2]? = some id ∧
    q.beginAt < j ∧ j ≤ pos ∧ (∀ f, q.finishAt = some f → j ≤ f) ∧ edges[j]? = some e ∧ EarlierReap edges q.beginAt q.child j ∧ MarkerRead e id m

namespace Witnessed
variable {edges : List Edge} {pos : Nat} {q : Attempt}

theorem marker (h : Witnessed edges pos q) (m : ByteArray) (set : q.marker = some m) :
    (q.pipes[2]?).isSome = true := by
  obtain ⟨_,_,_,pipe,_⟩ := h.markerRead m set
  simp [pipe]

theorem of_eq {q' : Attempt} (h : Witnessed edges pos q) (b : q'.beginAt = q.beginAt)
    (f : q'.finishAt = q.finishAt) (c : q'.child = q.child) (k : q'.kill = q.kill)
    (w : q'.waited = q.waited) (m : q'.marker = q.marker) (p : q'.pipes = q.pipes) :
    Witnessed edges pos q' := by
  obtain ⟨hb, hf, hc, hk, hw, hm⟩ := h
  refine ⟨b ▸ hb, f ▸ hf, ?_, ?_, ?_, ?_⟩
  · intro tid ct; rw [c] at ct; rw [b]; exact hc tid ct
  · intro n kn; rw [k] at kn; rw [b, f]; exact hk n kn
  · intro st ws; rw [w] at ws; rw [b, f, c]; exact hw st ws
  · intro mm ms; rw [m] at ms; rw [p,b,f,c]; exact hm mm ms

theorem mono {pos' : Nat} (h : Witnessed edges pos q) (le : pos ≤ pos') : Witnessed edges pos' q := by
  obtain ⟨hb, hf, hc, hk, hw, hm⟩ := h
  refine ⟨by omega, fun f e => by have := hf f e; omega, ?_, ?_, ?_, ?_⟩
  · intro tid ct
    obtain ⟨F, x, c, n, h1, h2, rest⟩ := hc tid ct
    exact ⟨F, x, c, n, h1, by omega, rest⟩
  · intro n kn
    obtain ⟨K, x, c, h1, h2, rest⟩ := hk n kn
    exact ⟨K, x, c, h1, by omega, rest⟩
  · intro st ws
    obtain ⟨W, x, c, bs, tid, h1, h2, rest⟩ := hw st ws
    exact ⟨W, x, c, bs, tid, h1, by omega, rest⟩
  · intro m set
    obtain ⟨id,j,e,pipe,lo,hi,rest⟩ := hm m set
    exact ⟨id,j,e,pipe,lo,Nat.le_trans hi le,rest⟩

theorem fresh (edges : List Edge) (pos : Nat) : Witnessed edges pos ({beginAt := pos} : Attempt) :=
  ⟨Nat.le_refl _, by simp, by simp, by simp, by simp, by simp⟩

theorem finished (h : Witnessed edges pos q) (open_ : q.finishAt = none) :
    Witnessed edges pos {q with finishAt := some pos} := by
  obtain ⟨hb, hf, hc, hk, hw, hm⟩ := h
  refine ⟨hb, fun f e => by simp at e; omega, hc, ?_, ?_, ?_⟩
  · intro n kn
    obtain ⟨K, x, c, h1, h2, _, rest⟩ := hk n kn
    exact ⟨K, x, c, h1, h2, fun f e => by simp at e; omega, rest⟩
  · intro st ws
    obtain ⟨W, x, c, bs, tid, h1, h2, _, rest⟩ := hw st ws
    exact ⟨W, x, c, bs, tid, h1, h2, fun f e => by simp at e; omega, rest⟩
  · intro m set
    obtain ⟨id,j,e,pipe,lo,hi,_,read⟩ := hm m set
    exact ⟨id,j,e,pipe,lo,hi,fun f eq => by simp at eq; omega,read⟩

theorem pipes_push (h : Witnessed edges pos q) (id : PipeId) :
    Witnessed edges pos {q with pipes := q.pipes.push id} := by
  obtain ⟨hb, hf, hc, hk, hw, hm⟩ := h
  refine ⟨hb, hf, hc, hk, hw, ?_⟩
  intro m ms
  obtain ⟨status,j,e,pipe,rest⟩ := hm m ms
  have lt := (Array.getElem?_eq_some_iff.mp pipe).1
  exact ⟨status,j,e,by simpa [Array.getElem?_push,show 2 ≠ q.pipes.size by omega] using pipe,rest⟩

theorem marker_set (h : Witnessed edges pos q) {bytes id e st}
    (pipe : q.pipes[2]? = some id) (waited : q.waited = some st) (open_ : q.finishAt = none)
    (cur : edges[pos]? = some e) (read : MarkerRead e id bytes) :
    Witnessed edges pos {q with marker := some bytes} := by
  obtain ⟨j,w,c,_,tid,lo,hi,_,edge,call,who,nr,child,res,_⟩ := h.waited st waited
  have earlier : j < pos := by
    apply Nat.lt_of_le_of_ne hi
    rintro rfl
    obtain rfl := Option.some.inj (edge.symm.trans cur)
    obtain ⟨reader,_,called,_,zero,_⟩ := read
    obtain rfl := Option.some.inj (call.symm.trans called)
    omega
  refine ⟨h.begin,h.finish,h.child,h.kill,h.waited,?_⟩
  intro m set
  obtain rfl := Option.some.inj set
  exact ⟨id,pos,e,pipe,Nat.lt_of_lt_of_le lo hi,Nat.le_refl _,by simp [open_],cur,⟨j,w,c,tid,lo,earlier,edge,call,who,nr,child,res⟩,read⟩

/-- The fork return records the child read from the current edge's PID-1 fork. -/
theorem child_set (h : Witnessed edges pos q) (none_ : q.child = none) {e : Edge} {c : Call} {n : Int}
    (cur : edges[pos]? = some e) (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (res : c.result = some n) (pf : Bool) :
    Witnessed edges pos {q with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := pf} := by
  obtain ⟨hb, hf, hc, hk, hw, hm⟩ := h
  refine ⟨hb, hf, ?_, hk, ?_, ?_⟩
  · intro tid ct
    simp only at ct
    split at ct
    · cases ct
      exact ⟨pos, e, c, n, hb, Nat.le_refl _, cur, call, who, nr, res, rfl⟩
    · cases ct
  · intro st ws
    obtain ⟨W, x, c', bs, tid, _, _, _, _, _, _, _, ct, _⟩ := hw st ws
    rw [none_] at ct
    cases ct
  · intro m ms
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, ct, _⟩, _⟩ := hm m ms
    rw [none_] at ct
    cases ct

theorem child_set_pos (h : Witnessed edges pos q) (none_ : q.child = none) {e : Edge} {c : Call} {n : Int}
    (cur : edges[pos]? = some e) (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (res : c.result = some n) (pf : Bool) :
    Witnessed edges pos {q with child := some ⟨n.toNat⟩, parentFailed := pf} := by
  have := h.child_set none_ cur call who nr res pf
  by_cases pos' : n > 0
  · simpa [pos'] using this
  · obtain ⟨hb, hf, hc, hk, hw, hm⟩ := h
    refine ⟨hb, hf, ?_, hk, ?_, ?_⟩
    · intro tid ct
      cases ct
      exact ⟨pos, e, c, n, hb, Nat.le_refl _, cur, call, who, nr, res, rfl⟩
    · intro st ws
      obtain ⟨W, x, c', bs, tid, _, _, _, _, _, _, _, ct, _⟩ := hw st ws
      rw [none_] at ct
      cases ct
    · intro m ms
      obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, ct, _⟩, _⟩ := hm m ms
      rw [none_] at ct
      cases ct

/-- A kill of the recorded child on the current edge. -/
theorem kill_set (h : Witnessed edges pos q) {tid : Tid} (child : q.child = some tid)
    (open_ : q.finishAt = none) {e : Edge} {c : Call} {n : Int}
    (cur : edges[pos]? = some e) (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 62)
    (res : c.result = some n) (ck : Bool) :
    Witnessed edges pos {q with kill := some n, cleanupKilled := ck} := by
  obtain ⟨hb, hf, hc, hk, hw, hm⟩ := h
  refine ⟨hb, hf, hc, ?_, hw, hm⟩
  intro n' kn
  simp only [Option.some.injEq] at kn
  subst kn
  obtain ⟨F, x, c', m, h1, h2, hx, xc, _, xnr, _⟩ := hc tid child
  have ne : F ≠ pos := by
    intro eq; subst eq
    rw [cur] at hx; cases hx
    rw [call] at xc; cases xc
    rw [nr] at xnr; cases xnr
  exact ⟨pos, e, c, (show q.beginAt < pos by omega), Nat.le_refl _, by simp [open_], cur, call, who, nr, res⟩

theorem kill_set' (h : Witnessed edges pos q) {tid : Tid} (child : q.child = some tid)
    (open_ : q.finishAt = none) {e : Edge} {c : Call} {n : Int}
    (cur : edges[pos]? = some e) (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 62)
    (res : c.result = some n) : Witnessed edges pos {q with kill := some n} :=
  (h.kill_set child open_ cur call who nr res q.cleanupKilled).of_eq rfl rfl rfl rfl rfl rfl rfl

/-- The reap of the recorded child on the current edge, with the status word PID 1 then holds. -/
theorem waited_set (h : Witnessed edges pos q) {tid : Tid} (child : q.child = some tid)
    (open_ : q.finishAt = none) {e : Edge} {c : Call} {status : ByteArray}
    (cur : edges[pos]? = some e) (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 61)
    (res : c.result = some (Int.ofNat tid.val)) (arg1 : c.args.arg1 = BitVec.ofNat 64 tid.val)
    (arg3 : c.args.arg3 = 0) (mem : memory e.after pid1 c.args.arg2.toNat 4 = some status) :
    Witnessed edges pos {q with waited := some (UInt32.ofNat (little status))} := by
  obtain ⟨hb, hf, hc, hk, hw, hm⟩ := h
  refine ⟨hb, hf, hc, hk, ?_, hm⟩
  intro st ws
  simp only [Option.some.injEq] at ws
  subst ws
  obtain ⟨F, x, c', m, h1, h2, hx, xc, _, xnr, _⟩ := hc tid child
  have ne : F ≠ pos := by
    intro eq; subst eq
    rw [cur] at hx; cases hx
    rw [call] at xc; cases xc
    rw [nr] at xnr; cases xnr
  exact ⟨pos, e, c, status, tid, (show q.beginAt < pos by omega), Nat.le_refl _, by simp [open_], cur, call, who, nr, child, res,
    arg1, arg3, mem, rfl⟩

end Witnessed

/-- The monitor invariant while observing the edge `e` at position `p`. -/
structure RecE (edges : List Edge) (e : Edge) (p : Nat) (a : Monitor) : Prop where
  wit : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q → Witnessed edges p q
  open_ : ∀ (i : Nat) (q : Attempt), a.active = some i → a.attempts[i]? = some q → q.finishAt = none
  pos_eq : a.pos = p
  cur : edges[p]? = some e

theorem modifyAttempt_pos (a : Monitor) (f : Attempt → Attempt) : (ModifyAttempt a f).pos = a.pos := by
  rw [modifyAttempt_def]; split <;> rfl

namespace RecE
variable {edges : List Edge} {e : Edge} {p : Nat} {a : Monitor}

theorem congr {b : Monitor} (h : RecE edges e p a) (attempts : b.attempts = a.attempts)
    (active : b.active = a.active) (pos : b.pos = a.pos) : RecE edges e p b := by
  refine ⟨?_, ?_, ?_, h.cur⟩
  · intro i q found; rw [attempts] at found; exact h.wit i q found
  · intro i q act found; rw [active] at act; rw [attempts] at found; exact h.open_ i q act found
  · rw [pos]; exact h.pos_eq

/-- Updating the active attempt. -/
theorem modify_at {f : Attempt → Attempt} {i : Nat} {q : Attempt} (h : RecE edges e p a)
    (act : a.active = some i) (found : a.attempts[i]? = some q)
    (w : Witnessed edges p (f q)) (fin : (f q).finishAt = q.finishAt) : RecE edges e p (ModifyAttempt a f) := by
  refine ⟨?_, ?_, ?_, h.cur⟩
  · intro j q' found'
    rw [modifyAttempt_get] at found'
    split at found'
    · rename_i actj
      rw [act] at actj; cases actj
      rw [found] at found'
      cases found'
      exact w
    · exact h.wit j q' found'
  · intro j q' act' found'
    rw [modifyAttempt_active] at act'
    rw [modifyAttempt_get, if_pos act'] at found'
    rw [act] at act'; cases act'
    rw [found] at found'
    cases found'
    rw [fin]; exact h.open_ i q act found
  · rw [modifyAttempt_pos]; exact h.pos_eq

/-- Updating the active attempt (if any) with a map that keeps every recorded field. -/
theorem modify_gen (h : RecE edges e p a) (f : Attempt → Attempt)
    (w : ∀ q, Witnessed edges p q → Witnessed edges p (f q)) (fin : ∀ q, (f q).finishAt = q.finishAt) :
    RecE edges e p (ModifyAttempt a f) := by
  cases act : a.active with
  | none =>
    refine h.congr ?_ ?_ (modifyAttempt_pos a f) <;> rw [modifyAttempt_def] <;> split <;> simp_all
  | some i =>
    cases found : a.attempts[i]? with
    | none =>
      refine h.congr ?_ (modifyAttempt_active a f) (modifyAttempt_pos a f)
      apply Array.ext_getElem?
      intro j
      rw [modifyAttempt_get]
      split
      · rename_i actj; rw [act] at actj; cases actj; simp [found]
      · rfl
    | some q => exact h.modify_at act found (w q (h.wit i q found)) (fin q)

theorem finish_gen {b : Monitor} (h : RecE edges e p b) (b' : Monitor)
    (att : b'.attempts = (ModifyAttempt b (fun q => {q with finishAt := some b.pos})).attempts)
    (act : b'.active = none) (pos : b'.pos = b.pos) : RecE edges e p b' := by
  refine ⟨?_, ?_, ?_, h.cur⟩
  · intro j q' found'
    rw [att, modifyAttempt_get] at found'
    split at found'
    · rename_i actj
      obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp found'
      rw [h.pos_eq]
      exact (h.wit j q found).finished (h.open_ j q actj found)
    · exact h.wit j q' found'
  · intro j q' act'; rw [act] at act'; cases act'
  · rw [pos]; exact h.pos_eq

theorem push_gen (h : RecE edges e p a) (b' : Monitor)
    (att : b'.attempts = a.attempts.push {beginAt := a.pos}) (act : b'.active = some a.attempts.size)
    (pos : b'.pos = a.pos) : RecE edges e p b' := by
  refine ⟨?_, ?_, ?_, h.cur⟩
  · intro j q found
    rw [att] at found
    simp only [Array.getElem?_push] at found
    split at found
    · cases found; rw [h.pos_eq]; exact Witnessed.fresh edges p
    · exact h.wit j q found
  · intro j q act' found
    rw [act, Option.some.injEq] at act'
    subst act'
    rw [att] at found
    simp [Array.getElem?_push] at found
    subst found; rfl
  · rw [pos]; exact h.pos_eq

theorem feed (h : RecE edges e p a) (input : Input) : RecE edges e p (Feed a input) := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.congr rfl rfl rfl
    | exact push_gen h _ rfl (by show some _ = _; simp_all) rfl
    | exact push_gen h _ rfl (by show some _ = _; simp_all) (modifyAttempt_pos _ _)
    | (refine finish_gen (b := ?B) ?h _ ?att ?act ?pos
       case att => rfl
       case act => rfl
       case pos => exact modifyAttempt_pos _ _
       all_goals exact h.congr rfl rfl rfl)

theorem acceptBytes (h : RecE edges e p a) (bs : ByteArray) : RecE edges e p (acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.congr rfl rfl rfl
    | (refine modify_gen ?h _ ?w ?fin
       case w => intro q w; exact w.of_eq rfl rfl rfl rfl rfl rfl rfl
       case fin => intro q; rfl
       all_goals exact h.congr rfl rfl rfl)

theorem fileStep (h : RecE edges e p a) {e' : Edge} {c : Call} {n : Int} :
    RecE edges e p (FileStep a e' c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | exact h.feed _
    | (refine RecE.feed ?_ _; exact h.congr rfl rfl rfl)

end RecE

theorem child_none_of {q : Attempt} {n : Int} (h : ¬((n == 0 || q.t.isNone || q.child.isSome) = true)) :
    q.child = none := by
  cases hc : q.child <;> simp_all

theorem wait_args {n : Int} {tid : Tid} {c : Call}
    (h : ¬((n != Int.ofNat tid.val || c.args.arg1 != BitVec.ofNat 64 tid.val || c.args.arg3 != 0) = true)) :
    n = Int.ofNat tid.val ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧ c.args.arg3 = 0 := by
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem pipes2_eq_of {q : Attempt} {id : PipeId} {b1 b2 : Bool}
    (h : ((q.pipes[2]? == some id && b1) && b2) = true) : q.pipes[2]? = some id := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

namespace RecE
variable {edges : List Edge} {e : Edge} {p : Nat} {a : Monitor}

set_option maxHeartbeats 4000000 in
/-- One request step keeps the invariant: each recorded field is written with the current call. -/
theorem requestStep (h : RecE edges e p a) {q : Attempt} {c : Call} {n : Int} {i : Nat}
    (act : a.active = some i) (found : a.attempts[i]? = some q) (call : e.call = some c)
    (who : ¬(c.tid != pid1) = true) (res : c.result = some n) : RecE edges e p (RequestStep a q e c n) := by
  have who' : c.tid = pid1 := by simpa using who
  have hq := h.wit i q found
  have open_ := h.open_ i q act found
  have cur := h.cur
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | exact h.feed _
    | (refine RecE.feed ?_ _; exact h.congr rfl rfl rfl)
    | (refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.of_eq rfl rfl rfl rfl rfl rfl rfl)
    | (refine RecE.feed ?_ _
       refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.of_eq rfl rfl rfl rfl rfl rfl rfl)
    | (refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.pipes_push _)
    | (refine RecE.feed ?_ _
       refine h.modify_at act found ?_ ?_ <;> first | rfl |
         exact hq.child_set_pos (child_none_of ‹_›) cur call who' ‹_› res _)
    | (refine RecE.feed ?_ _
       refine h.modify_at act found ?_ ?_ <;> first | rfl |
         exact hq.of_eq rfl rfl (child_none_of ‹_›).symm rfl rfl rfl rfl)
    | (refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.kill_set' ‹_› open_ cur call who' ‹_› res)
    | (refine RecE.feed ?_ _
       refine RecE.congr (a := ModifyAttempt a (fun x => {x with kill := some n, cleanupKilled := true}))
         ?_ rfl rfl rfl
       refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.kill_set ‹_› open_ cur call who' ‹_› res _)
    | (refine h.modify_at act found ?_ ?_ <;> first | rfl |
         (obtain ⟨hn, h1, h3⟩ := wait_args ‹_›
          exact hq.waited_set ‹_› open_ cur call who' ‹_› (hn ▸ res) h1 h3 ‹_›))
    | (refine h.modify_at act found ?_ ?_ <;> first | rfl | exact hq.marker_set (pipes2_eq_of ‹_›) ‹_› open_ cur ⟨c,_,call,who',‹_›,by simpa using ‹¬ (c.args.arg3 == 0) = true›,‹_›,‹_›,‹_›⟩)

end RecE

/-! ### Across `observe` (the traversal of `Attempt/Observe.lean`, for `RecE`) -/

section
variable {edges : List Edge} {e : Edge} {p : Nat}

theorem rec_forIn {α : Type} (L : List α) (init : Monitor) (body : α → Monitor → Id (ForInStep Monitor))
    (h0 : RecE edges e p init) (hb : ∀ x b, RecE edges e p b → RecE edges e p (ForInStep.value (body x b))) :
    RecE edges e p (forIn L init body) := by
  induction L generalizing init with
  | nil => rw [List.forIn_nil]; exact h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hx := hb x init h0
    revert hx
    generalize body x init = r
    intro hx
    cases r with
    | done b => exact hx
    | yield b => exact ih b hx

theorem rec_bind_forIn {α : Type} (L : List α) (init : Monitor) (body : α → Monitor → Id (ForInStep Monitor))
    (k : Monitor → Id Monitor) (h0 : RecE edges e p init)
    (hb : ∀ x b, RecE edges e p b → RecE edges e p (ForInStep.value (body x b)))
    (hk : ∀ b, RecE edges e p b → RecE edges e p (k b)) : RecE edges e p (bind (forIn L init body) k) :=
  hk _ (rec_forIn L init body h0 hb)

theorem rec_have_jp0 {v : PUnit → Id Monitor} {body : (PUnit → Id Monitor) → Id Monitor}
    (hv : ∀ r, RecE edges e p (v r)) (hb : ∀ J : PUnit → Id Monitor, (∀ r, RecE edges e p (J r)) → RecE edges e p (body J)) :
    RecE edges e p (have J := v; body J) := hb v hv

theorem rec_have_jp1 {v : PUnit → Monitor → Id Monitor} {body : (PUnit → Monitor → Id Monitor) → Id Monitor}
    (hv : ∀ r b, RecE edges e p b → RecE edges e p (v r b))
    (hb : ∀ J : PUnit → Monitor → Id Monitor, (∀ r b, RecE edges e p b → RecE edges e p (J r b)) → RecE edges e p (body J)) :
    RecE edges e p (have J := v; body J) := hb v hv

theorem rec_have {β : Sort _} {v : β} {body : β → Id Monitor} (hb : RecE edges e p (body v)) :
    RecE edges e p (have x := v; body x) := hb

theorem rec_ite {c : Prop} [Decidable c] {t el : Id Monitor} (ht : c → RecE edges e p t) (he : ¬c → RecE edges e p el) :
    RecE edges e p (if c then t else el) := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

theorem rec_pure {x : Monitor} (h : RecE edges e p x) : RecE edges e p (pure x : Id Monitor) := h

theorem RecE.feed_of {b : Monitor} (h : RecE edges e p b) (b' : Monitor) (att : b'.attempts = b.attempts)
    (act : b'.active = b.active) (pos : b'.pos = b.pos) (input : Input) : RecE edges e p (Feed b' input) :=
  (h.congr att act pos).feed input
end

open Lean Meta Elab Tactic in
/-- `inv_have_step` for `RecE`. -/
elab "rec_have_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arg := (if tgt.isAppOfArity ``RecE 4 then some tgt.appArg! else none)
    | throwError "rec_have_step: goal is not RecE _"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "rec_have_step: not a have"
  let vty ← whnfR (← inferType v)
  let lemma ← match vty with
    | .forallE _ _ (.forallE _ _ _ _) _ => pure ``rec_have_jp1
    | .forallE _ _ _ _ => pure ``rec_have_jp0
    | _ => pure ``rec_have
  let ctx := [some (tgt.getArg! 0), some (tgt.getArg! 1), some (tgt.getArg! 2)]
  let e ← if lemma == ``rec_have then mkAppOptM lemma (ctx ++ [none, some v, some body]).toArray
    else mkAppOptM lemma (ctx ++ [some v, some body]).toArray
  let gs ← g.apply e
  replaceMainGoal gs

open Lean Meta Elab Tactic in
elab "rec_ite_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arg := (if tgt.isAppOfArity ``RecE 4 then some tgt.appArg! else none)
    | throwError "rec_ite_step: goal is not RecE _"
  unless arg.isAppOfArity ``ite 5 do throwError "rec_ite_step: not an if"
  let e ← mkAppOptM ``rec_ite #[some (tgt.getArg! 0), some (tgt.getArg! 1), some (tgt.getArg! 2),
    some (arg.getArg! 1), some (arg.getArg! 2), some (arg.getArg! 3), some (arg.getArg! 4)]
  replaceMainGoal (← g.apply e)

open Lean Meta Elab Tactic in
elab "rec_pure_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arg := (if tgt.isAppOfArity ``RecE 4 then some tgt.appArg! else none)
    | throwError "rec_pure_step: goal is not RecE _"
  unless arg.isAppOfArity ``Pure.pure 4 do throwError "rec_pure_step: not pure"
  let e ← mkAppOptM ``rec_pure #[some (tgt.getArg! 0), some (tgt.getArg! 1), some (tgt.getArg! 2),
    some (arg.getArg! 3)]
  replaceMainGoal (← g.apply e)

set_option maxHeartbeats 4000000 in
/-- Observing the edge at position `p` keeps the invariant. -/
theorem RecE.observe {model : Model} {edges : List Edge} {e : Edge} {p : Nat} {a : Monitor}
    (h : RecE edges e p a) : RecE edges e p (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat rec_have_step
  refine rec_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals try (exact hb)
    all_goals try (exact hb.congr rfl rfl rfl)
    all_goals try (exact hb.acceptBytes _)
  · intro b hb
    rec_have_step
    split
    rec_have_step
    · intro r b hb
      refine rec_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed (.nsm raw)
      · intro b hb
        repeat' (first
          | rec_have_step
          | rec_ite_step
          | rec_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb)
          | (exact hb.congr rfl rfl rfl)
          | (exact hb.feed _)
          | (refine RecE.feed_of hb _ ?_ ?_ ?_ _ <;> rfl)
          | (refine RecE.feed_of (hb.feed .fatal) _ ?_ ?_ ?_ _ <;> rfl)
          | (exact hb.fileStep)
          | (apply RecE.requestStep hb <;> assumption)
          | (apply_assumption)
    · intro J hJ
      split
      · repeat rec_have_step
        exact hJ _ _ (hb.congr rfl rfl rfl)
      · exact hJ _ _ hb

/-- The invariant between edges. -/
structure RecAt (edges : List Edge) (a : Monitor) : Prop where
  wit : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q → Witnessed edges a.pos q
  open_ : ∀ (i : Nat) (q : Attempt), a.active = some i → a.attempts[i]? = some q → q.finishAt = none
  pos : a.pos ≤ edges.length

theorem recAt_monitor (model : Model) (tr : Trace) :
    RecAt tr.edges (monitor model tr) ∧ (monitor model tr).pos = tr.edges.length := by
  unfold monitor
  suffices step : ∀ (pre rest : List Edge) (a : Monitor), tr.edges = pre ++ rest → a.pos = pre.length →
      RecAt tr.edges a →
      RecAt tr.edges (rest.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a) ∧
        (rest.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a).pos = tr.edges.length from
    step [] tr.edges {} rfl rfl ⟨by simp, by simp, by simp⟩
  intro pre rest
  induction rest generalizing pre with
  | nil =>
    intro a split pos h
    simp only [List.foldl_nil]
    exact ⟨h, by rw [pos, split]; simp⟩
  | cons e rest ih =>
    intro a split pos h
    have len := congrArg List.length split
    simp only [List.length_append, List.length_cons] at len
    have cur : tr.edges[a.pos]? = some e := by rw [split, pos]; simp
    have r : RecE tr.edges e a.pos a := ⟨h.wit, h.open_, rfl, cur⟩
    have r' := r.observe (model := model)
    rw [List.foldl_cons]
    refine ih (pre ++ [e]) _ (by rw [split]; simp) (by show a.pos + 1 = _; simp [pos]) ⟨?_, ?_, ?_⟩
    · intro i q found
      exact (r'.wit i q found).mono (by show a.pos ≤ a.pos + 1; omega)
    · exact r'.open_
    · show a.pos + 1 ≤ tr.edges.length
      omega

private theorem inAttempt {tr : Trace} {q : Attempt} {K : Nat} {x : Edge}
    (lt : q.beginAt < K) (fin : ∀ f, q.finishAt = some f → K ≤ f)
    (hx : tr.edges[K]? = some x) : (attemptEdges tr q)[K - q.beginAt - 1]? = some x := by
  have lt' : K < tr.edges.length := (List.getElem?_eq_some_iff.mp hx).1
  rw [attemptEdges_getElem, ite_eq_left, show q.beginAt + 1 + (K - q.beginAt - 1) = K by omega]
  · exact hx
  · cases hf : q.finishAt with
    | none => simp; omega
    | some f => have := fin f hf; simp; omega

/-- Locate the PID-1 status-pipe read inside the very attempt whose marker
was recorded. This applies to an empty EOF marker as well as a returned byte. -/
theorem marker_read_of_record {model : Model} {tr : Trace} {i : Nat} {q : Attempt} {m : ByteArray}
    (index : (monitor model tr).attempts[i]? = some q) (set : q.marker = some m) :
    ∃ (status : PipeId) (j : Nat) (e : Edge), q.pipes[2]? = some status ∧ (attemptEdges tr q)[j]? = some e ∧ MarkerRead e status m := by
  obtain ⟨status,j,e,pipe,lo,_,fin,atEdge,_,read⟩ := ((recAt_monitor model tr).1.wit i q index).markerRead m set
  exact ⟨status,_,e,pipe,inAttempt lo fin atEdge,read⟩

/-- In the fork decomposition supplied by ChildOutcome, the marker read
belongs to the post-fork suffix. The observer had already seen this
attempt's wait4 when it recorded the bytes from the status pipe. -/
theorem marker_read_after_fork {model : Model} {tr : Trace} {i : Nat} {q : Attempt} {m : ByteArray} {prior tail : List Edge} {fork : Edge} {c : Call}
    (index : (monitor model tr).attempts[i]? = some q) (set : q.marker = some m)
    (split : attemptEdges tr q = prior ++ fork :: tail) (forkCall : fork.call = some c)
    (forkNr : c.nr = 57)
    (quiet : ∀ e ∈ prior, ∀ c : Call, e.call = some c → c.tid = pid1 → c.nr ≠ 61 ∧ c.nr ≠ 62) :
    ∃ (status : PipeId) (j : Nat) (e : Edge), q.pipes[2]? = some status ∧
      tail[j]? = some e ∧ MarkerRead e status m := by
  obtain ⟨status,r,e,pipe,lo,_,fin,atRead,⟨w,we,wc,_,wlo,earlier,atWait,called,who,nr,_⟩,read⟩ :=
    ((recAt_monitor model tr).1.wit i q index).markerRead m set
  have wp := inAttempt wlo (fun f eq => Nat.le_trans (Nat.le_of_lt earlier) (fin f eq)) atWait
  have rp := inAttempt lo fin atRead
  rw [split] at wp rp
  have afterFork : prior.length < w - q.beginAt - 1 := by
    by_cases early : w - q.beginAt - 1 < prior.length
    · rw [List.getElem?_append_left early] at wp
      exact ((quiet we (List.mem_of_getElem? wp) wc called who).1 nr).elim
    · apply Nat.lt_of_le_of_ne (by omega)
      intro same
      have eq : w - q.beginAt - 1 = prior.length := by omega
      rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at wp
      obtain rfl := Option.some.inj wp
      obtain rfl := Option.some.inj (forkCall.symm.trans called)
      omega
  have offset : prior.length ≤ r - q.beginAt - 1 := by omega
  rw [List.getElem?_append_right offset] at rp
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show r - q.beginAt - 1 - prior.length ≠ 0 by omega)
  rw [eq] at rp
  exact ⟨status,j,e,pipe,rp,read⟩

/-- The monitor's record of one attempt with a child, as `childFacts_of` takes it. -/
theorem recorded_of {model : Model} {tr : Trace} {i : Nat} {q : Attempt} {tid : Tid}
    (index : (monitor model tr).attempts[i]? = some q) (child : q.child = some tid) : Recorded tr q tid := by
  obtain ⟨rec, pos⟩ := recAt_monitor model tr
  have w := rec.wit i q index
  rw [pos] at w
  refine ⟨?_, ?_, w.marker⟩
  · intro n kn
    obtain ⟨K, x, c, lt, _, fin, hx, rest⟩ := w.kill n kn
    exact ⟨_, x, c, inAttempt lt fin hx, rest⟩
  · intro st ws
    obtain ⟨W, x, c, bs, tid', lt, _, fin, hx, call, who, nr, ct, rest⟩ := w.waited st ws
    rw [child] at ct
    cases ct
    exact ⟨_, x, c, bs, inAttempt lt fin hx, call, who, nr, rest⟩

end ProvableZdr.Gate.Contracts.Attempt

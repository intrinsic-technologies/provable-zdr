import Lean
import ProvableZdr.Gate.Proof.Invariant

/-! # Pure monitor invariants for `.deadlines`

Proves, purely from the definitions in `Spec/Gate/Session.lean` and `Spec/Gate/Observation.lean`:
* `observe_valid_false` / `observe_valid_of_next`: `valid = false` is sticky across `observe`.
* `observe_silent_call_none`: any edge with `e.call = none`, `m.nsm.observe e = ([], [])`, and
  `(observe m a e).valid = true` leaves the monitor unchanged (`observe m a e = a`), even when
  `e.events` is nonempty (e.g. `.network` steps).
* `monAt_starting_invariants`: whenever `(monAt m h).valid = true` and
  `(monAt m h).session.phase = .starting keys i`, we have:
  - `(monAt m h).truncateAttempted = false`,
  - `(monAt m h).active = some i`,
  - `∃ q, (monAt m h).attempts[i]? = some q ∧ q.child = none ∧ q.emittedReply = none ∧ q.t = none ∧ q.waited = none`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser

open Lean in
local macro "sessionFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))

open Lean in
local macro "obsFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))

local syntax "unfold_session " ident : tactic
local syntax "unfold_session " ident " at " ident : tactic
local macro_rules
  | `(tactic| unfold_session $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))))
  | `(tactic| unfold_session $n:ident at $h:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))) at $h:ident)

local syntax "unfold_obs " ident : tactic
local syntax "unfold_obs " ident " at " ident " ⊢" : tactic
local macro_rules
  | `(tactic| unfold_obs $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))))
  | `(tactic| unfold_obs $n:ident at $h:ident ⊢) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))) at $h:ident ⊢)

private theorem sealRep_kind {keys i m f} (h : sealRep keys i m = some f) : f.kind = 0x82 := by
  unfold sealRep at h
  simp only [bind, Option.bind, guard, pure, failure, Alternative.failure] at h
  split at h
  · cases h
  · cases hct : Hpke.gcmSeal keys.rep (nonce 0 i) repAAD m with
    | none => rw [hct] at h; cases h
    | some ct => rw [hct] at h; cases h; rfl

private theorem array_getElem?_modify' {α : Type} (xs : Array α) (i j : Nat) (f : α → α) :
    (xs.modify i f)[j]? = if j = i then xs[i]?.map f else xs[j]? := by
  have hsz : (xs.modify i f).size = xs.size := Array.size_modify ..
  by_cases hj : j < xs.size
  · rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hj]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, Array.getElem?_eq_getElem hj, Option.map_some, Array.getElem_modify_self]
    · rw [ite_eq_right hji, Array.getElem_modify_of_ne (Ne.symm hji)]
  · by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, Array.getElem?_eq_none (by omega : (xs.modify i f).size ≤ i),
        Array.getElem?_eq_none (by omega : xs.size ≤ i)]
      rfl
    · rw [ite_eq_right hji, Array.getElem?_eq_none (by omega : (xs.modify i f).size ≤ j),
        Array.getElem?_eq_none (by omega : xs.size ≤ j)]

/-! ## Stickiness of `valid = false` -/

section ValidMono
set_option maxRecDepth 8192

private theorem modifyAttempt_valid (a : Monitor) (f : Attempt → Attempt) :
    ((obsFn% modifyAttempt) a f).valid = a.valid := by
  unfold_obs modifyAttempt; split <;> rfl

private theorem feed_valid_false (a : Monitor) (input : Input) (hf : a.valid = false) :
    ((obsFn% feed) a input).valid = false := by
  unfold_obs feed
  dsimp only [Id.run, pure, bind]
  repeat' first
    | exact hf
    | rfl
    | (rw [modifyAttempt_valid]; exact hf)
    | split

private theorem acceptBytes_valid_false (a : Monitor) (bs : ByteArray) (hf : a.valid = false) :
    (acceptBytes a bs).valid = false := by
  unfold acceptBytes
  dsimp only [Id.run, pure, bind]
  repeat' first
    | rfl
    | (rw [modifyAttempt_valid]; simp [hf])
    | (simp [hf]; done)
    | split

private def loopValidFalse : ForInStep Monitor → Prop
  | .done a | .yield a => a.valid = false

private theorem branch_validFalse (p : Prop) [Decidable p] (x y : ForInStep Monitor)
    (l : loopValidFalse x) (r : loopValidFalse y) : loopValidFalse (if p then x else y) := by
  split <;> assumption

private theorem forIn_valid_false {α : Type} (xs : List α) (a : Monitor)
    (f : α → Monitor → Id (ForInStep Monitor)) (hf : a.valid = false)
    (keep : ∀ x b, b.valid = false → loopValidFalse (f x b)) :
    (forIn xs a f).valid = false := by
  induction xs generalizing a with
  | nil => exact hf
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := keep x a hf
    cases tag : f x a with
    | done b => rw [tag] at next; exact next
    | yield b => rw [tag] at next; exact ih _ next

private theorem valid_false_if (c : Prop) [Decidable c] (x y : Monitor)
    (l : x.valid = false) (r : y.valid = false) : (if c then x else y).valid = false := by
  split <;> assumption

set_option maxHeartbeats 1600000 in
private theorem requestStep_valid_false (a : Monitor) (q e c r) (hf : a.valid = false) :
    ((obsFn% requestStep) a q e c r).valid = false := by
  unfold_obs requestStep
  dsimp only [Id.run, pure, bind]
  repeat' first
    | with_reducible exact hf
    | rfl
    | (rw [modifyAttempt_valid]; exact hf)
    | (apply feed_valid_false; first | exact hf | (rw [modifyAttempt_valid]; exact hf) | rfl)
    | split

private theorem fileStep_valid_false (a : Monitor) (e c r) (hf : a.valid = false) :
    ((obsFn% fileStep) a e c r).valid = false := by
  unfold_obs fileStep
  dsimp only [Id.run, pure, bind]
  repeat' first
    | exact hf
    | rfl
    | (simp [hf]; done)
    | (apply feed_valid_false; first | exact hf | rfl | (simp [hf]; done))
    | split

private def obsTail (e : Edge) (c : Call) (next : Monitor) (n : Int) : Monitor := Id.run do
  if c.nr == 318 then
    return (obsFn% feed) next (.draw ((returnedBytes e c c.args.arg1).getD .empty))
  if let some i := next.active then
    if let some q := next.attempts[i]? then return (obsFn% requestStep) next q e c n
  return (obsFn% fileStep) next e c n

private def obsPeer (m : Model) (e : Edge) (c : Call) (next : Monitor) (n : Int) : Monitor := Id.run do
  if (e.callFile c).bind (m.vsock.peer e.before) == some (3,5000) then
    if c.nr == 0 then
      if n == -4 then return next
      if n ≤ 0 then return (obsFn% feed) next .eof
      let some bytes := returnedBytes e c c.args.arg2 | return {next with valid := false}
      return (obsFn% feed) next (.wire bytes)
    if c.nr == 1 then
      let .sending frame _ := next.session.phase | return {next with valid := false}
      let complete := n == Int.ofNat frame.encode.size
      return (obsFn% feed) {next with valid := next.valid && (!complete || next.sentBytes == frame.encode.size)} (.sent complete)
  return obsTail e c next n

private def obs34 (m : Model) (e : Edge) (c : Call) (next : Monitor) (n : Int) : Monitor := Id.run do
  if c.nr == 34 then
    if let .retryTruncate := next.session.phase then return {next with valid := false}
  return obsPeer m e c next n

private def obsRes (m : Model) (e : Edge) (c : Call) (next : Monitor) : Monitor := Id.run do
  let some n := c.result | return next
  if c.nr == 2 && c.args.arg2 == 0x80201 then
    if let .retryTruncate := next.session.phase then return {next with valid := false}
    let name := memory e.before pid1 c.args.arg1.toNat 3
    let emptyFile := (e.after.external.fileSystem.contents.get? 7).any fun
      | .known len _ => len == 0
      | _ => false
    let terminal := match next.session.phase with | .truncating => next | _ => (obsFn% feed) next .fatal
    let valid := terminal.valid && name == some ("/m".toUTF8.push 0) && (n < 0 || emptyFile)
    let next' := {terminal with truncateAttempted := true, retryRemaining := 1000000000, valid}
    return (obsFn% feed) next' (.truncateResult (if n ≥ 0 then .done else if n == -2 then .absent else .retry))
  if let .retryTruncate := next.session.phase then
    if c.nr == 230 then
      let requested := timespec e.before c.args.arg3
      if c.args.arg1 != 1 || c.args.arg2 != 0 || requested != some next.retryRemaining then
        return {next with valid := false}
      if n == 0 then return (obsFn% feed) next .retryWake
      if n != -4 then return {next with retryRemaining := 1000000000}
      let some rest := timespec e.after c.args.arg4 | return {next with valid := false}
      return {next with retryRemaining := rest, valid := next.valid && rest ≤ next.retryRemaining}
  return obs34 m e c next n

private def obsGuard34 (m : Model) (e : Edge) (c : Call) (next : Monitor) : Monitor := Id.run do
  if c.nr == 34 && (e.before.external.fileSystem.contents.get? 7).isSome &&
      (!next.truncateAttempted || (match next.session.phase with | .paused => false | _ => true)) then
    return {next with valid := false}
  return obsRes m e c next

private def obsBody (m : Model) (e : Edge) (c : Call) (next : Monitor) : Monitor := Id.run do
  let file := e.callFile c
  let peer := file.bind (m.vsock.peer e.before)
  let attempt := next.active.bind (next.attempts[·]?)
  if c.tid != pid1 then
    if c.nr == 62 then return {next with valid := false}
    if !attempt.any (fun q => q.child == some c.tid) then return {next with valid := false}
    if c.nr == 1 || c.nr == 20 then
      let engine := ((e.before.external.task? c.tid).bind (fun t => e.before.external.space? t.space)).bind (·.executable) == some 4
      let pipe := file.bind fun f => match f.target with | .pipe p => some p | _ => none
      let valid := attempt.any fun q =>
        pipe.isSome && (if engine then pipe == q.pipes[1]? else pipe == q.pipes[2]? && c.args.arg3 == 1)
      return {next with valid := next.valid && valid}
    return next
  if (c.nr == 57 || c.nr == 293 || c.nr == 61 || c.nr == 62) && attempt.isNone then return {next with valid := false}
  if c.nr == 62 && !attempt.any (fun q => q.kill.isNone && q.waited.isNone && !q.waitFailed &&
      (q.killSleep || q.cleanupNeeded) && c.args.arg2 == 9 && q.child.any (fun t =>
        c.args.arg1 == BitVec.ofNat 64 t.val &&
        (e.before.external.process? t.toProcessId).any (fun p => p.parentThread == some pid1))) then
    return {next with valid := false}
  if c.nr == 1 then
    if let some f := file then
      match f.target with
      | .pipe id =>
        if !attempt.any (fun q => q.pipes[0]? == some id && q.t.isNone) then return {next with valid := false}
      | .file _ =>
        let .writing .. := next.session.phase | return {next with valid := false}
      | _ => if peer.isNone then return {next with valid := false}
  return obsGuard34 m e c next

private theorem obsTail_valid_false (e : Edge) (c : Call) (next : Monitor) (n : Int) (hnv : next.valid = false) :
    (obsTail e c next n).valid = false := by
  unfold obsTail; dsimp only [Id.run, pure, bind]
  apply valid_false_if _ _ _ (feed_valid_false _ _ hnv)
  cases next.active with
  | none => dsimp only; exact fileStep_valid_false next e c n hnv
  | some i =>
    dsimp only
    cases next.attempts[i]? with
    | none => dsimp only; exact fileStep_valid_false next e c n hnv
    | some q => dsimp only; exact requestStep_valid_false next q e c n hnv

private theorem obsPeer_valid_false (m : Model) (e : Edge) (c : Call) (next : Monitor) (n : Int) (hnv : next.valid = false) :
    (obsPeer m e c next n).valid = false := by
  unfold obsPeer; dsimp only [Id.run, pure, bind]
  apply valid_false_if _ _ _ _ (obsTail_valid_false e c next n hnv)
  apply valid_false_if
  · apply valid_false_if _ _ _ hnv
    apply valid_false_if _ _ _ (feed_valid_false _ _ hnv)
    cases returnedBytes e c c.args.arg2 with
    | none => rfl
    | some _ => dsimp only; exact feed_valid_false _ _ hnv
  · apply valid_false_if _ _ _ _ (obsTail_valid_false e c next n hnv)
    cases next.session.phase with
    | sending _ _ => dsimp only; apply feed_valid_false; simp [hnv]
    | _ => rfl

private theorem obs34_valid_false (m : Model) (e : Edge) (c : Call) (next : Monitor) (n : Int) (hnv : next.valid = false) :
    (obs34 m e c next n).valid = false := by
  unfold obs34; dsimp only [Id.run, pure, bind]
  apply valid_false_if _ _ _ _ (obsPeer_valid_false m e c next n hnv)
  cases next.session.phase with
  | retryTruncate => rfl
  | _ => dsimp only; exact obsPeer_valid_false m e c next n hnv

private theorem obsRes_valid_false (m : Model) (e : Edge) (c : Call) (next : Monitor) (hnv : next.valid = false) :
    (obsRes m e c next).valid = false := by
  unfold obsRes; dsimp only [Id.run, pure, bind]
  cases c.result with
  | none => exact hnv
  | some n =>
    dsimp only
    apply valid_false_if
    · cases next.session.phase with
      | retryTruncate => rfl
      | truncating => dsimp only; apply feed_valid_false; simp [hnv]
      | _ => dsimp only; apply feed_valid_false; simp [feed_valid_false _ _ hnv]
    · cases next.session.phase with
      | retryTruncate =>
        dsimp only
        apply valid_false_if _ _ _ _ (obs34_valid_false m e c next n hnv)
        apply valid_false_if _ _ _ rfl
        apply valid_false_if _ _ _ (feed_valid_false _ _ hnv)
        apply valid_false_if
        · exact hnv
        · cases timespec e.after c.args.arg4 with
          | none => rfl
          | some _ => dsimp only; simp [hnv]
      | _ => dsimp only; exact obs34_valid_false m e c next n hnv

private theorem obsGuard34_valid_false (m : Model) (e : Edge) (c : Call) (next : Monitor) (hnv : next.valid = false) :
    (obsGuard34 m e c next).valid = false := by
  unfold obsGuard34; dsimp only [Id.run, pure, bind]
  exact valid_false_if _ _ _ rfl (obsRes_valid_false m e c next hnv)

private theorem obsBody_valid_false (m : Model) (e : Edge) (c : Call) (next : Monitor) (hnv : next.valid = false) :
    (obsBody m e c next).valid = false := by
  unfold obsBody; dsimp only [Id.run, pure, bind]
  apply valid_false_if
  · apply valid_false_if _ _ _ rfl
    apply valid_false_if _ _ _ rfl
    exact valid_false_if _ _ _ (by simp [hnv]) hnv
  · apply valid_false_if _ _ _ rfl
    apply valid_false_if _ _ _ rfl
    apply valid_false_if _ _ _ _ (obsGuard34_valid_false m e c next hnv)
    cases e.callFile c with
    | none => dsimp only; exact obsGuard34_valid_false m e c next hnv
    | some f =>
      dsimp only
      cases f.target with
      | pipe _ => dsimp only; exact valid_false_if _ _ _ rfl (obsGuard34_valid_false m e c next hnv)
      | file _ =>
        dsimp only
        cases next.session.phase with
        | writing _ _ _ => dsimp only; exact obsGuard34_valid_false m e c next hnv
        | _ => rfl
      | _ => dsimp only; exact valid_false_if _ _ _ rfl (obsGuard34_valid_false m e c next hnv)

private theorem observe_eq_stages (m : Model) (a : Monitor) (e : Edge) :
    observe m a e =
      let b := forIn (m := Id) (e.events.filterMap m.vsock.output) a fun op a =>
        match op with
        | .stream id bs =>
          if a.terminalKill || (e.call.bind (e.callFile ·)).bind m.vsock.socketId != some id then
            pure (.yield {a with valid := false})
          else if (e.call.bind (e.callFile ·)).bind (m.vsock.peer e.before) == some (3,5000) then
            pure (.yield (acceptBytes a bs))
          else if (e.call.bind (e.callFile ·)).bind (m.vsock.peer e.before) != some (3,9000) then
            pure (.yield {a with valid := false})
          else pure (.yield a)
        | _ => pure (.yield a)
      let reqs := (m.nsm.observe e).1
      let replies := (m.nsm.observe e).2
      let b' := if !reqs.isEmpty then
          let expected := match b.session.actions.back?, b.session.phase with
            | some (.attest bs), .nsm _ => [bs]
            | _, _ => []
          {b with valid := b.valid && (reqs == expected) && e.call.any (fun call => call.tid == pid1 && call.nr == 16)}
        else b
      let next := forIn (m := Id) replies b' fun raw a => pure (.yield ((obsFn% feed) a (.nsm raw)))
      match e.call with
      | none => next
      | some c => obsBody m e c next := by
  unfold observe
  cases hnsm : m.nsm.observe e with
  | mk reqs replies =>
    cases hc : e.call with
    | none =>
      simp only [Id.run, pure, bind]
      by_cases hreq : (!reqs.isEmpty) = true
      · simp only [hreq, ite_true]; rfl
      · simp only [hreq, Bool.false_eq_true, ite_false]; rfl
    | some c =>
      have hstage (next : Monitor) :
          (Id.run do
            let file := (some c).bind (e.callFile ·)
            let peer := file.bind (m.vsock.peer e.before)
            let attempt := next.active.bind (next.attempts[·]?)
            if c.tid != pid1 then
              if c.nr == 62 then return {next with valid := false}
              if !attempt.any (fun q => q.child == some c.tid) then return {next with valid := false}
              if c.nr == 1 || c.nr == 20 then
                let engine := ((e.before.external.task? c.tid).bind (fun t => e.before.external.space? t.space)).bind (·.executable) == some 4
                let pipe := file.bind fun f => match f.target with | .pipe p => some p | _ => none
                let valid := attempt.any fun q =>
                  pipe.isSome && (if engine then pipe == q.pipes[1]? else pipe == q.pipes[2]? && c.args.arg3 == 1)
                return {next with valid := next.valid && valid}
              return next
            if (c.nr == 57 || c.nr == 293 || c.nr == 61 || c.nr == 62) && attempt.isNone then return {next with valid := false}
            if c.nr == 62 && !attempt.any (fun q => q.kill.isNone && q.waited.isNone && !q.waitFailed &&
                (q.killSleep || q.cleanupNeeded) && c.args.arg2 == 9 && q.child.any (fun t =>
                  c.args.arg1 == BitVec.ofNat 64 t.val &&
                  (e.before.external.process? t.toProcessId).any (fun p => p.parentThread == some pid1))) then
              return {next with valid := false}
            if c.nr == 1 then
              if let some f := file then
                match f.target with
                | .pipe id =>
                  if !attempt.any (fun q => q.pipes[0]? == some id && q.t.isNone) then return {next with valid := false}
                | .file _ =>
                  let .writing .. := next.session.phase | return {next with valid := false}
                | _ => if peer.isNone then return {next with valid := false}
            if c.nr == 34 && (e.before.external.fileSystem.contents.get? 7).isSome && (!next.truncateAttempted || (match next.session.phase with | .paused => false | _ => true)) then
              return {next with valid := false}
            let some n := c.result | return next
            if c.nr == 2 && c.args.arg2 == 0x80201 then
              if let .retryTruncate := next.session.phase then return {next with valid := false}
              let name := memory e.before pid1 c.args.arg1.toNat 3
              let emptyFile := (e.after.external.fileSystem.contents.get? 7).any fun
                | .known len _ => len == 0
                | _ => false
              let terminal := match next.session.phase with | .truncating => next | _ => (obsFn% feed) next .fatal
              let valid := terminal.valid && name == some ("/m".toUTF8.push 0) && (n < 0 || emptyFile)
              let next' := {terminal with truncateAttempted := true, retryRemaining := 1000000000, valid}
              return (obsFn% feed) next' (.truncateResult (if n ≥ 0 then .done else if n == -2 then .absent else .retry))
            if let .retryTruncate := next.session.phase then
              if c.nr == 230 then
                let requested := timespec e.before c.args.arg3
                if c.args.arg1 != 1 || c.args.arg2 != 0 || requested != some next.retryRemaining then
                  return {next with valid := false}
                if n == 0 then return (obsFn% feed) next .retryWake
                if n != -4 then return {next with retryRemaining := 1000000000}
                let some rest := timespec e.after c.args.arg4 | return {next with valid := false}
                return {next with retryRemaining := rest, valid := next.valid && rest ≤ next.retryRemaining}
            if c.nr == 34 then
              if let .retryTruncate := next.session.phase then return {next with valid := false}
            if peer == some (3,5000) then
              if c.nr == 0 then
                if n == -4 then return next
                if n ≤ 0 then return (obsFn% feed) next .eof
                let some bytes := returnedBytes e c c.args.arg2 | return {next with valid := false}
                return (obsFn% feed) next (.wire bytes)
              if c.nr == 1 then
                let .sending frame _ := next.session.phase | return {next with valid := false}
                let complete := n == Int.ofNat frame.encode.size
                return (obsFn% feed) {next with valid := next.valid && (!complete || next.sentBytes == frame.encode.size)} (.sent complete)
            if c.nr == 318 then
              return (obsFn% feed) next (.draw ((returnedBytes e c c.args.arg1).getD .empty))
            if let some i := next.active then
              if let some q := next.attempts[i]? then return (obsFn% requestStep) next q e c n
            return (obsFn% fileStep) next e c n) = obsBody m e c next := by
        have hTail (n : Int) :
            (do
              if c.nr == 318 then
                return (obsFn% feed) next (.draw ((returnedBytes e c c.args.arg1).getD .empty))
              if let some i := next.active then
                if let some q := next.attempts[i]? then return (obsFn% requestStep) next q e c n
              return (obsFn% fileStep) next e c n : Id Monitor) = pure (obsTail e c next n) := rfl
        have hPeer (n : Int) :
            (do
              if ((some c).bind (e.callFile ·)).bind (m.vsock.peer e.before) == some (3,5000) then
                if c.nr == 0 then
                  if n == -4 then return next
                  if n ≤ 0 then return (obsFn% feed) next .eof
                  let some bytes := returnedBytes e c c.args.arg2 | return {next with valid := false}
                  return (obsFn% feed) next (.wire bytes)
                if c.nr == 1 then
                  let .sending frame _ := next.session.phase | return {next with valid := false}
                  let complete := n == Int.ofNat frame.encode.size
                  return (obsFn% feed) {next with valid := next.valid && (!complete || next.sentBytes == frame.encode.size)} (.sent complete)
              if c.nr == 318 then
                return (obsFn% feed) next (.draw ((returnedBytes e c c.args.arg1).getD .empty))
              if let some i := next.active then
                if let some q := next.attempts[i]? then return (obsFn% requestStep) next q e c n
              return (obsFn% fileStep) next e c n : Id Monitor) = pure (obsPeer m e c next n) := by
          rw [hTail n]; rfl
        have h34 (n : Int) :
            (do
              if c.nr == 34 then
                if let .retryTruncate := next.session.phase then return {next with valid := false}
              if ((some c).bind (e.callFile ·)).bind (m.vsock.peer e.before) == some (3,5000) then
                if c.nr == 0 then
                  if n == -4 then return next
                  if n ≤ 0 then return (obsFn% feed) next .eof
                  let some bytes := returnedBytes e c c.args.arg2 | return {next with valid := false}
                  return (obsFn% feed) next (.wire bytes)
                if c.nr == 1 then
                  let .sending frame _ := next.session.phase | return {next with valid := false}
                  let complete := n == Int.ofNat frame.encode.size
                  return (obsFn% feed) {next with valid := next.valid && (!complete || next.sentBytes == frame.encode.size)} (.sent complete)
              if c.nr == 318 then
                return (obsFn% feed) next (.draw ((returnedBytes e c c.args.arg1).getD .empty))
              if let some i := next.active then
                if let some q := next.attempts[i]? then return (obsFn% requestStep) next q e c n
              return (obsFn% fileStep) next e c n : Id Monitor) = pure (obs34 m e c next n) := by
          rw [hPeer n]; rfl
        have hRes :
            (do
              let some n := c.result | return next
              if c.nr == 2 && c.args.arg2 == 0x80201 then
                if let .retryTruncate := next.session.phase then return {next with valid := false}
                let name := memory e.before pid1 c.args.arg1.toNat 3
                let emptyFile := (e.after.external.fileSystem.contents.get? 7).any fun
                  | .known len _ => len == 0
                  | _ => false
                let terminal := match next.session.phase with | .truncating => next | _ => (obsFn% feed) next .fatal
                let valid := terminal.valid && name == some ("/m".toUTF8.push 0) && (n < 0 || emptyFile)
                let next' := {terminal with truncateAttempted := true, retryRemaining := 1000000000, valid}
                return (obsFn% feed) next' (.truncateResult (if n ≥ 0 then .done else if n == -2 then .absent else .retry))
              if let .retryTruncate := next.session.phase then
                if c.nr == 230 then
                  let requested := timespec e.before c.args.arg3
                  if c.args.arg1 != 1 || c.args.arg2 != 0 || requested != some next.retryRemaining then
                    return {next with valid := false}
                  if n == 0 then return (obsFn% feed) next .retryWake
                  if n != -4 then return {next with retryRemaining := 1000000000}
                  let some rest := timespec e.after c.args.arg4 | return {next with valid := false}
                  return {next with retryRemaining := rest, valid := next.valid && rest ≤ next.retryRemaining}
              if c.nr == 34 then
                if let .retryTruncate := next.session.phase then return {next with valid := false}
              if ((some c).bind (e.callFile ·)).bind (m.vsock.peer e.before) == some (3,5000) then
                if c.nr == 0 then
                  if n == -4 then return next
                  if n ≤ 0 then return (obsFn% feed) next .eof
                  let some bytes := returnedBytes e c c.args.arg2 | return {next with valid := false}
                  return (obsFn% feed) next (.wire bytes)
                if c.nr == 1 then
                  let .sending frame _ := next.session.phase | return {next with valid := false}
                  let complete := n == Int.ofNat frame.encode.size
                  return (obsFn% feed) {next with valid := next.valid && (!complete || next.sentBytes == frame.encode.size)} (.sent complete)
              if c.nr == 318 then
                return (obsFn% feed) next (.draw ((returnedBytes e c c.args.arg1).getD .empty))
              if let some i := next.active then
                if let some q := next.attempts[i]? then return (obsFn% requestStep) next q e c n
              return (obsFn% fileStep) next e c n : Id Monitor) = pure (obsRes m e c next) := by
          unfold obsRes
          cases c.result with
          | none => rfl
          | some n =>
            dsimp (config := { beta := false, zeta := false }) only [Id.run]
            refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
            rw [h34 n]
        have hG34 :
            (do
              if c.nr == 34 && (e.before.external.fileSystem.contents.get? 7).isSome && (!next.truncateAttempted || (match next.session.phase with | .paused => false | _ => true)) then
                return {next with valid := false}
              let some n := c.result | return next
              if c.nr == 2 && c.args.arg2 == 0x80201 then
                if let .retryTruncate := next.session.phase then return {next with valid := false}
                let name := memory e.before pid1 c.args.arg1.toNat 3
                let emptyFile := (e.after.external.fileSystem.contents.get? 7).any fun
                  | .known len _ => len == 0
                  | _ => false
                let terminal := match next.session.phase with | .truncating => next | _ => (obsFn% feed) next .fatal
                let valid := terminal.valid && name == some ("/m".toUTF8.push 0) && (n < 0 || emptyFile)
                let next' := {terminal with truncateAttempted := true, retryRemaining := 1000000000, valid}
                return (obsFn% feed) next' (.truncateResult (if n ≥ 0 then .done else if n == -2 then .absent else .retry))
              if let .retryTruncate := next.session.phase then
                if c.nr == 230 then
                  let requested := timespec e.before c.args.arg3
                  if c.args.arg1 != 1 || c.args.arg2 != 0 || requested != some next.retryRemaining then
                    return {next with valid := false}
                  if n == 0 then return (obsFn% feed) next .retryWake
                  if n != -4 then return {next with retryRemaining := 1000000000}
                  let some rest := timespec e.after c.args.arg4 | return {next with valid := false}
                  return {next with retryRemaining := rest, valid := next.valid && rest ≤ next.retryRemaining}
              if c.nr == 34 then
                if let .retryTruncate := next.session.phase then return {next with valid := false}
              if ((some c).bind (e.callFile ·)).bind (m.vsock.peer e.before) == some (3,5000) then
                if c.nr == 0 then
                  if n == -4 then return next
                  if n ≤ 0 then return (obsFn% feed) next .eof
                  let some bytes := returnedBytes e c c.args.arg2 | return {next with valid := false}
                  return (obsFn% feed) next (.wire bytes)
                if c.nr == 1 then
                  let .sending frame _ := next.session.phase | return {next with valid := false}
                  let complete := n == Int.ofNat frame.encode.size
                  return (obsFn% feed) {next with valid := next.valid && (!complete || next.sentBytes == frame.encode.size)} (.sent complete)
              if c.nr == 318 then
                return (obsFn% feed) next (.draw ((returnedBytes e c c.args.arg1).getD .empty))
              if let some i := next.active then
                if let some q := next.attempts[i]? then return (obsFn% requestStep) next q e c n
              return (obsFn% fileStep) next e c n : Id Monitor) = pure (obsGuard34 m e c next) := by
          unfold obsGuard34
          dsimp (config := { beta := false, zeta := false }) only [Id.run]
          refine ite_congr rfl (fun _ => rfl) (fun _ => hRes)
        dsimp (config := { beta := false }) only [Id.run]
        rw [hG34]; rfl
      by_cases hreq : (!reqs.isEmpty) = true
      · simp only [hreq, ite_true]; exact hstage _
      · simp only [hreq, Bool.false_eq_true, ite_false]; exact hstage _

theorem observe_valid_false (m : Model) (a : Monitor) (e : Edge) (hf : a.valid = false) :
    (observe m a e).valid = false := by
  rw [observe_eq_stages]
  dsimp only
  generalize hout : forIn (m := Id) (e.events.filterMap m.vsock.output) a _ = b
  have hb : b.valid = false := by
    rw [← hout]
    apply forIn_valid_false _ _ _ hf
    intro ev cur hcur
    cases ev <;> dsimp only [pure]
    all_goals repeat' first
      | with_reducible apply branch_validFalse
      | exact hcur
      | rfl
      | exact acceptBytes_valid_false _ _ hcur
  have hb' : (if !(m.nsm.observe e).1.isEmpty then
      {b with valid := b.valid && ((m.nsm.observe e).1 == match b.session.actions.back?, b.session.phase with | some (.attest bs), .nsm _ => [bs] | _, _ => []) && e.call.any (fun call => call.tid == pid1 && call.nr == 16)}
    else b).valid = false := by
    split
    · simp [hb]
    · exact hb
  generalize hnsm : forIn (m := Id) (m.nsm.observe e).2 _ _ = next
  have hnext : next.valid = false := by
    rw [← hnsm]
    exact forIn_valid_false _ _ _ hb' (fun _ cur hcur => feed_valid_false _ _ hcur)
  cases e.call with
  | none => exact hnext
  | some c => exact obsBody_valid_false m e c next hnext

theorem monAt_valid_prefix (m : Model) (h tail : List Edge)
    (hv : (monAt m (h ++ tail)).valid = true) : (monAt m h).valid = true := by
  have fold_false : ∀ (es : List Edge) (a : Monitor), a.valid = false →
      (es.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) a).valid = false := by
    intro es
    induction es with
    | nil => intro a ha; exact ha
    | cons e rest ih =>
      intro a ha
      exact ih _ (observe_valid_false m a e ha)
  cases ha : (monAt m h).valid with
  | true => rfl
  | false =>
    have hf : (monAt m (h ++ tail)).valid = false := by
      simp only [monAt, monitor, List.foldl_append]
      exact fold_false tail (monAt m h) ha
    rw [hv] at hf; cases hf

end ValidMono

/-! ## Silence when `e.call = none` and `m.nsm.observe e = ([], [])` -/

private theorem vsock_loop_call_none (m : Model) (e_before : KernelState) (ops : List SocketOp) (a : Monitor)
    (hvalid : (forIn (m := Id) ops a fun op a =>
      match op with
      | .stream id bs =>
        if a.terminalKill || (none : Option OpenFile).bind m.vsock.socketId != some id then
          pure (.yield {a with valid := false})
        else if (none : Option OpenFile).bind (m.vsock.peer e_before) == some (3, 5000) then
          pure (.yield (acceptBytes a bs))
        else if (none : Option OpenFile).bind (m.vsock.peer e_before) != some (3, 9000) then
          pure (.yield {a with valid := false})
        else pure (.yield a)
      | _ => pure (.yield a)).valid = true) :
    (forIn (m := Id) ops a fun op a =>
      match op with
      | .stream id bs =>
        if a.terminalKill || (none : Option OpenFile).bind m.vsock.socketId != some id then
          pure (.yield {a with valid := false})
        else if (none : Option OpenFile).bind (m.vsock.peer e_before) == some (3, 5000) then
          pure (.yield (acceptBytes a bs))
        else if (none : Option OpenFile).bind (m.vsock.peer e_before) != some (3, 9000) then
          pure (.yield {a with valid := false})
        else pure (.yield a)
      | _ => pure (.yield a)) = a := by
  induction ops generalizing a with
  | nil => rfl
  | cons op rest ih =>
    rw [List.forIn_cons] at hvalid ⊢
    cases op with
    | stream id bs =>
      have hcond : (a.terminalKill || (none : Option OpenFile).bind m.vsock.socketId != some id) = true := by
        simp
      simp only [hcond, ite_true, pure_bind] at hvalid
      have hbad : (forIn (m := Id) rest {a with valid := false} fun (op : SocketOp) a =>
        match op with
        | .stream id bs =>
          if a.terminalKill || (none : Option OpenFile).bind m.vsock.socketId != some id then
            pure (.yield {a with valid := false})
          else if (none : Option OpenFile).bind (m.vsock.peer e_before) == some (3, 5000) then
            pure (.yield (acceptBytes a bs))
          else if (none : Option OpenFile).bind (m.vsock.peer e_before) != some (3, 9000) then
            pure (.yield {a with valid := false})
          else pure (.yield a)
        | _ => pure (.yield a)).valid = false := by
        apply forIn_valid_false _ _ _ rfl
        intro ev cur hcur
        cases ev <;> dsimp only [pure]
        all_goals repeat' first
          | with_reducible apply branch_validFalse
          | exact hcur
          | rfl
          | exact acceptBytes_valid_false _ _ hcur
      rw [hbad] at hvalid; cases hvalid
    | _ =>
      exact ih a hvalid

theorem observe_silent_call_none {m : Model} {a : Monitor} {e : Edge}
    (noCall : e.call = none) (ns : m.nsm.observe e = ([], []))
    (hv : (observe m a e).valid = true) : observe m a e = a := by
  have obsEq : observe m a e =
      forIn (m := Id) (e.events.filterMap m.vsock.output) a fun op a =>
        match op with
        | .stream id bs =>
          if a.terminalKill || (none : Option OpenFile).bind m.vsock.socketId != some id then
            pure (.yield {a with valid := false})
          else if (none : Option OpenFile).bind (m.vsock.peer e.before) == some (3, 5000) then
            pure (.yield (acceptBytes a bs))
          else if (none : Option OpenFile).bind (m.vsock.peer e.before) != some (3, 9000) then
            pure (.yield {a with valid := false})
          else pure (.yield a)
        | _ => pure (.yield a) := by
    unfold observe
    rw [noCall, ns]
    rfl
  rw [obsEq] at hv ⊢
  exact vsock_loop_call_none m e.before (e.events.filterMap m.vsock.output) a hv

theorem monAt_snoc_silent {m : Model} {h : List Edge} {e : Edge}
    (noCall : e.call = none) (ns : m.nsm.observe e = ([], []))
    (hv : (monAt m (h ++ [e])).valid = true) :
    monAt m (h ++ [e]) = {monAt m h with pos := (monAt m h).pos + 1} := by
  have hstep : monAt m (h ++ [e]) = {observe m (monAt m h) e with pos := (monAt m h).pos + 1} := by
    simp [monAt, monitor, List.foldl_append]
  rw [hstep] at hv ⊢
  rw [observe_silent_call_none noCall ns hv]

/-! ## Inductive monitor invariants for `.starting` -/

def IsTerminalPhase : Phase → Prop
  | .truncating | .retryTruncate | .paused => True
  | _ => False

def IsBasePrePhase : Phase → Prop
  | .attest | .drawing .. | .nsm .. | .load .. | .creating .. | .weights .. | .writing .. | .ready .. => True
  | _ => False

def IsPreRequestPhase : Phase → Prop
  | .attest | .drawing .. | .nsm .. | .load .. | .creating .. | .weights .. | .writing .. | .ready .. => True
  | .sending f _ => f.kind ≠ 0x82
  | _ => False

structure MonInv (a : Monitor) : Prop where
  trunc : a.truncateAttempted = true → IsTerminalPhase a.session.phase
  preNone : IsPreRequestPhase a.session.phase → a.active = none
  waitingKind : ∀ keys i r f, a.session.phase = .waitingToReply keys i r f → f.kind = 0x82
  sendingNext : ∀ f next, a.session.phase = .sending f next → IsBasePrePhase next ∨ next = .paused
  starting : ∀ keys i, a.session.phase = .starting keys i →
    a.active = some i ∧
    ∃ q, a.attempts[i]? = some q ∧
      q.child = none ∧ q.emittedReply = none ∧ q.t = none ∧ q.waited = none

section MonInvProof
set_option maxRecDepth 8192

private def SessionInv (s : Session) : Prop :=
  (∀ keys i r f, s.phase = .waitingToReply keys i r f → f.kind = 0x82) ∧
  (∀ f next, s.phase = .sending f next → IsBasePrePhase next ∨ next = .paused)

private theorem pause_sessionInv (s : Session) : SessionInv ((sessionFn% pause) s) := by
  unfold_session pause
  exact ⟨(by intro _ _ _ _ h; cases h), (by intro _ _ h; cases h)⟩

private theorem sealBeforeSleep_sessionInv (s : Session) (ks i r e o) :
    SessionInv ((sessionFn% sealBeforeSleep) s ks i r e o) := by
  unfold_session sealBeforeSleep
  cases h : sealRep ks i (frameOf e o) with
  | none => exact pause_sessionInv s
  | some f =>
    refine ⟨?_, (by intro _ _ h'; cases h')⟩
    intro _ _ _ f' h'; cases h'
    exact sealRep_kind h

private theorem sealBeforeSleep_not_start_pre (s : Session) (ks i r e o) :
    (∀ keys idx, ((sessionFn% sealBeforeSleep) s ks i r e o).phase ≠ .starting keys idx) ∧
    ¬ IsPreRequestPhase ((sessionFn% sealBeforeSleep) s ks i r e o).phase := by
  unfold_session sealBeforeSleep
  cases sealRep ks i (frameOf e o) with
  | none =>
    unfold_session pause
    exact ⟨(by intro _ _ h; cases h), (by intro h; exact h)⟩
  | some f =>
    unfold_session emit
    exact ⟨(by intro _ _ h; cases h), (by intro h; exact h)⟩

private theorem noChild_sessionInv (s : Session) (ks i r) :
    SessionInv ((sessionFn% noChild) s ks i r) :=
  sealBeforeSleep_sessionInv ..

private theorem noChild_not_start_pre (s : Session) (ks i r) :
    (∀ keys idx, ((sessionFn% noChild) s ks i r).phase ≠ .starting keys idx) ∧
    ¬ IsPreRequestPhase ((sessionFn% noChild) s ks i r).phase :=
  sealBeforeSleep_not_start_pre ..

private theorem dispatch_sessionInv (s : Session) (f : Frame)
    (hread : (sessionFn% reading) s.phase = true) :
    SessionInv ((sessionFn% dispatch) s f) ∧
    (IsTerminalPhase s.phase → IsTerminalPhase ((sessionFn% dispatch) s f).phase) := by
  have hbase : IsBasePrePhase s.phase := by
    unfold_session reading at hread
    cases hp : s.phase <;> simp [hp] at hread ⊢ <;> trivial
  have hnotTerm : ¬ IsTerminalPhase s.phase := by
    unfold_session reading at hread
    cases hp : s.phase <;> simp [hp] at hread ⊢ <;> simp [IsTerminalPhase]
  refine ⟨?_, fun ht => (hnotTerm ht).elim⟩
  unfold_session dispatch
  split
  all_goals try split
  all_goals try unfold_session rejectLoad
  all_goals try unfold_session sendFrame
  all_goals try unfold_session emit
  all_goals try unfold_session pause
  all_goals
    exact ⟨(by intro _ _ _ _ h; cases h), (by
      intro _ _ h; cases h
      try first | exact .inr rfl | exact .inl hbase | exact .inl trivial)⟩

private theorem drain_preserves (k : Nat) (s : Session) (hinv : SessionInv s) :
    SessionInv ((sessionFn% drain) k s) ∧
    (IsTerminalPhase s.phase → IsTerminalPhase ((sessionFn% drain) k s).phase) ∧
    ((∃ keys i, s.phase = .starting keys i) → ((sessionFn% drain) k s).phase = s.phase) ∧
    (IsPreRequestPhase ((sessionFn% drain) k s).phase → IsPreRequestPhase s.phase) ∧
    ((∃ keys i, ((sessionFn% drain) k s).phase = .starting keys i) →
      (∃ keys i, s.phase = .starting keys i) ∨ IsPreRequestPhase s.phase) := by
  induction k generalizing s with
  | zero =>
    exact ⟨hinv, id, fun _ => rfl, id, fun h => .inl h⟩
  | succ k ih =>
    unfold_session drain
    dsimp only [Id.run, pure, bind]
    by_cases hcond : (!(sessionFn% reading) s.phase || decide (s.pending.size < 8)) = true
    · rw [ite_eq_left hcond]
      exact ⟨hinv, id, fun _ => rfl, id, fun h => .inl h⟩
    · rw [ite_eq_right hcond]
      have hread : (sessionFn% reading) s.phase = true := by
        cases hr : (sessionFn% reading) s.phase
        · simp [hr] at hcond
        · rfl
      have hpreS : IsPreRequestPhase s.phase := by
        unfold_session reading at hread
        cases hp : s.phase <;> simp [hp] at hread ⊢ <;> trivial
      have hnotStart : ¬ ∃ keys i, s.phase = .starting keys i := by
        rintro ⟨keys, i, hp⟩; rw [hp] at hread; cases hread
      split
      · refine ⟨pause_sessionInv _, fun _ => trivial, fun h => (hnotStart h).elim, ?_, ?_⟩
        · intro hp; unfold_session pause at hp; exact hp.elim
        · rintro ⟨_, _, hp⟩; unfold_session pause at hp; cases hp
      · split
        · exact ⟨hinv, id, fun _ => rfl, id, fun h => .inl h⟩
        · have hdisp := dispatch_sessionInv
            {s with pending := s.pending.extract (8 + Hpke.fromBE (s.pending.extract 4 8)) s.pending.size}
            ⟨s.pending[3]!, s.pending.extract 8 (8 + Hpke.fromBE (s.pending.extract 4 8))⟩ hread
          have hrest := ih _ hdisp.1
          exact ⟨hrest.1, fun ht => hrest.2.1 (hdisp.2 ht), fun h => (hnotStart h).elim,
            fun _ => hpreS, fun _ => .inr hpreS⟩

private theorem advance_facts (s : Session) (input : Input) (hinv : SessionInv s) :
    SessionInv ((sessionFn% advance) s input) ∧
    (IsTerminalPhase s.phase → IsTerminalPhase ((sessionFn% advance) s input).phase) ∧
    ((∃ keys i, ((sessionFn% advance) s input).phase = .starting keys i) →
      ((sessionFn% advance) s input).phase = s.phase) ∧
    (IsPreRequestPhase ((sessionFn% advance) s input).phase →
      IsPreRequestPhase s.phase ∨
      (∃ f next, s.phase = .sending f next ∧ f.kind = 0x82 ∧ input = .sent true)) := by
  have noSendNoWait : ∀ {t : Session},
      (∀ keys i r f, t.phase ≠ .waitingToReply keys i r f) →
      (∀ f next, t.phase ≠ .sending f next) → SessionInv t :=
    fun hw hs => ⟨fun _ _ _ _ h => (hw _ _ _ _ h).elim, fun _ _ h => (hs _ _ h).elim⟩
  unfold_session advance
  split
  case h_1 | h_2 =>
    unfold_session emit
    exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
      fun _ => trivial, (by rintro ⟨_, _, h⟩; cases h), (by intro h; exact h.elim)⟩
  case h_3 =>
    unfold_session emit
    exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
      fun _ => trivial, (by rintro ⟨_, _, h⟩; cases h), (by intro h; exact h.elim)⟩
  case h_4 =>
    unfold_session emit
    exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
      fun _ => trivial, (by rintro ⟨_, _, h⟩; cases h), (by intro h; exact h.elim)⟩
  case h_5 | h_6 | h_7 =>
    exact ⟨hinv, id, fun _ => rfl, .inl⟩
  case h_8 | h_9 =>
    exact ⟨pause_sessionInv s, fun _ => trivial,
      (by rintro ⟨_, _, h⟩; unfold_session pause at h; cases h),
      (by intro h; unfold_session pause at h; exact h.elim)⟩
  case h_10 =>
    rename_i f next hp
    have hnext := hinv.2 f next hp
    rcases hnext with hbase | rfl
    · cases next
      all_goals first
        | exact hbase.elim
        | (refine ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
              fun ht => by rw [hp] at ht; exact ht.elim,
              (by rintro ⟨_, _, h⟩; cases h), fun _ => ?_⟩
           by_cases hk : f.kind = 0x82
           · exact .inr ⟨f, _, hp, hk, rfl⟩
           · exact .inl (by rw [hp]; exact hk))
    · exact ⟨pause_sessionInv _, fun _ => trivial,
        (by rintro ⟨_, _, h⟩; unfold_session pause at h; cases h),
        (by intro h; unfold_session pause at h; exact h.elim)⟩
  case h_11 =>
    exact ⟨pause_sessionInv s, fun _ => trivial,
      (by rintro ⟨_, _, h⟩; unfold_session pause at h; cases h),
      (by intro h; unfold_session pause at h; exact h.elim)⟩
  case h_12 =>
    exact ⟨hinv, id, fun _ => rfl, .inl⟩
  case h_13 =>
    rename_i challenge attempt sk hp
    split
    · exact ⟨pause_sessionInv s, fun _ => trivial,
        (by rintro ⟨_, _, h⟩; unfold_session pause at h; cases h),
        (by intro h; unfold_session pause at h; exact h.elim)⟩
    · split
      · unfold_session emit
        exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
          fun ht => by rw [hp] at ht; exact ht.elim,
          (by rintro ⟨_, _, h⟩; cases h), fun _ => .inl (by rw [hp]; trivial)⟩
      · split
        · exact ⟨pause_sessionInv s, fun _ => trivial,
            (by rintro ⟨_, _, h⟩; unfold_session pause at h; cases h),
            (by intro h; unfold_session pause at h; exact h.elim)⟩
        · exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
            fun ht => by rw [hp] at ht; exact ht.elim,
            (by rintro ⟨_, _, h⟩; cases h), fun _ => .inl (by rw [hp]; trivial)⟩
  case h_14 =>
    rename_i sk raw hp
    split
    · unfold_session sendFrame; unfold_session emit
      exact ⟨⟨(by intro _ _ _ _ h; cases h), (by intro _ _ h; cases h; exact .inl trivial)⟩,
        fun ht => by rw [hp] at ht; exact ht.elim,
        (by rintro ⟨_, _, h⟩; cases h), fun _ => .inl (by rw [hp]; trivial)⟩
    · exact ⟨pause_sessionInv s, fun _ => trivial,
        (by rintro ⟨_, _, h⟩; unfold_session pause at h; cases h),
        (by intro h; unfold_session pause at h; exact h.elim)⟩
  case h_15 =>
    rename_i kw keys hp
    exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
      fun ht => by rw [hp] at ht; exact ht.elim,
      (by rintro ⟨_, _, h⟩; cases h), fun _ => .inl (by rw [hp]; trivial)⟩
  case h_16 =>
    rename_i kw keys j hp
    split
    · exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
        fun ht => by rw [hp] at ht; exact ht.elim,
        (by rintro ⟨_, _, h⟩; cases h), fun _ => .inl (by rw [hp]; trivial)⟩
    · split
      · unfold_session sendFrame; unfold_session emit
        exact ⟨⟨(by intro _ _ _ _ h; cases h), (by intro _ _ h; cases h; exact .inl trivial)⟩,
          fun ht => by rw [hp] at ht; exact ht.elim,
          (by rintro ⟨_, _, h⟩; cases h), fun _ => .inl (by rw [hp]; trivial)⟩
      · unfold_session rejectLoad; unfold_session sendFrame; unfold_session emit
        exact ⟨⟨(by intro _ _ _ _ h; cases h), (by intro _ _ h; cases h; exact .inr rfl)⟩,
          fun ht => by rw [hp] at ht; exact ht.elim,
          (by rintro ⟨_, _, h⟩; cases h), fun _ => .inl (by rw [hp]; trivial)⟩
  case h_17 =>
    rename_i kw keys hp
    unfold_session rejectLoad; unfold_session sendFrame; unfold_session emit
    exact ⟨⟨(by intro _ _ _ _ h; cases h), (by intro _ _ h; cases h; exact .inr rfl)⟩,
      fun ht => by rw [hp] at ht; exact ht.elim,
      (by rintro ⟨_, _, h⟩; cases h), fun _ => .inl (by rw [hp]; trivial)⟩
  case h_18 =>
    rename_i kw keys j hp
    unfold_session rejectLoad; unfold_session sendFrame; unfold_session emit
    exact ⟨⟨(by intro _ _ _ _ h; cases h), (by intro _ _ h; cases h; exact .inr rfl)⟩,
      fun ht => by rw [hp] at ht; exact ht.elim,
      (by rintro ⟨_, _, h⟩; cases h), fun _ => .inl (by rw [hp]; trivial)⟩
  case h_19 =>
    rename_i keys i t hp
    split
    · unfold_session emit
      exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
        fun ht => by rw [hp] at ht; exact ht.elim,
        (by rintro ⟨_, _, h⟩; cases h), (by intro h; exact h.elim)⟩
    · exact ⟨pause_sessionInv s, fun _ => trivial,
        (by rintro ⟨_, _, h⟩; unfold_session pause at h; cases h),
        (by intro h; unfold_session pause at h; exact h.elim)⟩
  case h_20 =>
    rename_i keys i t hp
    split
    · exact ⟨noChild_sessionInv .., fun ht => by rw [hp] at ht; exact ht.elim,
        (by rintro ⟨k, idx, h⟩; exact ((noChild_not_start_pre ..).1 k idx h).elim),
        fun h => ((noChild_not_start_pre ..).2 h).elim⟩
    · exact ⟨pause_sessionInv s, fun _ => trivial,
        (by rintro ⟨_, _, h⟩; unfold_session pause at h; cases h),
        (by intro h; unfold_session pause at h; exact h.elim)⟩
  case h_21 =>
    rename_i keys i _ replyAt hp
    exact ⟨noChild_sessionInv .., fun ht => by rw [hp] at ht; exact ht.elim,
      (by rintro ⟨k, idx, h⟩; exact ((noChild_not_start_pre ..).1 k idx h).elim),
      fun h => ((noChild_not_start_pre ..).2 h).elim⟩
  case h_22 =>
    rename_i keys i killAt replyAt hp
    unfold_session emit
    exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
      fun ht => by rw [hp] at ht; exact ht.elim,
      (by rintro ⟨_, _, h⟩; cases h), (by intro h; exact h.elim)⟩
  case h_23 =>
    rename_i keys i killAt replyAt now hp
    split
    · exact ⟨hinv, id, fun _ => rfl, .inl⟩
    · unfold_session emit
      exact ⟨noSendNoWait (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h),
        fun ht => by rw [hp] at ht; exact ht.elim,
        (by rintro ⟨_, _, h⟩; cases h), (by intro h; exact h.elim)⟩
  case h_24 =>
    rename_i keys i replyAt status marker out hp
    exact ⟨sealBeforeSleep_sessionInv .., fun ht => by rw [hp] at ht; exact ht.elim,
      (by rintro ⟨k, idx, h⟩; exact ((sealBeforeSleep_not_start_pre ..).1 k idx h).elim),
      fun h => ((sealBeforeSleep_not_start_pre ..).2 h).elim⟩
  case h_25 =>
    rename_i keys i replyAt f now hp
    split
    · exact ⟨hinv, id, fun _ => rfl, .inl⟩
    · unfold_session sendFrame; unfold_session emit
      have hfk : f.kind = 0x82 := hinv.1 keys i replyAt f hp
      refine ⟨⟨(by intro _ _ _ _ h; cases h), (by
        intro _ next h; cases h
        split
        · exact .inr rfl
        · exact .inl trivial)⟩,
        fun ht => by rw [hp] at ht; exact ht.elim,
        (by rintro ⟨_, _, h⟩; cases h),
        fun h => by change f.kind ≠ 0x82 at h; exact (h hfk).elim⟩
  case h_26 | h_27 =>
    exact ⟨pause_sessionInv s, fun _ => trivial,
      (by rintro ⟨_, _, h⟩; unfold_session pause at h; cases h),
      (by intro h; unfold_session pause at h; exact h.elim)⟩
  case h_28 =>
    exact ⟨hinv, id, fun _ => rfl, .inl⟩

private theorem step_facts (s : Session) (input : Input) (hinv : SessionInv s) :
    SessionInv (Spec.Gate.step s input) ∧
    (IsTerminalPhase s.phase → IsTerminalPhase (Spec.Gate.step s input).phase) ∧
    (IsPreRequestPhase (Spec.Gate.step s input).phase →
      IsPreRequestPhase s.phase ∨
      (∃ f next, s.phase = .sending f next ∧ f.kind = 0x82 ∧ input = .sent true)) ∧
    (∀ keys i, (Spec.Gate.step s input).phase = .starting keys i →
      s.phase = .starting keys i ∨
      IsPreRequestPhase s.phase ∨
      (∃ f next, s.phase = .sending f next ∧ f.kind = 0x82 ∧ input = .sent true)) := by
  unfold Spec.Gate.step
  obtain ⟨haInv, haTerm, haStart, haPre⟩ := advance_facts s input hinv
  obtain ⟨hdInv, hdTerm, hdStartEq, hdPre, hdStart⟩ := drain_preserves _ _ haInv
  refine ⟨hdInv, fun ht => hdTerm (haTerm ht), fun hp => haPre (hdPre hp), ?_⟩
  intro keys i hs
  rcases hdStart ⟨keys, i, hs⟩ with ⟨k', i', ha⟩ | hpreA
  · have hsame : ((sessionFn% drain) _ ((sessionFn% advance) s input)).phase =
        ((sessionFn% advance) s input).phase := hdStartEq ⟨k', i', ha⟩
    have ha' : ((sessionFn% advance) s input).phase = .starting keys i := hsame.symm.trans hs
    exact .inl ((haStart ⟨keys, i, ha'⟩).symm.trans ha')
  · exact .inr (haPre hpreA)

private theorem feed_finish_monInv (a b : Monitor) (input : Input) (hinv : MonInv a)
    (hbSess : b.session = Spec.Gate.step a.session input)
    (hbTrunc : b.truncateAttempted = a.truncateAttempted)
    (hbPre : (IsPreRequestPhase a.session.phase ∨
      ∃ f next, a.session.phase = .sending f next ∧ f.kind = 0x82 ∧ input = .sent true) →
      b.active = none)
    (hbStart : ∀ keys i, a.session.phase = .starting keys i →
      b.active = a.active ∧ b.attempts = a.attempts) :
    (match (Spec.Gate.step a.session input).phase with
     | .starting _ i =>
       if b.active.isNone then
         if i != a.attempts.size then {b with valid := false}
         else {b with active := some i, attempts := a.attempts.push {beginAt := a.pos}}
       else b
     | _ => b).valid = true →
    MonInv (match (Spec.Gate.step a.session input).phase with
     | .starting _ i =>
       if b.active.isNone then
         if i != a.attempts.size then {b with valid := false}
         else {b with active := some i, attempts := a.attempts.push {beginAt := a.pos}}
       else b
     | _ => b) := by
  obtain ⟨hsInv, hsTerm, hsPre, hsStart⟩ := step_facts a.session input ⟨hinv.waitingKind, hinv.sendingNext⟩
  cases hph : (Spec.Gate.step a.session input).phase with
  | starting keys i =>
    rcases hsStart keys i hph with wasStart | hpre | hsent
    · obtain ⟨hact, hatt⟩ := hbStart keys i wasStart
      obtain ⟨hactA, q, hq, hch, hrep, ht, hw⟩ := hinv.starting keys i wasStart
      have hnotNone : b.active.isNone = false := by rw [hact, hactA]; rfl
      simp only [hnotNone, Bool.false_eq_true, ite_false]
      intro _
      refine ⟨fun ht' => hbSess ▸ hsTerm (hinv.trunc (hbTrunc ▸ ht')),
        fun hpre' => by rw [hbSess, hph] at hpre'; exact hpre'.elim,
        fun _ _ _ _ h => hsInv.1 _ _ _ _ (hbSess ▸ h),
        fun _ _ h => hsInv.2 _ _ (hbSess ▸ h),
        fun keys' i' h => ?_⟩
      rw [hbSess, hph] at h; cases h
      exact ⟨hact.trans hactA, q, hatt ▸ hq, hch, hrep, ht, hw⟩
    · have hbNone : b.active = none := hbPre (.inl hpre)
      simp only [hbNone, Option.isNone_none, ite_true]
      by_cases hne : (i != a.attempts.size) = true
      · rw [ite_eq_left hne]; intro hv; cases hv
      · rw [ite_eq_right hne]; intro _
        have hiEq : i = a.attempts.size := by simpa [bne_iff_ne] using hne
        refine ⟨fun ht' => hbSess ▸ hsTerm (hinv.trunc (hbTrunc ▸ ht')),
          fun hpre' => by rw [hbSess, hph] at hpre'; exact hpre'.elim,
          fun _ _ _ _ h => hsInv.1 _ _ _ _ (hbSess ▸ h),
          fun _ _ h => hsInv.2 _ _ (hbSess ▸ h),
          fun keys' i' h => ?_⟩
        rw [hbSess, hph] at h; cases h
        refine ⟨rfl, {beginAt := a.pos}, ?_, rfl, rfl, rfl, rfl⟩
        rw [hiEq, Array.getElem?_push_size]
    · have hbNone : b.active = none := hbPre (.inr hsent)
      simp only [hbNone, Option.isNone_none, ite_true]
      by_cases hne : (i != a.attempts.size) = true
      · rw [ite_eq_left hne]; intro hv; cases hv
      · rw [ite_eq_right hne]; intro _
        have hiEq : i = a.attempts.size := by simpa [bne_iff_ne] using hne
        refine ⟨fun ht' => hbSess ▸ hsTerm (hinv.trunc (hbTrunc ▸ ht')),
          fun hpre' => by rw [hbSess, hph] at hpre'; exact hpre'.elim,
          fun _ _ _ _ h => hsInv.1 _ _ _ _ (hbSess ▸ h),
          fun _ _ h => hsInv.2 _ _ (hbSess ▸ h),
          fun keys' i' h => ?_⟩
        rw [hbSess, hph] at h; cases h
        refine ⟨rfl, {beginAt := a.pos}, ?_, rfl, rfl, rfl, rfl⟩
        rw [hiEq, Array.getElem?_push_size]
  | _ =>
    intro _
    refine ⟨fun ht' => hbSess ▸ hsTerm (hinv.trunc (hbTrunc ▸ ht')),
      fun hpre' => hbPre (hsPre (hbSess ▸ hpre')),
      fun _ _ _ _ h => hsInv.1 _ _ _ _ (hbSess ▸ h),
      fun _ _ h => hsInv.2 _ _ (hbSess ▸ h),
      fun _ _ h => by rw [hbSess, hph] at h; cases h⟩

private theorem feed_monInv (a : Monitor) (input : Input) (hinv : MonInv a) :
    ((obsFn% feed) a input).valid = true → MonInv ((obsFn% feed) a input) := by
  unfold_obs feed
  dsimp only [Id.run, pure, bind]
  cases hp : a.session.phase with
  | sending f next =>
    dsimp only
    cases input with
    | sent complete =>
      dsimp only
      by_cases hfk : (f.kind == 0x82) = true
      · rw [ite_eq_left hfk]
        apply feed_finish_monInv a
          {((obsFn% modifyAttempt) {a with session := Spec.Gate.step a.session (.sent complete), sentBytes := 0}
            fun q => {q with finishAt := some a.pos}) with active := none}
          (.sent complete) hinv
        · unfold_obs modifyAttempt; split <;> rfl
        · unfold_obs modifyAttempt; split <;> rfl
        · intro _; rfl
        · intro _ _ h; rw [hp] at h; cases h
      · rw [ite_eq_right hfk]
        apply feed_finish_monInv a {a with session := Spec.Gate.step a.session (.sent complete), sentBytes := 0}
          (.sent complete) hinv rfl rfl
        · rintro (hpre | ⟨f', next', hp', hk', _⟩)
          · exact hinv.preNone hpre
          · rw [hp] at hp'; cases hp'; rw [hk'] at hfk; simp at hfk
        · intro _ _ h; rw [hp] at h; cases h
    | _ =>
      dsimp only
      apply feed_finish_monInv a {a with session := Spec.Gate.step a.session _} _ hinv rfl rfl
      · rintro (hpre | ⟨_, _, _, _, hinp⟩)
        · exact hinv.preNone hpre
        · cases hinp
      · intro _ _ h; rw [hp] at h; cases h
  | _ =>
    dsimp only
    apply feed_finish_monInv a {a with session := Spec.Gate.step a.session input} input hinv rfl rfl
    · rintro (hpre | ⟨f, next, hp', _, _⟩)
      · exact hinv.preNone hpre
      · rw [hp] at hp'; cases hp'
    · intro _ _ _; exact ⟨rfl, rfl⟩

private theorem modifyAttempt_monInv (a : Monitor) (f : Attempt → Attempt) (hinv : MonInv a)
    (keep : ∀ q, q.child = none → q.emittedReply = none → q.t = none → q.waited = none →
      (f q).child = none ∧ (f q).emittedReply = none ∧ (f q).t = none ∧ (f q).waited = none) :
    MonInv ((obsFn% modifyAttempt) a f) := by
  unfold_obs modifyAttempt
  cases hact : a.active with
  | none => dsimp only; exact hinv
  | some i =>
    dsimp only
    refine ⟨hinv.trunc, fun hpre => hact ▸ hinv.preNone hpre, hinv.waitingKind, hinv.sendingNext, ?_⟩
    intro keys j hp
    obtain ⟨hj, q, hq, hch, hrep, ht, hw⟩ := hinv.starting keys j hp
    have hij : j = i := Option.some.inj (hj.symm.trans hact)
    subst hij
    refine ⟨rfl, f q, ?_, keep q hch hrep ht hw⟩
    rw [array_getElem?_modify', ite_eq_left rfl, hq]; rfl

private theorem modifyAttempt_monInv_notStarting (a : Monitor) (f : Attempt → Attempt) (hinv : MonInv a)
    (hns : ∀ keys idx, a.session.phase ≠ .starting keys idx) :
    MonInv ((obsFn% modifyAttempt) a f) := by
  unfold_obs modifyAttempt
  cases hact : a.active with
  | none => dsimp only; exact hinv
  | some i =>
    dsimp only
    exact ⟨hinv.trunc, fun hpre => hact ▸ hinv.preNone hpre, hinv.waitingKind, hinv.sendingNext,
      fun keys idx hp => (hns keys idx hp).elim⟩

private theorem acceptBytes_monInv (a : Monitor) (bs : ByteArray) (hinv : MonInv a) :
    (acceptBytes a bs).valid = true → MonInv (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run, pure, bind]
  cases hp : a.session.phase
  all_goals first
    | (intro h; cases h)
    | (rename_i frame next
       have hbInv : ∀ v s, MonInv {a with valid := v, sentBytes := s} :=
         fun _ _ => ⟨hinv.trunc, hinv.preNone, hinv.waitingKind, hinv.sendingNext, hinv.starting⟩
       repeat' first
         | (intro h; cases h)
         | (intro _; exact hbInv _ _)
         | (intro _; exact modifyAttempt_monInv_notStarting _ _ (hbInv _ _) (fun _ _ h => by rw [hp] at h; cases h))
         | split)

private theorem forIn_monInv {α : Type} (xs : List α) (a : Monitor)
    (f : α → Monitor → Id (ForInStep Monitor))
    (hinv : MonInv a)
    (validFalse : ∀ x b, b.valid = false → loopValidFalse (f x b))
    (hv : (forIn xs a f).valid = true)
    (step : ∀ x b, MonInv b →
      match f x b with
      | .done c => c.valid = true → MonInv c
      | .yield c => c.valid = true → MonInv c) :
    MonInv (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact hinv
  | cons x xs ih =>
    rw [List.forIn_cons] at hv ⊢
    have hstep := step x a hinv
    cases hfx : f x a with
    | done c =>
      rw [hfx] at hv hstep
      dsimp only [bind, pure, Id.run] at hv hstep ⊢
      exact hstep hv
    | yield c =>
      rw [hfx] at hv hstep
      dsimp only [bind, pure, Id.run] at hv hstep ⊢
      have hcValid : c.valid = true := by
        cases hcv : c.valid with
        | true => rfl
        | false =>
          have hbad := forIn_valid_false xs c f hcv validFalse
          rw [hv] at hbad; cases hbad
      exact ih c (hstep hcValid) hv

private theorem fileStep_monInv (a : Monitor) (e : Edge) (c : Call) (n : Int) (hinv : MonInv a) :
    ((obsFn% fileStep) a e c n).valid = true → MonInv ((obsFn% fileStep) a e c n) := by
  have hkeep : ∀ v fb, MonInv {a with valid := v, fileBytes := fb} :=
    fun _ _ => ⟨hinv.trunc, hinv.preNone, hinv.waitingKind, hinv.sendingNext, hinv.starting⟩
  unfold_obs fileStep
  dsimp only [Id.run, pure, bind]
  repeat' first
    | (intro h; cases h)
    | (intro _; exact hinv)
    | (intro _; exact hkeep _ _)
    | exact feed_monInv _ _ hinv
    | exact feed_monInv _ _ (hkeep _ _)
    | split

private theorem clock_step_monInv (a : Monitor) (i : Nat) (q : Attempt) (keys : Keys) (idx t : Nat)
    (hact : a.active = some i) (hp : a.session.phase = .starting keys idx) (hinv : MonInv a) :
    MonInv ((obsFn% feed)
      ((obsFn% modifyAttempt) a fun x => {x with t := some t, parentFailed := x.setupFailed})
      (if q.setupFailed then .prepareFailed t else .startTime t)) := by
  let inp := if q.setupFailed then Input.prepareFailed t else .startTime t
  let b := (obsFn% modifyAttempt) a fun x => {x with t := some t, parentFailed := x.setupFailed}
  have hbSess : b.session = a.session := by dsimp only [b]; unfold_obs modifyAttempt; rw [hact]
  have hbTrunc : b.truncateAttempted = a.truncateAttempted := by dsimp only [b]; unfold_obs modifyAttempt; rw [hact]
  have hstep : SessionInv (Spec.Gate.step b.session inp) ∧
      (∀ k' i', (Spec.Gate.step b.session inp).phase ≠ .starting k' i') ∧
      ¬ IsPreRequestPhase (Spec.Gate.step b.session inp).phase := by
    rw [hbSess]
    unfold Spec.Gate.step
    have ha : SessionInv ((sessionFn% advance) a.session inp) ∧
        (∀ k' i', ((sessionFn% advance) a.session inp).phase ≠ .starting k' i') ∧
        ¬ IsPreRequestPhase ((sessionFn% advance) a.session inp).phase ∧
        (sessionFn% reading) ((sessionFn% advance) a.session inp).phase = false := by
      cases hsf : q.setupFailed <;> simp only [inp, hsf, Bool.false_eq_true, ite_false, ite_true] <;> unfold_session advance <;> simp only [hp]
      · cases requestDeadlines t a.session.lifetimeMs with
        | none =>
          dsimp only
          exact ⟨pause_sessionInv _, (by intro _ _ h; unfold_session pause at h; cases h),
            (by intro h; unfold_session pause at h; exact h.elim), (by unfold_session pause; rfl)⟩
        | some p =>
          dsimp only
          unfold_session emit
          exact ⟨⟨(by intro _ _ _ _ h; cases h), (by intro _ _ h; cases h)⟩,
            (by intro _ _ h; cases h), (by intro h; exact h.elim), rfl⟩
      · cases requestDeadlines t a.session.lifetimeMs with
        | none =>
          dsimp only
          exact ⟨pause_sessionInv _, (by intro _ _ h; unfold_session pause at h; cases h),
            (by intro h; unfold_session pause at h; exact h.elim), (by unfold_session pause; rfl)⟩
        | some p =>
          dsimp only
          refine ⟨noChild_sessionInv .., (noChild_not_start_pre ..).1, (noChild_not_start_pre ..).2, ?_⟩
          unfold_session noChild; unfold_session sealBeforeSleep; dsimp only
          split
          · unfold_session pause; unfold_session reading; rfl
          · unfold_session emit; unfold_session reading; rfl
    have hdrain : (sessionFn% drain) (((sessionFn% advance) a.session inp).pending.size / 8 + 1)
        ((sessionFn% advance) a.session inp) = (sessionFn% advance) a.session inp := by
      unfold_session drain; simp [ha.2.2.2, Id.run, pure]
    rw [hdrain]; exact ⟨ha.1, ha.2.1, ha.2.2.1⟩
  have hfeedEq : (obsFn% feed) b inp = {b with session := Spec.Gate.step b.session inp} := by
    unfold_obs feed
    simp only [Id.run, pure, hbSess, hp]
    cases hph' : (Spec.Gate.step a.session inp).phase with
    | starting k' i' => exact (hstep.2.1 k' i' (by rw [hbSess]; exact hph')).elim
    | _ => rfl
  change MonInv ((obsFn% feed) b inp)
  rw [hfeedEq]
  refine ⟨fun ht' => ?_, fun hpre' => (hstep.2.2 hpre').elim, hstep.1.1, hstep.1.2,
    fun k' i' h => (hstep.2.1 k' i' h).elim⟩
  have htermA := hinv.trunc (hbTrunc ▸ ht')
  rw [hp] at htermA; exact htermA.elim

private theorem notStarting_of_child {a : Monitor} {i : Nat} {q : Attempt} {tid : Tid}
    (hact : a.active = some i) (hq : a.attempts[i]? = some q) (hinv : MonInv a) (hch : q.child = some tid) :
    ∀ keys idx, a.session.phase ≠ .starting keys idx := by
  intro keys idx hp
  obtain ⟨hi, q', hq', hch', _⟩ := hinv.starting keys idx hp
  have heq : idx = i := Option.some.inj (hi.symm.trans hact)
  subst heq
  have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
  rw [hqq, hch] at hch'; cases hch'

private theorem ite_monInv {p : Prop} [Decidable p] {x y : Monitor}
    (hx : x.valid = true → MonInv x) (hy : y.valid = true → MonInv y) :
    (if p then x else y).valid = true → MonInv (if p then x else y) := by
  split <;> assumption

private theorem requestStep_monInv (a : Monitor) (i : Nat) (q : Attempt) (e : Edge) (c : Call) (n : Int)
    (hact : a.active = some i) (hq : a.attempts[i]? = some q) (hinv : MonInv a) :
    ((obsFn% requestStep) a q e c n).valid = true →
    MonInv ((obsFn% requestStep) a q e c n) := by
  have hmodKeep : ∀ f : Attempt → Attempt,
      (∀ q, q.child = none → q.emittedReply = none → q.t = none → q.waited = none →
        (f q).child = none ∧ (f q).emittedReply = none ∧ (f q).t = none ∧ (f q).waited = none) →
      MonInv ((obsFn% modifyAttempt) a f) :=
    fun f hk => modifyAttempt_monInv a f hinv hk
  unfold_obs requestStep
  dsimp (config := { beta := false }) only [Id.run]
  split
  · -- 293
    dsimp only [pure, bind]
    cases a.session.phase with
    | starting _ _ =>
      dsimp only
      apply ite_monInv (by intro h; cases h)
      apply ite_monInv
      · exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
      · cases createdPipe e c with
        | none => dsimp only; intro h; cases h
        | some _ => dsimp only; exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    | _ => dsimp only; intro h; cases h
  · -- 228
    dsimp only [pure, bind]
    cases hp : a.session.phase with
    | starting keys idx =>
      dsimp only
      apply ite_monInv (by intro h; cases h)
      cases timespec e.after c.args.arg2 with
      | none => dsimp only; exact feed_monInv a .fatal hinv
      | some t =>
        dsimp only
        apply ite_monInv (feed_monInv a .clockError hinv)
        exact fun _ => clock_step_monInv a i q keys idx t hact hp hinv
    | _ => dsimp only; intro h; cases h
  · -- 57
    dsimp only [pure, bind]
    cases hp : a.session.phase with
    | forking _ _ _ _ =>
      dsimp only
      apply ite_monInv (by intro h; cases h)
      exact feed_monInv _ _ (modifyAttempt_monInv_notStarting a _ hinv (fun _ _ h => by rw [hp] at h; cases h))
    | _ => dsimp only; intro h; cases h
  · -- 230
    dsimp only [pure, bind]
    cases q.t with
    | none => dsimp only; intro h; cases h
    | some t =>
      dsimp only
      cases requestDeadlines t a.session.lifetimeMs with
      | none => dsimp only; intro h; cases h
      | some p =>
        dsimp only
        cases timespec e.before c.args.arg3 with
        | none => dsimp only; intro h; cases h
        | some wh =>
          dsimp only
          apply ite_monInv (by intro h; cases h)
          cases a.session.phase with
          | waitingToKill _ _ _ _ =>
            dsimp only
            apply ite_monInv (by intro h; cases h)
            apply ite_monInv (fun _ => hinv)
            apply ite_monInv
            · exact feed_monInv _ _ (hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩))
            · exact feed_monInv _ _ (hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩))
          | waitingToReply _ _ _ _ =>
            dsimp only
            apply ite_monInv (by intro h; cases h)
            apply ite_monInv (fun _ => hinv)
            apply ite_monInv
            · exact feed_monInv a .fatal hinv
            · exact feed_monInv _ _ (hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩))
          | _ => dsimp only; intro h; cases h
  · -- 62
    dsimp only [pure, bind]
    cases hch : q.child with
    | none => dsimp only; intro h; cases h
    | some tid =>
      dsimp only
      have hns := notStarting_of_child hact hq hinv hch
      have hmod : ∀ f, MonInv ((obsFn% modifyAttempt) a f) :=
        fun f => modifyAttempt_monInv_notStarting a f hinv hns
      have hterm : ∀ f, MonInv {((obsFn% modifyAttempt) a f) with terminalKill := true} :=
        fun f => let m := hmod f; ⟨m.trunc, m.preNone, m.waitingKind, m.sendingNext, m.starting⟩
      apply ite_monInv (by intro h; cases h)
      apply ite_monInv
      · exact feed_monInv _ _ (hterm _)
      · cases a.session.phase with
        | collecting _ _ _ =>
          dsimp only
          apply ite_monInv (by intro h; cases h)
          exact fun _ => hmod _
        | _ => dsimp only; intro h; cases h
  · -- 61
    dsimp only [pure, bind]
    apply ite_monInv
    · exact feed_monInv _ _ (hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩))
    · cases hch : q.child with
      | none => dsimp only; intro h; cases h
      | some tid =>
        dsimp only
        have hns := notStarting_of_child hact hq hinv hch
        apply ite_monInv (feed_monInv a .fatal hinv)
        cases memory e.after pid1 c.args.arg2.toNat 4 with
        | none => dsimp only; intro h; cases h
        | some _ => dsimp only; exact fun _ => modifyAttempt_monInv_notStarting a _ hinv hns
  · -- 0
    dsimp only [pure, bind]
    cases e.callFile c with
    | none => dsimp only; exact fun _ => hinv
    | some f =>
      dsimp only
      cases f.target with
      | pipe id =>
        dsimp only
        apply ite_monInv (fun _ => hinv)
        apply ite_monInv (feed_monInv a .fatal hinv)
        cases q.waited with
        | none => dsimp only; intro h; cases h
        | some status =>
          dsimp only
          apply ite_monInv (by intro h; cases h)
          cases returnedBytes e c c.args.arg2 with
          | none => dsimp only; intro h; cases h
          | some bytes =>
            dsimp only
            apply ite_monInv
            · exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
            · apply ite_monInv (by intro h; cases h)
              cases q.marker with
              | none => dsimp only; intro h; cases h
              | some marker =>
                dsimp only
                apply ite_monInv
                · exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
                · cases q.kill with
                  | none => dsimp only; intro h; cases h
                  | some k =>
                    dsimp only
                    apply ite_monInv (by intro h; cases h)
                    exact feed_monInv _ _ (hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩))
      | _ => dsimp only; exact fun _ => hinv
  · -- 1
    dsimp only [pure, bind]
    apply ite_monInv
    · cases a.session.phase with
      | waitingToKill _ _ _ _ =>
        dsimp only
        cases e.callFile c with
        | none =>
          dsimp only
          exact ite_monInv (fun _ => hinv) (fun _ => hinv)
        | some f =>
          dsimp only
          cases f.target with
          | pipe id =>
            dsimp only
            apply ite_monInv
            · exact feed_monInv _ _ (hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩))
            · apply ite_monInv _ (fun _ => hinv)
              apply ite_monInv _ (fun _ => hinv)
              apply ite_monInv
              · exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
              · apply ite_monInv _ (fun _ => hinv)
                apply ite_monInv (by intro h; cases h)
                exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
          | _ =>
            dsimp only
            exact ite_monInv (fun _ => hinv) (fun _ => hinv)
      | _ =>
        dsimp only
        apply ite_monInv _ (fun _ => hinv)
        cases e.callFile c with
        | none => dsimp only; exact fun _ => hinv
        | some f =>
          dsimp only
          cases f.target with
          | pipe id =>
            dsimp only
            apply ite_monInv _ (fun _ => hinv)
            apply ite_monInv
            · exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
            · apply ite_monInv _ (fun _ => hinv)
              apply ite_monInv (by intro h; cases h)
              exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
          | _ => dsimp only; exact fun _ => hinv
    · apply ite_monInv _ (fun _ => hinv)
      cases e.callFile c with
      | none => dsimp only; exact fun _ => hinv
      | some f =>
        dsimp only
        cases f.target with
        | pipe id =>
          dsimp only
          apply ite_monInv _ (fun _ => hinv)
          apply ite_monInv
          · exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
          · apply ite_monInv _ (fun _ => hinv)
            apply ite_monInv (by intro h; cases h)
            exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
        | _ => dsimp only; exact fun _ => hinv
  · -- 3
    dsimp only [pure, bind]
    apply ite_monInv
    · cases a.session.phase with
      | waitingToKill _ _ _ _ =>
        dsimp only
        cases e.callFile c with
        | none =>
          dsimp only
          exact ite_monInv (fun _ => hinv) (fun _ => hinv)
        | some f =>
          dsimp only
          cases f.target with
          | pipe id =>
            dsimp only
            apply ite_monInv
            · exact feed_monInv _ _ (hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩))
            · apply ite_monInv _ (fun _ => hinv)
              apply ite_monInv _ (fun _ => hinv)
              apply ite_monInv
              · exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
              · apply ite_monInv _ (fun _ => hinv)
                apply ite_monInv (by intro h; cases h)
                exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
          | _ =>
            dsimp only
            exact ite_monInv (fun _ => hinv) (fun _ => hinv)
      | _ =>
        dsimp only
        apply ite_monInv _ (fun _ => hinv)
        cases e.callFile c with
        | none => dsimp only; exact fun _ => hinv
        | some f =>
          dsimp only
          cases f.target with
          | pipe id =>
            dsimp only
            apply ite_monInv _ (fun _ => hinv)
            apply ite_monInv
            · exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
            · apply ite_monInv _ (fun _ => hinv)
              apply ite_monInv (by intro h; cases h)
              exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
          | _ => dsimp only; exact fun _ => hinv
    · apply ite_monInv _ (fun _ => hinv)
      cases e.callFile c with
      | none => dsimp only; exact fun _ => hinv
      | some f =>
        dsimp only
        cases f.target with
        | pipe id =>
          dsimp only
          apply ite_monInv _ (fun _ => hinv)
          apply ite_monInv
          · exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
          · apply ite_monInv _ (fun _ => hinv)
            apply ite_monInv (by intro h; cases h)
            exact fun _ => hmodKeep _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
        | _ => dsimp only; exact fun _ => hinv
  · exact fun _ => hinv

private theorem truncate_monInv (a : Monitor) (res : TruncateResult) (hinv : MonInv a)
    (hterm : IsTerminalPhase a.session.phase) (validFlag : Bool) :
    ((obsFn% feed) {a with truncateAttempted := true, retryRemaining := 1000000000, valid := validFlag}
      (.truncateResult res)).valid = true →
    MonInv ((obsFn% feed) {a with truncateAttempted := true, retryRemaining := 1000000000, valid := validFlag}
      (.truncateResult res)) := by
  have hnotStart : ∀ keys idx, a.session.phase ≠ .starting keys idx := by
    intro keys idx hp; rw [hp] at hterm; exact hterm
  have hnextInv : MonInv {a with truncateAttempted := true, retryRemaining := 1000000000, valid := validFlag} :=
    ⟨fun _ => hterm, fun hpre => hinv.preNone hpre, hinv.waitingKind, hinv.sendingNext,
      fun keys idx hp => (hnotStart keys idx hp).elim⟩
  exact feed_monInv _ _ hnextInv

private theorem fatal_is_terminal (s : Session) : IsTerminalPhase (Spec.Gate.step s .fatal).phase := by
  unfold Spec.Gate.step
  have ha : IsTerminalPhase ((sessionFn% advance) s .fatal).phase ∧
      (sessionFn% reading) ((sessionFn% advance) s .fatal).phase = false := by
    unfold_session advance
    cases hp : s.phase <;> simp [hp] <;>
      first | exact ⟨trivial, rfl⟩ | (unfold_session pause; exact ⟨trivial, rfl⟩)
  have hd : (sessionFn% drain) (((sessionFn% advance) s .fatal).pending.size / 8 + 1)
      ((sessionFn% advance) s .fatal) = (sessionFn% advance) s .fatal := by
    unfold_session drain; simp [ha.2, Id.run, pure]
  rw [hd]; exact ha.1

private theorem observe_truncate_monInv (next : Monitor) (hnextInv : MonInv next)
    (cond : Bool) (res : TruncateResult) :
    let terminal := match next.session.phase with | .truncating => next | _ => (obsFn% feed) next .fatal
    let next' : Monitor := {terminal with truncateAttempted := true, retryRemaining := 1000000000, valid := terminal.valid && cond}
    ((obsFn% feed) next' (.truncateResult res)).valid = true →
    MonInv ((obsFn% feed) next' (.truncateResult res)) := by
  intro terminal next'
  cases hp : next.session.phase with
  | truncating =>
    dsimp only [next', terminal]
    rw [hp]
    exact truncate_monInv next res hnextInv (by rw [hp]; trivial) _
  | _ =>
    dsimp only [next', terminal]
    rw [hp]
    intro hv'
    have hft : ((obsFn% feed) next .fatal).valid = true := by
      cases hfv : ((obsFn% feed) next .fatal).valid with
      | true => rfl
      | false =>
        have hbad : ((obsFn% feed) {((obsFn% feed) next .fatal) with
            truncateAttempted := true, retryRemaining := 1000000000,
            valid := ((obsFn% feed) next .fatal).valid && cond} (.truncateResult res)).valid = false := by
          apply feed_valid_false; simp [hfv]
        rw [hv'] at hbad; cases hbad
    have htermSess : ((obsFn% feed) next .fatal).session = Spec.Gate.step next.session .fatal := by
      unfold_obs feed
      dsimp only [Id.run, pure, bind]
      have hnotStart : ∀ k' i', (Spec.Gate.step next.session .fatal).phase ≠ .starting k' i' := by
        intro k' i' hst
        have ht := fatal_is_terminal next.session
        rw [hst] at ht; exact ht
      cases hph' : (Spec.Gate.step next.session .fatal).phase with
      | starting k' i' => exact (hnotStart k' i' hph').elim
      | _ =>
        cases next.session.phase <;> simp
    exact truncate_monInv ((obsFn% feed) next .fatal) res (feed_monInv next .fatal hnextInv hft)
      (by rw [htermSess]; exact fatal_is_terminal next.session) _ hv'

private theorem obsTail_monInv (e : Edge) (c : Call) (next : Monitor) (n : Int) (hnextInv : MonInv next) :
    (obsTail e c next n).valid = true → MonInv (obsTail e c next n) := by
  unfold obsTail; dsimp only [Id.run, pure, bind]
  apply ite_monInv (feed_monInv next _ hnextInv)
  cases hact : next.active with
  | none => dsimp only; exact fileStep_monInv next e c n hnextInv
  | some i =>
    dsimp only
    cases hq : next.attempts[i]? with
    | none => dsimp only; exact fileStep_monInv next e c n hnextInv
    | some q => dsimp only; exact requestStep_monInv next i q e c n hact hq hnextInv

private theorem obsPeer_monInv (m : Model) (e : Edge) (c : Call) (next : Monitor) (n : Int) (hnextInv : MonInv next) :
    (obsPeer m e c next n).valid = true → MonInv (obsPeer m e c next n) := by
  have hkeepV : ∀ v, MonInv {next with valid := v} :=
    fun _ => ⟨hnextInv.trunc, hnextInv.preNone, hnextInv.waitingKind, hnextInv.sendingNext, hnextInv.starting⟩
  unfold obsPeer; dsimp only [Id.run, pure, bind]
  apply ite_monInv _ (obsTail_monInv e c next n hnextInv)
  apply ite_monInv
  · apply ite_monInv (fun _ => hnextInv)
    apply ite_monInv (feed_monInv next .eof hnextInv)
    cases returnedBytes e c c.args.arg2 with
    | none => dsimp only; intro h; cases h
    | some _ => dsimp only; exact feed_monInv next _ hnextInv
  · apply ite_monInv _ (obsTail_monInv e c next n hnextInv)
    cases next.session.phase with
    | sending _ _ => dsimp only; exact feed_monInv _ _ (hkeepV _)
    | _ => dsimp only; intro h; cases h

private theorem obs34_monInv (m : Model) (e : Edge) (c : Call) (next : Monitor) (n : Int) (hnextInv : MonInv next) :
    (obs34 m e c next n).valid = true → MonInv (obs34 m e c next n) := by
  unfold obs34; dsimp only [Id.run, pure, bind]
  apply ite_monInv _ (obsPeer_monInv m e c next n hnextInv)
  cases next.session.phase with
  | retryTruncate => dsimp only; intro h; cases h
  | _ => dsimp only; exact obsPeer_monInv m e c next n hnextInv

private theorem obsRes_monInv (m : Model) (e : Edge) (c : Call) (next : Monitor) (hnextInv : MonInv next) :
    (obsRes m e c next).valid = true → MonInv (obsRes m e c next) := by
  have hkeep : ∀ v rr, MonInv {next with valid := v, retryRemaining := rr} :=
    fun _ _ => ⟨hnextInv.trunc, hnextInv.preNone, hnextInv.waitingKind, hnextInv.sendingNext, hnextInv.starting⟩
  have hkeepR : ∀ rr, MonInv {next with retryRemaining := rr} :=
    fun _ => ⟨hnextInv.trunc, hnextInv.preNone, hnextInv.waitingKind, hnextInv.sendingNext, hnextInv.starting⟩
  unfold obsRes; dsimp only [Id.run, pure, bind]
  cases c.result with
  | none => dsimp only; exact fun _ => hnextInv
  | some n =>
    dsimp only
    apply ite_monInv
    · cases hp : next.session.phase with
      | retryTruncate => dsimp only; intro h; cases h
      | _ =>
        dsimp only
        simpa only [hp, Bool.and_assoc] using observe_truncate_monInv next hnextInv _ _
    · cases next.session.phase with
      | retryTruncate =>
        dsimp only
        apply ite_monInv _ (obs34_monInv m e c next n hnextInv)
        apply ite_monInv (by intro h; cases h)
        apply ite_monInv (feed_monInv next .retryWake hnextInv)
        apply ite_monInv (fun _ => hkeepR _)
        cases timespec e.after c.args.arg4 with
        | none => dsimp only; intro h; cases h
        | some _ => dsimp only; exact fun _ => hkeep _ _
      | _ => dsimp only; exact obs34_monInv m e c next n hnextInv

private theorem obsGuard34_monInv (m : Model) (e : Edge) (c : Call) (next : Monitor) (hnextInv : MonInv next) :
    (obsGuard34 m e c next).valid = true → MonInv (obsGuard34 m e c next) := by
  unfold obsGuard34; dsimp only [Id.run, pure, bind]
  exact ite_monInv (by intro h; cases h) (obsRes_monInv m e c next hnextInv)

private theorem obsBody_monInv (m : Model) (e : Edge) (c : Call) (next : Monitor) (hnextInv : MonInv next) :
    (obsBody m e c next).valid = true → MonInv (obsBody m e c next) := by
  have hkeepV : ∀ v, MonInv {next with valid := v} :=
    fun _ => ⟨hnextInv.trunc, hnextInv.preNone, hnextInv.waitingKind, hnextInv.sendingNext, hnextInv.starting⟩
  have hg34 := obsGuard34_monInv m e c next hnextInv
  unfold obsBody; dsimp only [Id.run, pure, bind]
  apply ite_monInv
  · apply ite_monInv (by intro h; cases h)
    apply ite_monInv (by intro h; cases h)
    exact ite_monInv (fun _ => hkeepV _) (fun _ => hnextInv)
  · apply ite_monInv (by intro h; cases h)
    apply ite_monInv (by intro h; cases h)
    apply ite_monInv _ hg34
    cases e.callFile c with
    | none => dsimp only; exact hg34
    | some f =>
      dsimp only
      cases f.target with
      | pipe _ => dsimp only; exact ite_monInv (by intro h; cases h) hg34
      | file _ =>
        dsimp only
        cases next.session.phase with
        | writing _ _ _ => dsimp only; exact hg34
        | _ => dsimp only; intro h; cases h
      | _ => dsimp only; exact ite_monInv (by intro h; cases h) hg34

theorem observe_monInv (m : Model) (a : Monitor) (e : Edge) (hinv : MonInv a)
    (hv : (observe m a e).valid = true) : MonInv (observe m a e) := by
  rw [observe_eq_stages] at hv ⊢
  dsimp only at hv ⊢
  generalize hout : forIn (m := Id) (e.events.filterMap m.vsock.output) a _ = b at hv ⊢
  have hbValid : b.valid = true := by
    cases hbv : b.valid with
    | true => rfl
    | false =>
      let b' := if !(m.nsm.observe e).1.isEmpty then
          {b with valid := b.valid && ((m.nsm.observe e).1 == match b.session.actions.back?, b.session.phase with | some (.attest bs), .nsm _ => [bs] | _, _ => []) && e.call.any (fun call => call.tid == pid1 && call.nr == 16)}
        else b
      have hb' : b'.valid = false := by dsimp only [b']; split <;> simp [hbv]
      let next0 : Monitor := forIn (m := Id) (m.nsm.observe e).2 b' fun raw a => pure (.yield ((obsFn% feed) a (.nsm raw)))
      have hnext : next0.valid = false :=
        forIn_valid_false _ _ _ hb' (fun _ cur hcur => feed_valid_false _ _ hcur)
      have hbad : (match e.call with | none => next0 | some c => obsBody m e c next0).valid = false := by
        cases e.call with
        | none => exact hnext
        | some c => exact obsBody_valid_false m e c next0 hnext
      exact Bool.noConfusion (hv.symm.trans hbad)
  have hbInv : MonInv b := by
    rw [← hout] at hbValid ⊢
    apply forIn_monInv _ _ _ hinv
    · intro ev cur hcur
      cases ev <;> dsimp only [pure]
      all_goals repeat' first
        | with_reducible apply branch_validFalse
        | exact hcur
        | rfl
        | exact acceptBytes_valid_false _ _ hcur
    · exact hbValid
    · intro ev cur hcur
      cases ev with
      | stream id bs =>
        dsimp only [pure]
        by_cases h1 : (cur.terminalKill || (e.call.bind (e.callFile ·)).bind m.vsock.socketId != some id) = true
        · simp only [h1, ite_true]; intro bad; cases bad
        simp only [h1, Bool.false_eq_true, ite_false]
        by_cases h2 : ((e.call.bind (e.callFile ·)).bind (m.vsock.peer e.before) == some (3,5000)) = true
        · simp only [h2, ite_true]; exact acceptBytes_monInv cur bs hcur
        simp only [h2, Bool.false_eq_true, ite_false]
        by_cases h3 : ((e.call.bind (e.callFile ·)).bind (m.vsock.peer e.before) != some (3,9000)) = true
        · simp only [h3, ite_true]; intro bad; cases bad
        simp only [h3, Bool.false_eq_true, ite_false]; exact fun _ => hcur
      | _ => intro _; exact hcur
  clear hout
  have hb'Inv : MonInv (if !(m.nsm.observe e).1.isEmpty then
      {b with valid := b.valid && ((m.nsm.observe e).1 == match b.session.actions.back?, b.session.phase with | some (.attest bs), .nsm _ => [bs] | _, _ => []) && e.call.any (fun call => call.tid == pid1 && call.nr == 16)}
    else b) := by
    split
    · exact ⟨hbInv.trunc, hbInv.preNone, hbInv.waitingKind, hbInv.sendingNext, hbInv.starting⟩
    · exact hbInv
  generalize hnsm : forIn (m := Id) (m.nsm.observe e).2 _ _ = next at hv ⊢
  have hnextValid : next.valid = true := by
    cases hnv : next.valid with
    | true => rfl
    | false =>
      have hbad : (match e.call with | none => next | some c => obsBody m e c next).valid = false := by
        cases e.call with
        | none => exact hnv
        | some c => exact obsBody_valid_false m e c next hnv
      exact Bool.noConfusion (hv.symm.trans hbad)
  have hnextInv : MonInv next := by
    rw [← hnsm] at hnextValid ⊢
    exact forIn_monInv _ _ _ hb'Inv (fun _ cur hcur => feed_valid_false _ _ hcur) hnextValid
      (fun raw cur hcur hcv => feed_monInv cur (.nsm raw) hcur hcv)
  clear hnsm
  cases hc : e.call with
  | none => exact hnextInv
  | some c => exact obsBody_monInv m e c next hnextInv (by simpa only [hc] using hv)

theorem monAt_monInv (m : Model) (h : List Edge) (hv : (monAt m h).valid = true) :
    MonInv (monAt m h) := by
  have initInv : MonInv {} :=
    ⟨(by intro h; cases h), fun _ => rfl, (by intro _ _ _ _ h; cases h),
     (by intro _ _ h; cases h), (by intro _ _ h; cases h)⟩
  suffices ∀ (es : List Edge) (init : Monitor), MonInv init →
      (es.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) init).valid = true →
      MonInv (es.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) init) from
    this h {} initInv hv
  intro es
  induction es with
  | nil => intro init hinit _; exact hinit
  | cons e rest ih =>
    intro init hinit hrest
    apply ih
    · have hobsValid : (observe m init e).valid = true := by
        cases ho : (observe m init e).valid with
        | true => rfl
        | false =>
          have fold_false : ∀ (xs : List Edge) (a : Monitor), a.valid = false →
              (xs.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) a).valid = false := by
            intro xs
            induction xs with
            | nil => intro a ha; exact ha
            | cons x xs ihx => intro a ha; exact ihx _ (observe_valid_false m a x ha)
          have hbad := fold_false rest {(observe m init e) with pos := init.pos + 1} ho
          simp only [List.foldl_cons] at hrest
          rw [hrest] at hbad; cases hbad
      have hobs := observe_monInv m init e hinit hobsValid
      exact ⟨hobs.trunc, hobs.preNone, hobs.waitingKind, hobs.sendingNext, hobs.starting⟩
    · exact hrest

/-- Starting-phase monitor invariants derived purely from `(monAt m h).valid = true`. -/
theorem monAt_starting_invariants {m : Model} {h : List Edge} {keys : Keys} {i : Nat}
    (hv : (monAt m h).valid = true) (hp : (monAt m h).session.phase = .starting keys i) :
    (monAt m h).truncateAttempted = false ∧
    (monAt m h).active = some i ∧
    ∃ q, (monAt m h).attempts[i]? = some q ∧
      q.child = none ∧ q.emittedReply = none ∧ q.t = none ∧ q.waited = none := by
  have hinv := monAt_monInv m h hv
  refine ⟨?_, hinv.starting keys i hp⟩
  cases ht : (monAt m h).truncateAttempted with
  | false => rfl
  | true =>
    have hterm := hinv.trunc ht
    rw [hp] at hterm
    exact hterm.elim

end MonInvProof

end ProvableZdr.Gate.Proof.Launch

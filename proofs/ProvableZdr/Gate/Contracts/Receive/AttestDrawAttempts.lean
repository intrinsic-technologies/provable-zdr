import Lean
import ProvableZdr.Gate.Proof.Engine

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser Standards.SECG.ECC

-- The release session uses private definitions for the transition and parser.
local macro "drawAdvance" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.advance)
local macro "drawDrain" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.drain)
local macro "drawReading" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.reading)
local macro "unfoldDrawAdvance" : tactic => do
  let adv := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.advance)
  `(tactic| unfold $adv:ident)
local macro "unfoldDrawDrain" : tactic => do
  let drain := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.drain)
  `(tactic| unfold $drain:ident)

private theorem drain_nonreading (t : Session) (closed : drawReading t.phase = false) :
    drawDrain (t.pending.size / 8 + 1) t = t := by
  unfoldDrawDrain
  simp [closed]

private def drawStep (s : Session) (b : ByteArray) := step s (.draw b)

private theorem stopped_draws {s : Session} {key : ByteArray}
    (stopped : s.phase = .nsm key ∨ s.phase = .truncating) (draws : List ByteArray) :
    draws.foldl drawStep s = s := by
  induction draws with
  | nil => rfl
  | cons b bs ih =>
    have one : drawStep s b = s := by
      rcases s with ⟨life,ph,buf,acts⟩
      rcases stopped with h | h <;> cases h <;> rfl
    simp only [List.foldl_cons,one,ih]

set_option maxRecDepth 8192 in
private theorem draw_phase {s : Session} {nonce n} (inPhase : s.phase = .drawing nonce n) (b : ByteArray) :
    (drawStep s b).phase =
      if b.size = 32 then
        match Keys.decodeSecret Hpke.domain b with
        | some _ => .nsm b
        | none => if n + 1 = 8 then .truncating else .drawing nonce (n+1)
      else .truncating := by
  let nextPhase : Phase := if b.size = 32 then
    match Keys.decodeSecret Hpke.domain b with
    | some _ => .nsm b
    | none => if n + 1 = 8 then .truncating else .drawing nonce (n+1)
    else .truncating
  have adv : (drawAdvance s (.draw b)).phase = nextPhase := by
    unfoldDrawAdvance
    rw [inPhase]
    by_cases size : b.size = 32
    · cases dec : Keys.decodeSecret Hpke.domain b with
      | none =>
        have key : Hpke.publicKey b = none := by rw [Hpke.publicKey,Keys.publicKey,dec]; rfl
        by_cases limit : n = 7
        · subst n
          simp [nextPhase,size,dec,key]
          rfl
        · have room : n + 1 ≠ 8 := by omega
          simp [nextPhase,size,dec,key,room,limit]
      | some d =>
        obtain ⟨pk,key⟩ : ∃ pk, Hpke.publicKey b = some pk := by
          rw [Hpke.publicKey,Keys.publicKey,dec]
          exact ⟨_,rfl⟩
        simp [nextPhase,size,dec,key]
        rfl
    · simp [nextPhase,size]
      rfl
  have closed : drawReading nextPhase = false := by
    unfold nextPhase
    split
    · split
      · rfl
      · split <;> rfl
    · rfl
  unfold drawStep step
  rw [drain_nonreading _ (adv ▸ closed)]
  exact adv

/-- The reference phase after one draw, including a failed copy or exhausted retries. -/
theorem attest_draw_phase {s : Session} {nonce n} (inPhase : s.phase = .drawing nonce n) (b : ByteArray) :
    (step s (.draw b)).phase =
      if b.size = 32 then
        match Keys.decodeSecret Hpke.domain b with
        | some _ => .nsm b
        | none => if n + 1 = 8 then .truncating else .drawing nonce (n+1)
      else .truncating :=
  draw_phase inPhase b

/-- Inverting the complete retry loop yields the first decoded draw, every
earlier failed 32-byte scalar and the eight-attempt bound. Additional
entropy after the successful draw cannot change the selected key. -/
theorem attest_entropy_of_draws {s : Session} {nonce attempt key} (draws : List ByteArray)
    (drawing : s.phase = .drawing nonce attempt) (room : attempt < 8)
    (accepted : (draws.foldl (fun st b => step st (.draw b)) s).phase = .nsm key) :
    ∃ bad later d, draws = bad ++ key :: later ∧ attempt + bad.length < 8 ∧
      (∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none) ∧
      key.size = 32 ∧ Keys.decodeSecret Hpke.domain key = some d := by
  change (draws.foldl drawStep s).phase = .nsm key at accepted
  induction draws generalizing s attempt with
  | nil => simp [drawing] at accepted
  | cons b bs ih =>
    simp only [List.foldl_cons] at accepted
    have transition := draw_phase drawing b
    have dead (halt : (drawStep s b).phase = .truncating) : False := by
      rw [stopped_draws (key := key) (.inr halt) bs,halt] at accepted
      contradiction
    by_cases size : b.size = 32
    · simp only [size, ↓reduceIte] at transition
      cases decoded : Keys.decodeSecret Hpke.domain b with
      | some d =>
        rw [decoded] at transition
        rw [stopped_draws (.inl transition) bs,transition] at accepted
        cases accepted
        exact ⟨[],bs,d,rfl,by simpa using room,by simp,size,decoded⟩
      | none =>
        rw [decoded] at transition
        by_cases full : attempt+1 = 8
        · exact (dead (by simpa [full] using transition)).elim
        · obtain ⟨bad,later,d,eq,bound,old,last,valid⟩ :=
            ih (s := drawStep s b) (attempt := attempt+1) (by simpa [full] using transition) (by omega) accepted
          exact ⟨b :: bad,later,d,by simp [eq],by simp; omega,
            fun x hx => by rcases List.mem_cons.mp hx with rfl | mem; exact ⟨size,decoded⟩; exact old x mem,last,valid⟩
    · exact (dead (by simpa [size] using transition)).elim

private theorem rejected_draws {s : Session} {nonce attempt} (bad : List ByteArray)
    (drawing : s.phase = .drawing nonce attempt) (bound : attempt + bad.length < 8)
    (invalid : ∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none) :
    (bad.foldl drawStep s).phase = .drawing nonce (attempt + bad.length) := by
  induction bad generalizing s attempt with
  | nil => simpa using drawing
  | cons b bs ih =>
    have ⟨count,rejected⟩ := invalid b List.mem_cons_self
    have limit : attempt + 1 + bs.length < 8 := by simp at bound; omega
    have next : (drawStep s b).phase = .drawing nonce (attempt+1) := by
      simpa [count,rejected,show attempt+1 ≠ 8 by omega] using draw_phase drawing b
    have rest := ih next limit (fun x hx => invalid x (List.mem_cons_of_mem _ hx))
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest

/-- The successful draw also records the exact request expected by the
device monitor. Interleaved rejected draws cannot replace this action. -/
theorem attest_action_of_draws {s : Session} {nonce attempt key} (draws : List ByteArray)
    (drawing : s.phase = .drawing nonce attempt) (room : attempt < 8)
    (accepted : (draws.foldl (fun st b => step st (.draw b)) s).phase = .nsm key) :
    ∃ pk, Hpke.publicKey key = some pk ∧
      (draws.foldl (fun st b => step st (.draw b)) s).actions.back? = some (.attest (attestation nonce pk)) := by
  obtain ⟨bad,later,d,rfl,bound,invalid,size,decoded⟩ := attest_entropy_of_draws draws drawing room accepted
  obtain ⟨pk,encoded⟩ : ∃ pk, Hpke.publicKey key = some pk := by
    rw [Hpke.publicKey,Keys.publicKey,decoded]
    exact ⟨_,rfl⟩
  have retries := rejected_draws bad drawing bound invalid
  let t := bad.foldl drawStep s
  have phase : t.phase = .drawing nonce (attempt + bad.length) := retries
  have action : drawAdvance t (.draw key) =
      {t with phase := .nsm key, actions := t.actions.push (.attest (attestation nonce pk))} := by
    unfoldDrawAdvance
    rw [phase]
    simp [size,encoded] <;> rfl
  have drawn : drawStep t key = {t with phase := .nsm key, actions := t.actions.push (.attest (attestation nonce pk))} := by
    unfold drawStep step
    rw [drain_nonreading _ (by rw [action]; rfl),action]
  refine ⟨pk,encoded,?_⟩
  change ((bad ++ key :: later).foldl drawStep s).actions.back? = _
  rw [List.foldl_append,List.foldl_cons,stopped_draws (.inl (show (drawStep t key).phase = .nsm key by rw [drawn])) later,drawn]
  simp

/-- The retry loop can reach another completion after fewer than eight rejected
scalars, optionally followed by the scalar accepted for the NSM request. -/
theorem attest_phase_of_retry_draws {s : Session} {nonce} {draws bad : List ByteArray}
    (started : s.phase = .drawing nonce 0) (bound : bad.length < 8)
    (invalid : ∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none)
    (order : draws = bad ∨ ∃ key scalar, draws = bad ++ [key] ∧ key.size = 32 ∧
      Keys.decodeSecret Hpke.domain key = some scalar) :
    let t := draws.foldl (fun st b => step st (.draw b)) s
    (∃ key, t.phase = .nsm key) ∨ ∃ n, t.phase = .drawing nonce n := by
  have before := rejected_draws bad started (by simpa using bound) invalid
  rcases order with rfl | ⟨key, scalar, rfl, size, decoded⟩
  · exact .inr ⟨_, before⟩
  · exact .inl ⟨key, by
      rw [List.foldl_append]
      change (step (bad.foldl drawStep s) (.draw key)).phase = .nsm key
      rw [attest_draw_phase before, ite_eq_left size, decoded]⟩

end ProvableZdr.Gate.Proof.Receive

import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.DrawStartSite
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetryBudget
import ProvableZdr.Gate.Proof.Sub.Port.AttestDrawSite
import ProvableZdr.Gate.Proof.Sub.Port.AttestMonitorAlign

/-! # The initial draw setup has an empty entropy transcript

Any observed entropy reply follows a loop head. Following earlier heads back to
the initial setup gives a cut in drawing attempt zero before that reply. From
such a cut, the monitor can reach attempt zero again only without a draw.
This argument uses neither the retry-history invariant nor the decoder's result.
-/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser CallSetup
open Contracts.Reply (drawc)

private theorem drawing_prefix_of_head (setup : DrawingAt 0x401447)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401450) :
    ∃ pre rest nonce, h = pre ++ rest ∧ (monAt installed pre).session.phase = .drawing nonce 0 := by
  generalize len : h.length = n
  induction n using Nat.strongRecOn generalizing h s w with
  | ind n ih =>
    obtain ⟨g, e, tail, v, split, invE, selE, first | back⟩ := Sub.Pid1Crypto.budget_predecessor inv sel pc
    · obtain ⟨nonce, phase, _⟩ := setup invE selE first.1
      exact ⟨g, e :: tail, nonce, split, phase⟩
    · have shorter : g.length < n := by simp [split] at len; omega
      obtain ⟨pre, rest, nonce, eq, phase⟩ := ih g.length shorter invE selE back.1 rfl
      exact ⟨pre, rest ++ e :: tail, nonce, by simp [split, eq], phase⟩

private theorem stopped_fold {s : Session} {key : ByteArray}
    (halt : s.phase = .nsm key ∨ s.phase = .truncating) (bs : List ByteArray) :
    bs.foldl drawStep s = s := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have idle : drawStep s b = s := by
      cases s with
      | mk l p q a => rcases halt with h | h <;> cases h <;> rfl
    simpa only [List.foldl_cons, idle] using ih

/-- As long as the draw fold finishes in the drawing phase, its attempt counter
counts every input byte string. -/
theorem draw_attempt_count {s : Session} {c a c' k} (bs : List ByteArray)
    (start : s.phase = .drawing c a) (finish : (bs.foldl drawStep s).phase = .drawing c' k) :
    a + bs.length = k := by
  induction bs generalizing s a with
  | nil => exact (Phase.drawing.inj (start.symm.trans finish)).2
  | cons b bs ih =>
    simp only [List.foldl_cons] at finish
    have trans := Receive.attest_draw_phase start b
    split at trans
    · split at trans
      · rw [stopped_fold (.inl trans) bs, trans] at finish
        cases finish
      · split at trans
        · rw [stopped_fold (key := b) (.inr trans) bs, trans] at finish
          cases finish
        · have count := ih trans finish
          simp only [List.length_cons]; omega
    · rw [stopped_fold (key := b) (.inr trans) bs, trans] at finish
      cases finish

theorem observed_draw_return
    (handlers : Census.Pid1HandlerPremises) (machine : Receive.ReachedMachineInv)
    (cov : GateTransferCoverage) (visible : Receive.Pid1VisibleKept)
    (live : Coverage.Pid1LiveFramesOwn) (rets : Receive.Pid1RetAlignedOwn)
    (census : AttestSiteSteps MachineInv)
    {g e w b} (inv : Invariant installed g e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (rx : rxDraw e = some b) :
    ∃ c, AttestReturnEdge MachineInv g e.before w e.decision e.after e.events c ∧ c.nr = 318 := by
  cases hd : drawc e with
  | none => rw [rxDraw_none_of_drawc_none hd] at rx; contradiction
  | some bytes =>
    obtain ⟨c, _, call, pid, nr, _⟩ := drawc_some_iff.mp hd
    rcases e with ⟨s, d, u, es⟩
    have site := AttestDrawSite.attest_getrandom_site handlers machine cov visible live rets inv call pid nr
    have act : actor s d = some pid1 := pid ▸ call_actor call
    have gate : gateSite g s d = .attest := by simp [gateSite, act, site]
    have net : NetworkDecision d = false := by cases d <;> first | rfl | cases call
    have turn : engineTurn s d = false := by simp [engineTurn, act]
    have empty := (census inv (machine inv) net turn gate step).1
    have emits : Emitting g s d := by
      unfold Emitting
      rw [step]
      intro same
      have eq := congrArg Received.draws same.2.2.1
      rw [rxAt_draws_eq, rxAt_draws_eq, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, rx] at eq
      have := congrArg List.length eq
      simp at this
    exact ⟨c, ⟨inv, machine inv, net, turn, gate, step, emits, call, .inr nr, empty⟩, nr⟩

theorem no_draws_at_attempt_zero
    (handlers : Census.Pid1HandlerPremises) (machine : Receive.ReachedMachineInv)
    (cov : GateTransferCoverage) (visible : Receive.Pid1VisibleKept)
    (live : Coverage.Pid1LiveFramesOwn) (rets : Receive.Pid1RetAlignedOwn)
    (census : AttestSiteSteps MachineInv) (heads : DrawCompletionHead MachineInv)
    (setup : DrawingAt 0x401447) {h s w nonce}
    (inv : Invariant installed h s w) (phase : (monAt installed h).session.phase = .drawing nonce 0) :
    (rxAt installed h).draws = [] := by
  rw [rxAt_draws_eq]
  apply List.filterMap_eq_nil_iff.mpr
  intro e mem
  cases rx : rxDraw e with
  | none => rfl
  | some b =>
    exfalso
    obtain ⟨g, tail, eq⟩ := List.append_of_mem mem
    obtain ⟨v, invE⟩ := Sub.Kept.inv_split inv eq
    have step := (last_segment (e := e) (eq ▸ inv.reached)).1
    obtain ⟨c, edge, nr⟩ := observed_draw_return handlers machine cov visible live rets census invE step rx
    obtain ⟨head, mid, t, vt, cut, invT, sel, pc, _⟩ := heads edge nr
    obtain ⟨pre, rest, n, headEq, start⟩ := drawing_prefix_of_head setup invT sel pc
    let suffix := rest ++ mid ++ e :: tail
    have split : h = pre ++ suffix := by simp [eq, cut, headEq, suffix]
    have final := split ▸ phase
    rcases draw_fold_track (later := suffix) start with late | ⟨_, snap⟩
    · exact late (earlyAtt_early (.inl ⟨_, _, final⟩))
    · have agree := congrArg Prod.fst snap
      change (monAt installed (pre ++ suffix)).session.phase = _ at agree
      have count := draw_attempt_count (suffix.filterMap drawc) start (agree.symm.trans final)
      have nil : suffix.filterMap drawc = [] := List.length_eq_zero_iff.mp (by simpa using count)
      have no := List.filterMap_eq_nil_iff.mp nil e
        (show e ∈ suffix by simp [suffix])
      rw [rxDraw_none_of_drawc_none no] at rx
      contradiction

/-- The tag-1 arrival starts a fresh transcript at the initial draw setup. -/
theorem draw_start_origin
    (handlers : Census.Pid1HandlerPremises) (machine : Receive.ReachedMachineInv)
    (cov : GateTransferCoverage) (visible : Receive.Pid1VisibleKept)
    (live : Coverage.Pid1LiveFramesOwn) (rets : Receive.Pid1RetAlignedOwn)
    (census : AttestSiteSteps MachineInv) (heads : DrawCompletionHead MachineInv)
    (arm : DrawingAt 0x400d32) : DrawStartOrigin := by
  have setup : DrawingAt 0x401447 := drawing_at_setup cov machine arm
  intro h s w inv sel pc
  obtain ⟨nonce, phase, challenge⟩ := setup inv sel pc
  exact ⟨nonce, phase,
    no_draws_at_attempt_zero handlers machine cov visible live rets census heads setup inv phase, challenge⟩

end ProvableZdr.Gate.Proof.Pid1Crypto

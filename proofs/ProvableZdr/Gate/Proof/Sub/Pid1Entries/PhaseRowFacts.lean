import ProvableZdr.Gate.Proof.Sub.Kept.Check
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds
import ProvableZdr.Gate.Proof.WriteCensus.Step

/-! # History and instruction facts used by PID 1's phase rows -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Phase
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept

/-! ### History lemmas -/

/-- The edges of a reached history chain: each edge is an engine step, the next edge starts where
it ends, and the last one ends at the reached state. -/
theorem reached_link {m : Model} {h s} (r : Reached m h s) :
    ∀ {pre a post}, h = pre ++ a :: post →
      (post = [] → s = a.after) ∧ (∀ b post', post = b :: post' → b.before = a.after) ∧
      Engine.step P a.before a.decision = .next a.after a.events := by
  induction r with
  | boot => intro pre a post eq; simp at eq
  | @snoc h s d u es _ step ih =>
    intro pre a post eq
    rcases List.eq_nil_or_concat post with rfl | ⟨post', last, rfl⟩
    · obtain ⟨_, hx⟩ := List.append_inj' eq rfl
      cases hx
      exact ⟨fun _ => rfl, fun b post' e => by simp at e, step⟩
    · have eq' : h ++ [⟨s, d, u, es⟩] = (pre ++ a :: post') ++ [last] := by simpa using eq
      obtain ⟨hh, hl⟩ := List.append_inj' eq' rfl
      cases hl
      obtain ⟨ihlast, ihnext, ihstep⟩ := ih hh
      refine ⟨fun e => by simp at e, fun b post'' e => ?_, ihstep⟩
      rcases post' with _ | ⟨c, post'⟩
      · cases e
        exact ihlast rfl
      · cases e
        exact ihnext _ _ rfl

theorem take_succ_append (pre : List Edge) (e : Edge) (rest : List Edge) :
    (pre ++ e :: rest).take (pre.length + 1) = pre ++ [e] := by
  induction pre with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The invariant after an edge of the history. -/
theorem after_inv {h s w} (inv : Invariant installed h s w) {pre e post}
    (eq : h = pre ++ e :: post) : ∃ w', Invariant installed (pre ++ [e]) e.after w' := by
  obtain ⟨last, next, _⟩ := reached_link inv.reached eq
  rcases post with _ | ⟨x, post⟩
  · subst eq
    rw [← last rfl]
    exact ⟨w, inv⟩
  · have pos : h[pre.length + 1]? = some x := by simp [eq]
    obtain ⟨w', inv'⟩ := inv.prefix (pre.length + 1) x pos
    have take : h.take (pre.length + 1) = pre ++ [e] := by rw [eq]; exact take_succ_append _ _ _
    rw [take, next x post rfl] at inv'
    exact ⟨w', inv'⟩

/-! ### Calls at live positions -/

/-- A saved PID-1 call was issued at a measured syscall row with its number. -/
theorem saved_row {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    ((Pid1Prov.savedIssueContext entry).RIP.toNat,
      (Engine.syscallNumber entry.context).toNat) ∈ Coverage.syscallRows := by
  obtain ⟨pc, rip, regs, _, _⟩ :=
    Sub.Pid1Stack.measured_of_carries mi found carries
  have at_ : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    show BitVec.sub entry.returnPoint.rip 2 = pc
    rw [rip]
    show pc + 2 - 2 = pc
    exact BitVec.add_sub_cancel pc 2
  rw [at_]
  exact regs.row

/-- No syscall row lies in the span. -/
def noSys (p : Span) : Bool := Coverage.syscallRows.all fun row => !p.has row.1

/-- No crypto call lies in the span. -/
def noCrypto (p : Span) : Bool := ReleasePC.cryptoCalls.all fun row => !p.has row.1

theorem not_has {p : Span} {pc : Nat} (has : p.has pc = false) (lo : p.lo ≤ pc) (hi : pc ≤ p.hi) :
    False := by
  rw [Span.has, Bool.and_eq_false_iff] at has
  rcases has with x | x <;> simp_all

theorem sys_off {p : Span} (none : noSys p = true) {s : KernelState} (mi : MachineInv s)
    {task entry} (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) {k : List Edge}
    (on : onSpan k (Pid1Prov.savedIssueContext entry) p) : False := by
  have row := saved_row mi found carries
  have off := List.all_eq_true.mp none _ row
  simp only [Bool.not_eq_true'] at off
  exact not_has off on.1 on.2.1

theorem crypto_off {p : Span} (none : noCrypto p = true) {im e ret} (call : CryptoCall im e ret)
    {k : List Edge} (on : onSpan k (ThreadContext.capture e.before) p) : False := by
  have off := List.all_eq_true.mp none _ call.call
  simp only [Bool.not_eq_true'] at off
  exact not_has off on.1 on.2.1

/-- A span of a row whose spans hold no syscall row and no crypto call. -/
theorem calls_quiet {r : Row} {p : Span} (sys : noSys p = true) (crypto : noCrypto p = true) :
    CallMisses r p where
  pending := fun _ parts call on => by
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact (sys_off sys parts.machine found (Or.inl phase) on).elim
  blocked := fun _ parts task entry wait found phase on =>
    (sys_off sys parts.machine found (Or.inr (Or.inl ⟨wait, phase⟩)) on).elim
  crypto := fun _ _ call on => (crypto_off crypto call on).elim

theorem effectAt (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc) : (row.effect (attemptState s i.bits)).Holds s u :=
  (WriteCensus.gateStepExactBacking row inv.endpoint.refined.machine active pc step).1

/-- The anchor step of a row is an engine step. -/
theorem anchor_step {h s w} (inv : Invariant installed h s w) {h0 e0 rest i}
    (eq : h = h0 ++ e0 :: rest) (dec : e0.decision = .run i) :
    Engine.step P e0.before (.run i) = .next e0.after e0.events := by
  have := (reached_link inv.reached eq).2.2
  rwa [dec] at this

/-- A selected PID 1's `RSP` lies in the generated interval of its RIP. -/
theorem rsp_in {h : List Edge} {s : KernelState} (b : Sub.Pid1Stack.Pid1RspBounds h s)
    (sel : Control.selected s) :
    (Sub.Pid1Stack.rspIn s.RIP.toNat).1 ≤ (s.regValue .rsp).toNat ∧
      (s.regValue .rsp).toNat ≤ (Sub.Pid1Stack.rspIn s.RIP.toNat).2 :=
  Sub.Pid1Stack.rspIn_ctx (b.visible _ (Control.activeContext sel.1 sel.2)).1

/-- PID 1 stays selected across its own step at a census row. -/
theorem selected_after (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc) : Control.selected u := by
  have ext := (WriteCensus.gateStepExactBacking row inv.endpoint.refined.machine active pc step).2
  exact ⟨by rw [ext]; exact active.1, by rw [ext]; exact active.2⟩

end ProvableZdr.Gate.Proof.Pid1Entries.Phase

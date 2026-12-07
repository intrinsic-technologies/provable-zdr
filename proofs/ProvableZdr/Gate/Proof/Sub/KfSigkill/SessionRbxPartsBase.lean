import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds
import ProvableZdr.Gate.Contracts.Reply.EdgeCut

/-! # Session row helpers below the source-facts record

A history split gives both the executed anchor step and the parts at every earlier source.
The stack and call projections also serve the saved-word rows at the seal header. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.SessionRbxParts
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov Sub.Kept

abbrev Past (h : List Edge) := ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before

theorem past_prefix {h pre e tail} (past : Past h) (cut : h = pre ++ e :: tail) : Past pre :=
  fun {p x xs} eq => past (pre := p) (tail := xs ++ e :: tail) (by simp [cut, eq])

abbrev ctxOf (s : KernelState) := ThreadContext.capture s

theorem here_of {s : KernelState} (sel : Control.selected s) : Here s (ctxOf s) :=
  here_capture sel

theorem anchor_step {h s w} (inv : Invariant installed h s w) {pre e tail i}
    (cut : h = pre ++ e :: tail) (dec : e.decision = .run i) :
    Engine.step P e.before (.run i) = .next e.after e.events := by
  rw [← dec]
  exact (last_segment (cut ▸ inv.reached)).1

theorem after_inv {h s w} (inv : Invariant installed h s w) {pre e tail}
    (cut : h = pre ++ e :: tail) : ∃ w', Invariant installed (pre ++ [e]) e.after w' :=
  Contracts.Reply.after_edge inv cut

theorem effectAt (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc) : (row.effect (attemptState s i.bits)).Holds s u :=
  (row.step inv.endpoint.refined.machine sel pc step).1

theorem selected_after (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc) : Control.selected u := by
  have ext := (row.step inv.endpoint.refined.machine sel pc step).2
  exact ⟨by rw [ext]; exact sel.1, by rw [ext]; exact sel.2⟩

theorem pc_of_at {s : KernelState} {p : Span} {a : Nat} (l : p.lo = a) (r : p.hi = a)
    (lo : p.lo ≤ (ctxOf s).RIP.toNat) (hi : (ctxOf s).RIP.toNat ≤ p.hi)
    (small : a < 2 ^ 64 := by decide) : s.RIP = BitVec.ofNat 64 a := by
  have e : s.RIP.toNat = a := by
    have : (ctxOf s).RIP.toNat = a := by omega
    exact this
  apply BitVec.eq_of_toNat_eq
  rw [e]
  exact (Nat.mod_eq_of_lt small).symm

/-- A selected PID 1's `RSP` lies in the generated interval of its RIP. -/
theorem rsp_in {h : List Edge} {s : KernelState} (b : Sub.Pid1Stack.Pid1RspBounds h s)
    (sel : Control.selected s) :
    (Sub.Pid1Stack.rspIn s.RIP.toNat).1 ≤ (s.regValue .rsp).toNat ∧
      (s.regValue .rsp).toNat ≤ (Sub.Pid1Stack.rspIn s.RIP.toNat).2 :=
  Sub.Pid1Stack.rspIn_ctx (b.visible _ (Control.activeContext sel.1 sel.2)).1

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

end ProvableZdr.Gate.Proof.KfSigkill.SessionRbxParts

import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.AttestMonitorLeaves

/-! # The ATTEST retry loop history

`ZdrInstance.attestRetryHistory`, and the stronger `AttestRetryOrigin` that
also discharges `AttestDrawingOrigin` for `attestValid` and `attestRefined`,
from the retry-loop invariant at the loop head 0x401450 (`mov rdi,rbp`
before the getrandom CALL at 0x401453).

The loop in gate_phase:
```
401447  nop                      ; R15 = 8 (set at 0x401434)
401450  mov rdi,rbp              ; loop head
401453  call getrandom wrapper   ; 32 bytes into the seed buffer 0x4479f0
401458  cmp rax,0x20 ; jne 4057dd
401547  call p256_secret_key_from_bytes
40191a  call p256_secret_key_public_key     ; R14B = both succeeded
401db1  test r14b ; jne 402d20   ; accepted
401db7  dec r15d ; jne 401450    ; retry while draws remain
401dc0  jmp 4057dd               ; exhausted
```

`HeadFacts h s` (the invariant at a head visit): since the drawing start
`pre` (`DrawOrigin`: the monitor is in `.drawing nonce 0`, no draw has
completed and the transcript challenge is `nonce`) every edge is an
`AttestDrawEdge`; the completed draws are fewer than eight rejected 32-byte
scalars; R15 plus their number is eight. `head_facts` proves it by strong
induction on the history from two segment facts, and
`attest_retry_origin_of_loop` concludes from three more:
* `DrawStartOrigin`: the transcript at the draw-setup row 0x401447;
* `RetryHeadOrigin`: the previous visit to 0x401450 is either absent (reached
  from 0x401447 with R15 = 8) or one iteration earlier; that iteration completed
  exactly one draw, a rejected 32-byte scalar, and decremented a nonzero R15;
* `AcceptOrigin`: 0x402d20 is reached one iteration after a head visit, and
  that iteration completed exactly one draw, an accepted scalar;
* `DrawCompletionHead`: a getrandom completion at the ATTEST site follows a
  head visit with no draw in between;
* `IoctlCompletionAccept`: an NSM ioctl completion at the ATTEST site follows
  a visit to 0x402d20 with no draw in between.
-/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser Standards.SECG.ECC

/-- The monitor has just started drawing: no draw has completed and the
transcript challenge is the monitor's nonce. -/
def DrawOrigin (h : List Edge) (nonce : ByteArray) : Prop :=
  (monAt installed h).session.phase = .drawing nonce 0 ∧ (rxAt installed h).draws = [] ∧
    challenge (rxAt installed h) = some nonce

/-- `h` extends a drawing start by draw edges that completed `draws`. -/
def DrawSpan (h : List Edge) (draws : List ByteArray) : Prop :=
  ∃ pre later nonce, h = pre ++ later ∧ DrawOrigin pre nonce ∧
    (∀ e ∈ later, Receive.AttestDrawEdge e) ∧ (rxAt installed later).draws = draws

/-- 32-byte scalars rejected by the secret-key decoder. -/
def Rejected (bad : List ByteArray) : Prop :=
  ∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none

/-- The retry-loop invariant at a visit to the loop head 0x401450. -/
def HeadFacts (h : List Edge) (s : KernelState) : Prop :=
  ∃ bad, DrawSpan h bad ∧ Rejected bad ∧ bad.length < 8 ∧ (s.regValue .r15).toNat + bad.length = 8

/-! ## Segment facts (named premises) -/

/-- Named premise (`attestNoDrawBeforeDrawing` plus the monitor/input
synchronisation of the
completed challenge read). At the draw-setup row 0x401447 the monitor has
just started drawing. -/
def DrawStartOrigin : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401447 →
    ∃ nonce, DrawOrigin h nonce

/-- Named premise (the loop body). The previous PID 1 visit to the
loop head: none, the head having been reached from 0x401447 with R15 = 8;
or one iteration earlier, which completed exactly one draw `b`, a rejected
32-byte scalar (`cmp rax,0x20` passed and R14B = 0 at 0x401db1), and
decremented R15 without reaching zero (`dec r15d; jne` at 0x401db7). -/
def RetryHeadOrigin : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401450 →
    (∃ pre mid t v, h = pre ++ mid ∧ Invariant installed pre t v ∧ Control.selected t ∧ t.RIP = 0x401447 ∧
        (∀ e ∈ mid, Receive.AttestDrawEdge e) ∧ (rxAt installed mid).draws = [] ∧
        (s.regValue .r15).toNat = 8) ∨
    (∃ pre mid t v b, h = pre ++ mid ∧ mid ≠ [] ∧ Invariant installed pre t v ∧ Control.selected t ∧
        t.RIP = 0x401450 ∧ (∀ e ∈ mid, Receive.AttestDrawEdge e) ∧ (rxAt installed mid).draws = [b] ∧
        b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none ∧
        (t.regValue .r15).toNat = (s.regValue .r15).toNat + 1 ∧ (s.regValue .r15).toNat ≠ 0)

/-- Named premise (the loop body). The acceptance target 0x402d20
is reached one iteration after a head visit; that iteration completed exactly
one draw, a 32-byte scalar accepted by the decoder (R14B = 1 at 0x401db1). -/
def AcceptOrigin : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402d20 →
    ∃ pre mid t v key scalar, h = pre ++ mid ∧ Invariant installed pre t v ∧ Control.selected t ∧
      t.RIP = 0x401450 ∧ (∀ e ∈ mid, Receive.AttestDrawEdge e) ∧ (rxAt installed mid).draws = [key] ∧
      key.size = 32 ∧ Keys.decodeSecret Hpke.domain key = some scalar

/-- Named premise (the getrandom tail). A getrandom completion at
the ATTEST site is the first reply to the wrapper CALL at 0x401453; the MOV
at the loop head precedes it, and nothing in between completes a draw. -/
def DrawCompletionHead (M : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge M h s w d u es c → c.nr = 318 →
    ∃ pre mid t v, h = pre ++ mid ∧ Invariant installed pre t v ∧ Control.selected t ∧ t.RIP = 0x401450 ∧
      (∀ e ∈ mid, Receive.AttestDrawEdge e) ∧ (rxAt installed mid).draws = []

/-- Named premise (the ioctl tail). An NSM ioctl completion at
the ATTEST site follows a visit to the acceptance target 0x402d20, and
nothing in between completes a draw or changes the NSM log. -/
def IoctlCompletionAccept (M : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge M h s w d u es c → c.nr = 16 →
    ∃ pre mid t v, h = pre ++ mid ∧ Invariant installed pre t v ∧ Control.selected t ∧ t.RIP = 0x402d20 ∧
      (∀ e ∈ mid, Receive.AttestDrawEdge e) ∧ (rxAt installed mid).draws = []

/-! ## Draw edges from the census -/

/-- A network edge is a draw edge: every socket is a VSOCK socket. -/
theorem network_draw_edge {s id ev u es} (mi : MachineInv s)
    (step : Engine.step P s (.network id ev) = .next u es) :
    Receive.AttestDrawEdge ⟨s,.network id ev,u,es⟩ := by
  obtain ⟨output, log⟩ := (network_silent step (network_no_events mi.sockets step)).isolated
  exact ⟨output, log, .inl rfl⟩

/-- At the ATTEST site a call-free non-network edge is a draw edge (census). -/
theorem census_draw_edge {M : KernelState → Prop} (census : AttestSiteSteps M) {h s w d u es}
    (inv : Invariant installed h s w) (mi : M s) (network : NetworkDecision d = false)
    (turn : engineTurn s d = false) (site : gateSite h s d = .attest)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = none) :
    Receive.AttestDrawEdge ⟨s,d,u,es⟩ := by
  obtain ⟨empty, _, logged⟩ := census inv mi network turn site step
  refine ⟨by simp [empty], ?_, .inl call⟩
  apply Classical.byContradiction
  intro changed
  obtain ⟨c, found, _⟩ := logged changed
  rw [call] at found
  cases found

/-- An interval of call-free edges, each a network edge or a non-engine edge at
the ATTEST site, consists of draw edges and completes no draw. -/
theorem quiet_interval_draws (census : AttestSiteSteps MachineInv) (machine : Receive.ReachedMachineInv)
    {pre mid : List Edge} {t w} (inv : Invariant installed (pre ++ mid) t w)
    (quiet : ∀ g e rest, mid = g ++ e :: rest → e.call = none ∧
      (NetworkDecision e.decision = false →
        engineTurn e.before e.decision = false ∧ gateSite (pre ++ g) e.before e.decision = .attest)) :
    (∀ e ∈ mid, Receive.AttestDrawEdge e) ∧ (rxAt installed mid).draws = [] := by
  have each : ∀ e ∈ mid, e.call = none ∧ Receive.AttestDrawEdge e := by
    intro e mem
    obtain ⟨g, rest, cut⟩ := List.append_of_mem mem
    obtain ⟨call, owned⟩ := quiet g e rest cut
    have full : pre ++ mid = (pre ++ g) ++ e :: rest := by simp [cut]
    have inv' : Invariant installed ((pre ++ g) ++ e :: rest) t w := full ▸ inv
    obtain ⟨v, arch⟩ := inv'.prefix (pre ++ g).length e (by simp)
    have src : Invariant installed (pre ++ g) e.before v := by rw [List.take_left] at arch; exact arch
    have step := (CallSetup.last_segment (e := e) inv'.reached).1
    have mi := machine src
    refine ⟨call, ?_⟩
    rcases e with ⟨s, d, u, es⟩
    cases net : NetworkDecision d with
    | true =>
      cases d with
      | network id ev => exact network_draw_edge mi step
      | _ => cases net
    | false =>
      obtain ⟨turn, site⟩ := owned net
      exact census_draw_edge census src mi net turn site step call
  refine ⟨fun e mem => (each e mem).2, ?_⟩
  change mid.filterMap _ = []
  apply List.filterMap_eq_nil_iff.mpr
  intro e mem
  simp [(each e mem).1]

/-! A completion interval normally starts with the user edge that issues the
getrandom or ioctl wrapper.  Keep that edge explicit when a caller splits the
interval at the initiating CALL.  Its `call = none` fact is the ordinary
instruction edge, while the remaining suffix uses the same call-free census
as `quiet_interval_draws`. -/

/-! ## The invariant -/

theorem DrawSpan.start {h : List Edge} {nonce : ByteArray} (origin : DrawOrigin h nonce) : DrawSpan h [] :=
  ⟨h, [], nonce, by simp, origin, by simp, by simp [rxAt, received]⟩

theorem DrawSpan.extend {h : List Edge} {d : List ByteArray} (span : DrawSpan h d) {mid : List Edge}
    (edges : ∀ e ∈ mid, Receive.AttestDrawEdge e) {d' : List ByteArray}
    (draws : (rxAt installed mid).draws = d') : DrawSpan (h ++ mid) (d ++ d') := by
  obtain ⟨pre, later, nonce, rfl, origin, before, seen⟩ := span
  refine ⟨pre, later ++ mid, nonce, List.append_assoc .., origin, ?_, ?_⟩
  · intro e mem
    exact (List.mem_append.mp mem).elim (before e) (edges e)
  · rw [draws_append, seen, draws]

/-- The retry-loop invariant at every reached visit to the loop head. -/
theorem head_facts (first : DrawStartOrigin) (back : RetryHeadOrigin) :
    ∀ (n : Nat) {h s w}, h.length < n → Invariant installed h s w → Control.selected s →
      s.RIP = 0x401450 → HeadFacts h s
  | 0, _, _, _, bound, _, _, _ => absurd bound (Nat.not_lt_zero _)
  | n+1, h, s, w, bound, inv, on, pc => by
    rcases back inv on pc with ⟨pre, mid, t, v, split, atPre, onT, pcT, edges, none, r15⟩ |
        ⟨pre, mid, t, v, b, split, ne, atPre, onT, pcT, edges, one, size, rejected, dec, live⟩
    · obtain ⟨nonce, origin⟩ := first atPre onT pcT
      have span := (DrawSpan.start origin).extend edges none
      rw [List.nil_append, ← split] at span
      exact ⟨[], span, by simp [Rejected], by decide, by simp [r15]⟩
    · have pos : 0 < mid.length := by
        cases mid with
        | nil => exact absurd rfl ne
        | cons _ _ => simp
      have shorter : pre.length < n := by
        rw [split, List.length_append] at bound
        omega
      obtain ⟨bad, span, invalid, _, count⟩ := head_facts first back n shorter atPre onT pcT
      have span' := span.extend edges one
      rw [← split] at span'
      refine ⟨bad ++ [b], span', ?_, ?_, ?_⟩
      · intro x mem
        rcases List.mem_append.mp mem with old | new
        · exact invalid x old
        · obtain rfl := List.mem_singleton.mp new
          exact ⟨size, rejected⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp only [List.length_append, List.length_singleton]
        omega

/-- `AttestRetryOrigin` from the retry-loop segment facts. -/
theorem attest_retry_origin_of_loop {M : KernelState → Prop} (first : DrawStartOrigin)
    (back : RetryHeadOrigin) (accept : AcceptOrigin) (draw : DrawCompletionHead M)
    (ioctl : IoctlCompletionAccept M) : AttestRetryOrigin M := by
  intro h s w d u es c edge
  have heads {g t v} (inv : Invariant installed g t v) (on : Control.selected t) (pc : t.RIP = 0x401450) :
      HeadFacts g t := head_facts first back (g.length + 1) (Nat.lt_succ_self _) inv on pc
  have finish {ds : List ByteArray} (span : DrawSpan h ds) (bad : List ByteArray) (bound : bad.length < 8)
      (invalid : Rejected bad) (order : ds = bad ∨ ∃ key scalar, ds = bad ++ [key] ∧ key.size = 32 ∧
        Keys.decodeSecret Hpke.domain key = some scalar) :
      ∃ (pre later : List Edge) (nonce : ByteArray) (bad : List ByteArray), h = pre ++ later ∧
        (monAt installed pre).session.phase = .drawing nonce 0 ∧
        (rxAt installed pre).draws = [] ∧ challenge (rxAt installed pre) = some nonce ∧
        (∀ e ∈ later, Receive.AttestDrawEdge e) ∧ bad.length < 8 ∧
        (∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none) ∧
        ((rxAt installed later).draws = bad ∨
          ∃ key scalar, (rxAt installed later).draws = bad ++ [key] ∧ key.size = 32 ∧
            Keys.decodeSecret Hpke.domain key = some scalar) := by
    obtain ⟨pre, later, nonce, split, ⟨phase, noEarly, chal⟩, edges, seen⟩ := span
    exact ⟨pre, later, nonce, bad, split, phase, noEarly, chal, edges, bound, invalid, seen ▸ order⟩
  rcases edge.number with n16 | n318
  · obtain ⟨pre, mid, t, v, split, atPre, onT, pcT, edges, none⟩ := ioctl edge n16
    obtain ⟨pre', mid', t', v', key, scalar, split', atHead, onH, pcH, edges', one, size, decoded⟩ :=
      accept atPre onT pcT
    obtain ⟨bad, span, invalid, bound, _⟩ := heads atHead onH pcH
    have span' := (span.extend edges' one).extend edges none
    rw [← split', ← split, List.append_nil] at span'
    exact finish span' bad bound invalid (.inr ⟨key, scalar, rfl, size, decoded⟩)
  · obtain ⟨pre, mid, t, v, split, atPre, onT, pcT, edges, none⟩ := draw edge n318
    obtain ⟨bad, span, invalid, bound, _⟩ := heads atPre onT pcT
    have span' := span.extend edges none
    rw [← split, List.append_nil] at span'
    exact finish span' bad bound invalid (.inl rfl)

end ProvableZdr.Gate.Proof.Pid1Crypto

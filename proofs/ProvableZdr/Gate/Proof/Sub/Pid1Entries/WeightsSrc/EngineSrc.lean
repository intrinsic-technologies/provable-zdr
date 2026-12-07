import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # The "kept since" engine with source facts at each obligation

A copy of `Sub.Kept`'s engine (`Kept/Engine.lean`) whose obligations see `SourceFacts` at the
state where they are asked instead of `Parts`: the by-hand stores (`OwnStepKeepsS`), the call
buffers (`CallMissesS`) and the dead spans (`NeverS`). The engine's induction carries
`SourceFacts` down the history (`src_prefix`), and every step that needs `Parts` takes it from
`parts_of_src`. A store whose bound comes from an earlier fact on the archive (a register loaded
from a slot proved with `SourceFacts`, e.g. a scrub loop's length bound) fits here. The original
obligations convert (`OwnStepKeeps.toS`, `CallMissesP.toS`, `Never.toS`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Pid1Entries.WeightsSrc
open Sub.Kept

/-- A store bound proved by hand with the source facts at the step's source. -/
def OwnStepKeepsS (r : Row) (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = pc → (∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) →
    Engine.step P s (.run i) = .next u es →
    ∀ a, r.Q a → Control.gateByte u a = Control.gateByte s a

/-- `CallMisses` with the source facts where each obligation is asked. -/
structure CallMissesS (r : Row) (p : Span) : Prop where
  pending : ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
    ∀ call : KernelData.PendingSyscall s.external pid1,
      onSpan h (Pid1Prov.savedIssueContext call.entry) p →
      AvoidRel.SyscallWriteDisjoint r.Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context)
  blocked : ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
    ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      onSpan h (Pid1Prov.savedIssueContext entry) p → PrefixResume.WaitWriteDisjoint r.Q pid1 wait
  crypto : ∀ {h w im e ret}, Invariant installed h e.before w → SourceFacts h e.before →
    CryptoCall im e ret → onSpan h (ThreadContext.capture e.before) p →
    ∀ a, r.Q a → ¬ CryptoBridge.inRange (im.output e.after) a

theorem CallMissesP.toS {r : Row} {p : Span} (c : CallMissesP r p) : CallMissesS r p :=
  ⟨fun inv src => c.pending inv (parts_of_src src) (past_of_src src),
    fun inv src => c.blocked inv (parts_of_src src) (past_of_src src),
    fun inv src => c.crypto inv (parts_of_src src) (past_of_src src)⟩

/-- `CallsOK` with `CallMissesS`. -/
def CallsOKS (r : Row) : Prop := r.bytes = [] ∨ ∀ p ∈ r.live, CallMissesS r p

/-- PID 1 is never in the span, at a state with source facts. -/
def NeverS (p : Span) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → ∀ ctx, Here s ctx → ¬ onSpan h ctx p

theorem Never.toS {p : Span} (n : Never p) : NeverS p :=
  fun inv src => n inv (parts_of_src src) (past_of_src src)

/-- The checks and proofs a row comes with. -/
structure CheckedS (r : Row) : Prop where
  closed : r.closed = true
  hand : ∀ pc ∈ r.byHand, OwnStepKeepsS r pc
  calls : CallsOKS r
  never : ∀ p ∈ r.dead, NeverS p

/-! ## Bytes across one edge -/

theorem own_bytesS {r : Row} (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeepsS r pc) {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true) {p : Span}
    (mem : p ∈ r.live) (on : onSpan h (ThreadContext.capture s) p)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, r.Q a → Control.gateByte u a = Control.gateByte s a := by
  intro a q
  obtain ⟨_, _, _, _, writes⟩ := liveOK_parts (Row.closed_live closed mem)
  have has : p.has s.RIP.toNat = true := Span.has_iff.mpr ⟨on.1, on.2.1⟩
  by_cases byHand : r.byHand.contains s.RIP.toNat = true
  · exact hand _ (by simpa using byHand) inv src active rfl ⟨p, mem, on⟩ step a q
  · refine own_bytes_of_ok inv (parts_of_src src) (past_of_src src) active reached
      (fun wk row => ?_) step a q
    rcases writes (s.RIP, wk) row has with bh | ok
    · exact absurd (by simpa using bh) byHand
    · exact ok

theorem nonOwn_bytesS {r : Row} (closed : r.closed = true)
    (calls : CallsOKS r) {h : List Edge} {s u : KernelState} {w : Cursor}
    {d : Decision} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬Control.selected s)
    (guard : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
      ∃ p ∈ r.live, onSpan h (Pid1Prov.savedIssueContext entry) p) :
    ∀ a, r.Q a → Control.gateByte u a = Control.gateByte s a := by
  intro a q
  rcases calls with nb | calls
  · obtain ⟨b, bm, _⟩ := q
    simp [nb] at bm
  refine peer_step_bytes (fun b qb => Row.closed_bytes closed qb) inv (parts_of_src src) step notOwn
    (fun call => ?_) (fun task entry wait found phase => ?_) a q
  · obtain ⟨p, mem, on⟩ := guard call.task call.entry (TaskAt.lookup call.toTaskAt)
      (.inl (pending_phase call))
    exact (calls p mem).pending inv src call on
  · obtain ⟨p, mem, on⟩ := guard task entry found (.inr (.inl ⟨wait, phase⟩))
    exact (calls p mem).blocked inv src task entry wait found phase on

/-! ## The engine -/

theorem not_on_outsideS {r : Row} (ck : CheckedS r) {p : Span} (mem : p ∈ r.live) {h : List Edge}
    {ctx : ThreadContext} (on : onSpan h ctx p)
    (out : ctx.RIP.toNat < 0x400000 ∨ 0x407000 ≤ ctx.RIP.toNat) : False := by
  have sp := spanOK_iff.mp (liveOK_parts (Row.closed_live ck.closed mem)).1
  have := on.1
  have := on.2.1
  omega

theorem src_regsS {r : Row} (ck : CheckedS r) {pc : Nat} {fl : Flow} (rowMem : (pc, fl) ∈ successors)
    (notSys : ∀ c, fl ≠ .syscall c) {p : Span} (mem : p ∈ r.live) (has : p.has pc = true) :
    regsOK r pc = true := by
  have ok := ((liveOK_parts (Row.closed_live ck.closed mem)).2.2.1 _ rowMem).2 has
  cases fl with
  | syscall c => exact (notSys c rfl).elim
  | invalid => cases ok
  | next _ => exact ok
  | call _ _ => exact ok
  | ret => exact ok

/-! ## PID 1's own gate instruction -/

/-- At the source of an own gate step that is not an anchor step, a covered position is live and
carries the fact. -/
theorem gate_sourceS {r : Row} (ck : CheckedS r) {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s) (old : r.Track h s)
    (active : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true)
    (notA : ¬ r.Anchored h ⟨s, .run i, u, es⟩) {k : List Nat}
    (c : r.cov s.RIP.toNat k = true) (pre : k <+: callSites h) :
    ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p ∧
      r.Since h s (ThreadContext.capture s).get := by
  rcases cov_here (ctx := ThreadContext.capture s) c pre with ⟨p, mem, on⟩ | ⟨a, mem, on⟩ |
      ⟨p, mem, on⟩
  · exact ⟨p, mem, on, old.holds _ (here_capture active) ⟨p, mem, on⟩⟩
  · exact (notA (.inl ⟨reached, a, mem, on⟩)).elim
  · exact (ck.never p mem inv src _ (here_capture active) on).elim

/-- An own gate step from a live position that is not an anchor step. -/
theorem gate_extendS {r : Row} (ck : CheckedS r) {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true)
    (step : Engine.step P s (.run i) = .next u es) {p : Span} (mem : p ∈ r.live)
    (on : onSpan h (ThreadContext.capture s) p) (since : r.Since h s (ThreadContext.capture s).get)
    {val' : X86.Syntax.Reg → BitVec 64} (regs : ∀ reg ∈ r.regs, val' reg = s.regValue reg)
    (notA : ¬ r.Anchored h ⟨s, .run i, u, es⟩) : r.Since (h ++ [⟨s, .run i, u, es⟩]) u val' :=
  since.extend regs (own_bytesS ck.closed ck.hand inv src active reached mem on step)
    (stay_of (here_capture active) mem on) (fun _ _ _ => notA)

/-- An own ordinary gate step whose target is selected, given where its source is covered. -/
theorem track_ownS {r : Row} (ck : CheckedS r) {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s) (old : r.Track h s)
    (active : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true)
    (step : Engine.step P s (.run i) = .next u es) (selU : Control.selected u)
    (regs : ∀ {p}, p ∈ r.live → onSpan h (ThreadContext.capture s) p →
      ∀ reg ∈ r.regs, u.regValue reg = s.regValue reg)
    (cover : ∀ p ∈ r.live, onSpan (h ++ [⟨s, .run i, u, es⟩]) (ThreadContext.capture u) p →
      ∃ k, r.cov s.RIP.toNat k = true ∧ k <+: callSites h)
    (inCall : r.InCall (h ++ [⟨s, .run i, u, es⟩]) u) :
    r.Track (h ++ [⟨s, .run i, u, es⟩]) u := by
  refine ⟨fun ctx here liveU => ?_, inCall⟩
  obtain rfl := here_selected selU here
  obtain ⟨p, mem, on⟩ := liveU
  by_cases A : r.Anchored h ⟨s, .run i, u, es⟩
  · exact Row.Since.anchor inv active A (fun _ _ => rfl)
  · obtain ⟨k, c, pre⟩ := cover p mem on
    obtain ⟨p', mem', on', since⟩ := gate_sourceS ck inv src old active reached A c pre
    exact gate_extendS ck inv src active reached step mem' on' since (regs mem' on') A

/-- A live target of a `.next` row: the source is covered under the same chain. -/
theorem next_coverS {r : Row} (ck : CheckedS r) {h h' : List Edge} {pc : Nat} {ts : List Nat}
    {u : KernelState} {p : Span} (mem : p ∈ r.live) (on : onSpan h' (ThreadContext.capture u) p)
    (rowMem : (pc, Flow.next ts) ∈ successors) (uIn : u.RIP.toNat ∈ ts)
    (sites : callSites h' = callSites h ∨ callSites h' = []) :
    ∃ k, r.cov pc k = true ∧ k <+: callSites h := by
  have e := ((liveOK_parts (Row.closed_live ck.closed mem)).2.2.1 _ rowMem).1
  simp only [edgeOK] at e
  have any : ts.any p.has = true := List.any_eq_true.mpr ⟨_, uIn, has_of_on on⟩
  refine ⟨p.chain, imp_of_not_or e any, ?_⟩
  rcases sites with eq | eq
  · exact eq ▸ on.2.2
  · have chain := on.2.2
    rw [eq] at chain
    rw [List.prefix_nil.mp chain]
    exact List.nil_prefix

theorem track_gateS {r : Row} (ck : CheckedS r) {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s) (old : r.Track h s)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) : r.Track (h ++ [⟨s, .run i, u, es⟩]) u := by
  have reached := Census.gate_reached_of_gateInstruction gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have okF := rowFn_of_mem mem
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, _, _, _⟩ := spec
    have rowMem : (s.RIP.toNat, Flow.syscall (s.RIP.toNat + 2)) ∈ successors := row_mem mem
    have site := sys_site rowMem
    have okR := List.all_eq_true.mp Sub.Pid1Stack.allEntries_rspOk _ mem
    simp only [Sub.Pid1Stack.entryRspOk, Bool.and_eq_true] at okR
    have csEq : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
      rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) okR.2]
      rfl
    have scrubNone : Control.scrubContext u = none := by
      simp [Control.scrubContext, found, phase, bind, Option.bind]
    have carries : Coverage.Carries task.phase entry := .inl phase
    obtain ⟨rip, regsEq⟩ := issue_regs inv active site step found carries
    have notA : ¬ r.Anchored h ⟨s, .run i, u, es⟩ := by
      intro A
      obtain ⟨a, amem, aon⟩ := anchored_gate inv active reached step A
      have := (anchorOK_parts (Row.closed_anchor ck.closed amem)).2.1 _ rowMem (has_of_on aon)
      cases this
    refine ⟨fun ctx here liveU => ?_, fun ctx f tail shown => ?_⟩
    · rcases here with shown | ⟨t', e', f', c', rfl⟩
      · rw [scrubNone] at shown
        cases shown
      · cases Option.some.inj (found.symm.trans f')
        have ee : e' = entry := carries_inj c' carries
        subst ee
        obtain ⟨p, mem, on⟩ := liveU
        have hR : (Pid1Prov.savedIssueContext e').RIP.toNat =
            (ThreadContext.capture s).RIP.toNat := by rw [rip]; rfl
        have on' : onSpan h (ThreadContext.capture s) p := by
          obtain ⟨l1, l2, l3⟩ := on
          rw [hR] at l1 l2
          rw [callSites_of csEq] at l3
          exact ⟨l1, l2, l3⟩
        have since := old.holds _ (here_capture active) ⟨p, mem, on'⟩
        have srcOk := ((liveOK_parts (Row.closed_live ck.closed mem)).2.2.1 _ rowMem).2
          (has_of_on on')
        refine since.extend (fun reg m => regsEq reg ?_)
          (own_bytesS ck.closed ck.hand inv src active reached mem on' step)
          (stay_of (here_capture active) mem on') (fun _ _ _ => notA)
        have notS := List.all_eq_true.mp srcOk reg m
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> simp [sysAssigned] at notS
    · rw [scrubNone] at shown
      cases shown
  | ord se np =>
    obtain ⟨row, holds, next⟩ := spec
    have selU : Control.selected u :=
      ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
    cases se with
    | retPop =>
      obtain ⟨rfl, f, tail, cs, csU, urip⟩ := ret_target inv (parts_of_src src) active mem holds next
      have retRow : (s.RIP.toNat, Flow.ret) ∈ successors := row_mem mem
      have member : f ∈ callStack h := cs ▸ List.mem_cons_self
      obtain ⟨_, _, _, contEq⟩ := frame_fn inv member
      have frow := selected_top_frame_flow inv (parts_of_src src) (past_of_src src) active reached cs
      have uN : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by rw [urip, contEq]
      have uR : ReleasePC.reached u.RIP.toNat = true := by
        rw [uN]
        exact call_cont_reached frow (ret_fn retRow)
      refine track_ownS ck inv src old active reached step selU
        (fun mem' on' => own_regs (src_regsS ck retRow (by intro c hc; cases hc) mem'
          (has_of_on on')) inv active rfl step) (fun p pm on => ?_) (inCall_of_reached selU uR)
      have e := ((liveOK_parts (Row.closed_live ck.closed pm)).2.2.1 _ frow).1
      simp only [edgeOK, Bool.and_eq_true] at e
      have hasC : p.has (Sub.Pid1Stack.callPC f + f.length) = true := by
        rw [← uN]
        exact has_of_on on
      have c := List.all_eq_true.mp (imp_of_not_or e.2 hasC) _ (mem_retsOf retRow)
      refine ⟨Sub.Pid1Stack.callPC f :: p.chain, c, ?_⟩
      rw [callSites_of cs]
      have chain := on.2.2
      rw [callSites_of csU] at chain
      exact (List.prefix_cons_inj _).mpr chain
    | callPush n =>
      obtain ⟨t, shape, _, _⟩ := call_row mem
      have urip : u.RIP = t := by
        rcases shape with rfl | rfl
        · exact next.1
        · exact next.1
      have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) =
          .call t.toNat (s.RIP.toNat + n) := by
        rcases shape with rfl | rfl <;> rfl
      have rowMem : (s.RIP.toNat, Flow.call t.toNat (s.RIP.toNat + n)) ∈ successors :=
        flow ▸ row_mem mem
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) =
          ⟨⟨s, .run i, u, es⟩, n⟩ :: callStack h := by
        rw [callStack_snoc, holds.2]
        rfl
      refine track_ownS ck inv src old active reached step selU
        (fun mem' on' => own_regs (src_regsS ck rowMem (by intro c hc; cases hc) mem'
          (has_of_on on')) inv active rfl step) (fun p pm on => ?_) ?_
      · have e := ((liveOK_parts (Row.closed_live ck.closed pm)).2.2.1 _ rowMem).1
        simp only [edgeOK, Bool.and_eq_true] at e
        have hasT : p.has t.toNat = true := by
          rw [← urip]
          exact has_of_on on
        have one := imp_of_not_or e.1 hasT
        have chain := on.2.2
        rw [callSites_of csU] at chain
        cases hc : p.chain with
        | nil =>
          rw [hc] at one
          exact ⟨[], one, List.nil_prefix⟩
        | cons c k =>
          rw [hc] at one chain
          obtain ⟨hcq, hk⟩ := List.cons_prefix_cons.mp chain
          have hcq' : c = s.RIP.toNat := hcq
          simp only [hcq', bne_self_eq_false, Bool.false_or] at one
          exact ⟨k, one, hk⟩
      · by_cases uR : ReleasePC.reached u.RIP.toNat = true
        · exact inCall_of_reached selU uR
        · have cl := closed_of_row mem
          rw [flow] at cl
          simp only [Flow.closedAt, Bool.and_eq_true, Bool.or_eq_true] at cl
          have isC : (s.RIP.toNat, t.toNat, s.RIP.toNat + n) ∈ ReleasePC.cryptoCalls := by
            rcases cl.2 with tr | c
            · rw [← urip] at tr
              exact (uR tr).elim
            · simpa using c
          intro ctx f tail shown _ csU' siteLive
          obtain rfl := here_selected selU (.inl shown)
          rw [csU] at csU'
          obtain ⟨rfl, rfl⟩ := List.cons.inj csU'
          obtain ⟨p, mem', lo, hi, chain⟩ := siteLive
          have on : onSpan h (ThreadContext.capture s) p := ⟨lo, hi, chain⟩
          have since := old.holds _ (here_capture active) ⟨p, mem', on⟩
          refine since.extend (fun _ _ => rfl)
            (own_bytesS ck.closed ck.hand inv src active reached mem' on step)
            (stay_of (here_capture active) mem' on) (fun _ _ _ A => ?_)
          obtain ⟨a, amem, aon⟩ := anchored_gate inv active reached step A
          have h3 : a.has s.RIP.toNat = false :=
            (anchorOK_parts (Row.closed_anchor ck.closed amem)).2.2 _ isC
          have h2 : a.has s.RIP.toNat = true := has_of_on aon
          rw [h2] at h3
          cases h3
    | retireConst v =>
      have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := okF
      simp only [Bool.and_eq_true] at ok
      obtain ⟨ts, flow, uIn⟩ := next_step (se := .retireConst v) (parts_of_src src).stack.toSS active next ok.2
      have rowMem : (s.RIP.toNat, Flow.next ts) ∈ successors := flow ▸ row_mem mem
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = [] := by
        rw [callStack_snoc, holds.2]
        rfl
      have uR : ReleasePC.reached u.RIP.toNat = true := by
        have cl := closed_of_row mem
        rw [flow] at cl
        simp only [Flow.closedAt, Bool.and_eq_true] at cl
        exact List.all_eq_true.mp cl.2 _ uIn
      exact track_ownS ck inv src old active reached step selU
        (fun mem' on' => own_regs (src_regsS ck rowMem (by intro c hc; cases hc) mem'
          (has_of_on on')) inv active rfl step)
        (fun p pm on => next_coverS ck pm on rowMem uIn (.inr (callSites_of csU)))
        (inCall_of_reached selU uR)
    | keep | add _ | setConst _ | fromR12 =>
      obtain ⟨ts, flow, uIn⟩ := next_step (parts_of_src src).stack.toSS active next okF
      have rowMem : (s.RIP.toNat, Flow.next ts) ∈ successors := flow ▸ row_mem mem
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
        rw [callStack_snoc, holds.2]
        rfl
      have uR : ReleasePC.reached u.RIP.toNat = true := by
        have cl := closed_of_row mem
        rw [flow] at cl
        simp only [Flow.closedAt, Bool.and_eq_true] at cl
        exact List.all_eq_true.mp cl.2 _ uIn
      exact track_ownS ck inv src old active reached step selU
        (fun mem' on' => own_regs (src_regsS ck rowMem (by intro c hc; cases hc) mem'
          (has_of_on on')) inv active rfl step)
        (fun p pm on => next_coverS ck pm on rowMem uIn (.inl (callSites_of csU)))
        (inCall_of_reached selU uR)

/-! ## A step inside a crypto call -/

theorem track_cryptoS {r : Row} (ck : CheckedS r) {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s) (old : r.Track h s)
    (liveC : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) : r.Track (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨notS, rfl, selU, stack⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
  obtain ⟨pre, e, suffix, im, ret, split, call, cs, bytesK, regsK⟩ :=
    crypto_step inv liveC active step
  have hget : h[pre.length]? = some e := by rw [split]; simp
  obtain ⟨_, invPre⟩ := inv.prefix pre.length e hget
  rw [split, List.take_left] at invPre
  have srcPre : SourceFacts pre e.before := src_prefix src split
  have partsPre : Parts pre e.before := parts_of_src srcPre
  have selE : Control.selected e.before := by
    obtain ⟨_, _, ordE⟩ := call.run
    obtain ⟨refE, _, _⟩ := ordE
    exact ⟨refE.selected, by rw [TaskAt.lookup refE.toTaskAt]; exact refE.user⟩
  have rowE := of_decide_eq_true (List.all_eq_true.mp cryptoCalls_rows _ call.call)
  obtain ⟨_, _, _, _, _, _, retHi, _, _⟩ := rowE
  have retHi' : ret < 0x407000 := retHi
  -- A step inside the call made at a live position keeps the bytes.
  have keepIn : ∀ p ∈ r.live, onSpan pre (ThreadContext.capture e.before) p →
      ∀ a, r.Q a → Control.gateByte (u) a = Control.gateByte s a := by
    intro p mem on a q
    have cr := (liveOK_parts (Row.closed_live ck.closed mem)).2.2.2.1 _ call.call
    unfold cryptoOK at cr
    rw [Bool.and_eq_true] at cr
    have second := imp_of_not_or cr.2 (has_of_on on)
    rw [Bool.and_eq_true] at second
    obtain ⟨_, rr⟩ := second
    split at rr
    · rename_i lo hi range
      have rspE := (partsPre.frames.2.1.visible _ (Control.activeContext selE.1 selE.2)).1 lo hi range
      have r2 : (e.before.regValue .rsp).toNat ≤ hi := rspE.2
      have stk := call.stack
      obtain ⟨b, bm, blo, bhi⟩ := q
      have bb := List.all_eq_true.mp rr b bm
      simp only [decide_eq_true_eq] at bb
      have bss := Row.closed_bytes ck.closed ⟨b, bm, blo, bhi⟩
      apply bytesK a bss.1 bss.2
      · omega
      · rcases ck.calls with nb | calls
        · simp [nb] at bm
        · exact (calls p mem).crypto invPre srcPre call on a ⟨b, bm, blo, bhi⟩
    · cases rr
  rcases stack with ⟨notU, outU, keep⟩ |
      ⟨_, _, _, _, ret2, _, _, _, _, _, urip2, _, retR2, retLo2, retHi2, pop⟩
  · -- PID 1 stays inside the call.
    have csU : callStack (h ++ [⟨s, .run i, u, []⟩]) = callStack h := by
      rw [callStack_snoc, keep]
      rfl
    have notA : ¬ r.Anchored h ⟨s, .run i, u, []⟩ := by
      rintro (⟨rs, _⟩ | ⟨_, _, _, _, _, _, ret', _, call', _, _, _, urip'⟩)
      · rw [notS] at rs
        cases rs
      · have r' := of_decide_eq_true (List.all_eq_true.mp cryptoCalls_rows _ call'.call)
        obtain ⟨_, _, _, _, _, _, hi', reached', _⟩ := r'
        have hi'' : ret' < 0x407000 := hi'
        have reached'' : ReleasePC.reached ret' = true := reached'
        have uN : u.RIP.toNat = ret' := by
          rw [urip']
          simp [Nat.mod_eq_of_lt (by omega : ret' < 2 ^ 64)]
        rw [uN, reached''] at notU
        cases notU
    refine ⟨fun ctx here liveU => ?_, fun ctx f tail shown _ csU' siteLive => ?_⟩
    · obtain rfl := here_selected selU here
      obtain ⟨p, mem, on⟩ := liveU
      exact (not_on_outsideS ck mem on outU).elim
    · obtain rfl := here_selected selU (.inl shown)
      rw [csU, cs] at csU'
      obtain ⟨rfl, rfl⟩ := List.cons.inj csU'
      obtain ⟨p, mem, lo, hi, chain⟩ := siteLive
      have since := old.inCall _ _ _ (Control.activeContext active.1 active.2) notS cs
        ⟨p, mem, lo, hi, chain⟩
      exact since.extend (fun _ _ => rfl) (keepIn p mem ⟨lo, hi, chain⟩)
        (stay_unreached (here_capture active) notS) (fun _ _ _ => notA)
  · -- PID 1 returns from the call.
    have uIn : u.RIP.toNat = ret2 := by
      rw [urip2]
      simp [Nat.mod_eq_of_lt (by omega : ret2 < 2 ^ 64)]
    obtain ⟨uRet, regsU⟩ := regsK (by omega) (by omega)
    have csU : callStack (h ++ [⟨s, .run i, u, []⟩]) = callStack pre := by
      rw [callStack_snoc, pop, cs]
      rfl
    have uReached : ReleasePC.reached u.RIP.toNat = true := by rw [uIn]; exact retR2
    refine ⟨fun ctx here liveU => ?_, inCall_of_reached selU uReached⟩
    obtain rfl := here_selected selU here
    obtain ⟨p, mem, on⟩ := liveU
    by_cases A : r.Anchored h ⟨s, .run i, u, []⟩
    · exact Row.Since.anchor inv active A (fun _ _ => rfl)
    have cr := (liveOK_parts (Row.closed_live ck.closed mem)).2.2.2.1 _ call.call
    unfold cryptoOK at cr
    rw [Bool.and_eq_true] at cr
    have hasRet : p.has ret = true := by
      rw [← uRet]
      exact has_of_on on
    have cr1 : (!p.has ret || r.cov e.before.RIP.toNat p.chain ||
        covers r.returns e.before.RIP.toNat p.chain) = true := cr.1
    have first : (r.cov e.before.RIP.toNat p.chain || covers r.returns e.before.RIP.toNat p.chain) =
        true := by
      rw [hasRet] at cr1
      simpa using cr1
    rw [Bool.or_eq_true] at first
    have chainPre : p.chain <+: callSites pre := by
      have chain := on.2.2
      rw [callSites_of csU] at chain
      exact chain
    rcases first with c | c
    · rcases cov_here (ctx := ThreadContext.capture e.before) (h := pre) c chainPre with
          ⟨p', mem', on'⟩ | ⟨a, amem, aon⟩ | ⟨p', mem', on'⟩
      · have since := old.inCall _ ⟨e, 5⟩ (callStack pre) (Control.activeContext active.1 active.2)
          notS cs ⟨p', mem', on'.1, on'.2.1, on'.2.2⟩
        refine since.extend (fun reg m => ?_) (keepIn p' mem' on')
          (stay_unreached (here_capture active) notS) (fun _ _ _ => A)
        have cr' := (liveOK_parts (Row.closed_live ck.closed mem')).2.2.2.1 _ call.call
        unfold cryptoOK at cr'
        rw [Bool.and_eq_true] at cr'
        have second := imp_of_not_or cr'.2 (has_of_on on')
        rw [Bool.and_eq_true] at second
        exact regsU reg (by simpa using List.all_eq_true.mp second.1 reg m)
      · have h3 : a.has e.before.RIP.toNat = false :=
          (anchorOK_parts (Row.closed_anchor ck.closed amem)).2.2 _ call.call
        have h2 : a.has e.before.RIP.toNat = true := has_of_on aon
        rw [h2] at h3
        cases h3
      · exact (ck.never p' mem' invPre srcPre _ (here_capture selE) on').elim
    · obtain ⟨q, qm, qlo, qhi, qchain⟩ := covers_sound c chainPre
      refine (A (.inr ⟨q, qm, pre, e, suffix, im, ret, split, call, cs, ⟨qlo, qhi, qchain⟩, liveC,
        ?_⟩)).elim
      apply BitVec.eq_of_toNat_eq
      rw [uRet]
      simp [Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)]

/-! ## An edge on which PID 1 does not run -/

theorem track_nonOwnS {r : Row} (ck : CheckedS r) {h : List Edge} {s u : KernelState} {w : Cursor}
    {d : Decision} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s) (old : r.Track h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬Control.selected s) :
    r.Track (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv (parts_of_src src).machine step
    notOwn
  have csEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, keep]
    rfl
  have sitesEq : callSites (h ++ [⟨s, d, u, es⟩]) = callSites h := callSites_of csEq
  have last : ∀ j, d = .run j → Control.selected s → ¬ r.Anchored h ⟨s, d, u, es⟩ :=
    fun j dj sel => (notOwn j dj sel).elim
  -- A completed call: the return point and its SYSCALL row.
  have completion : ∀ {oldT entry} (v : BitVec 64), s.external.task? pid1 = some oldT →
      Coverage.Carries oldT.phase entry →
      ∃ pc : BitVec 64, (Pid1Prov.savedIssueContext entry).RIP.toNat = pc.toNat ∧
        (entry.complete v).RIP.toNat = pc.toNat + 2 ∧
        (pc.toNat, Flow.syscall (pc.toNat + 2)) ∈ successors := by
    intro oldT entry v was carries
    obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries (parts_of_src src).machine was carries
    obtain ⟨_, small, _⟩ := syscall_fn regs.row
    have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
      change entry.returnPoint.rip - (2 : BitVec 64) = pc
      rw [rip]
      exact BitVec.add_sub_cancel _ _
    refine ⟨pc, by rw [issue], ?_, sys_row regs.row⟩
    rw [Census.syscallComplete_rip, rip]
    exact Sub.Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
  refine ⟨fun ctx here liveU => ?_, fun ctx f tail shown notR csU siteLive => ?_⟩
  · obtain ⟨p, mem, on⟩ := liveU
    have on' : onSpan h ctx p := ⟨on.1, on.2.1, sitesEq ▸ on.2.2⟩
    rcases here with shown | ⟨task, entry, found, carries, rfl⟩
    · rcases frame.visible ctx shown with prev | ⟨oldT, entry, v, was, carries, rfl⟩
      · have since := old.holds ctx (.inl prev) ⟨p, mem, on'⟩
        exact since.extend (fun _ _ => rfl)
          (nonOwn_bytesS ck.closed ck.calls inv src step notOwn (guard_of_shown prev))
          (stay_of (.inl prev) mem on') last
      · obtain ⟨pc, issueN, back, srow⟩ := completion v was carries
        have hereS : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨oldT, entry, was, carries, rfl⟩
        have e1 := ((liveOK_parts (Row.closed_live ck.closed mem)).2.2.1 _ srow).1
        simp only [edgeOK] at e1
        have hasC : p.has (pc.toNat + 2) = true := by
          rw [← back]
          exact has_of_on on'
        have c := imp_of_not_or e1 hasC
        rw [← issueN] at c
        rcases cov_here c on'.2.2 with ⟨p', mem', on''⟩ | ⟨a, amem, aon⟩ | ⟨p', mem', on''⟩
        · have since := old.holds _ hereS ⟨p', mem', on''⟩
          have srcRow := ((liveOK_parts (Row.closed_live ck.closed mem')).2.2.1 _ srow).2
            (by rw [← issueN]; exact has_of_on on'')
          refine since.extend (fun reg m => complete_regs entry v reg ?_)
            (nonOwn_bytesS ck.closed ck.calls inv src step notOwn
              (guard_of_carried was carries mem' on''))
            (stay_of hereS mem' on'') last
          have notS := List.all_eq_true.mp srcRow reg m
          intro hr
          subst hr
          simp [sysAssigned] at notS
        · have := (anchorOK_parts (Row.closed_anchor ck.closed amem)).2.1 _ srow
            (by rw [← issueN]; exact has_of_on aon)
          cases this
        · exact (ck.never p' mem' inv src _ hereS on'').elim
    · obtain ⟨oldT, was, c⟩ := frame.carries task entry found carries
      have hereS : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨oldT, entry, was, c, rfl⟩
      have since := old.holds _ hereS ⟨p, mem, on'⟩
      exact since.extend (fun _ _ => rfl)
        (nonOwn_bytesS ck.closed ck.calls inv src step notOwn (guard_of_carried was c mem on'))
        (stay_of hereS mem on') last
  · rcases frame.visible ctx shown with prev | ⟨oldT, entry, v, was, carries, rfl⟩
    · have since := old.inCall ctx f tail prev notR (csEq ▸ csU) siteLive
      exact since.extend (fun _ _ => rfl)
        (nonOwn_bytesS ck.closed ck.calls inv src step notOwn (guard_of_shown prev))
        (stay_unreached (.inl prev) notR) last
    · obtain ⟨pc, _, back, srow⟩ := completion v was carries
      have reachedC : ReleasePC.reached (pc.toNat + 2) = true := by
        have := List.all_eq_true.mp Census.Prov.closed _ srow
        simpa [Flow.closedAt] using this
      rw [back, reachedC] at notR
      cases notR

/-! ## Boot, step and induction -/

theorem track_bootS {r : Row} (ck : CheckedS r) {b : BootInput} {s : KernelState}
    (loaded : sBoot installed gateElf b = some s) : r.Track [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  refine ⟨fun ctx here liveU => ?_, fun ctx f tail _ _ cs => ?_⟩
  · obtain rfl := here_selected sel here
    obtain ⟨p, mem, on⟩ := liveU
    have nb := (liveOK_parts (Row.closed_live ck.closed mem)).2.1
    have has := has_of_on on
    have entry : (ThreadContext.capture s).RIP.toNat = 0x400000 := by
      change s.RIP.toNat = 0x400000
      rw [bm.entry] <;> rfl
    rw [entry] at has
    rw [has] at nb
    cases nb
  · have nil : callStack ([] : List Edge) = [] := rfl
    rw [nil] at cs
    cases cs

theorem track_stepS {r : Row} (ck : CheckedS r) {h : List Edge} {s u : KernelState} {w : Cursor}
    {d : Decision} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s) (old : r.Track h s)
    (step : Engine.step P s d = .next u es) : r.Track (h ++ [⟨s, d, u, es⟩]) u := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · exact track_gateS ck inv src old active gate step
    · exact track_cryptoS ck inv src old liveC active step
  · exact track_nonOwnS ck inv src old step (fun i hd sel => own ⟨i, hd, sel⟩)
theorem track_of_src {r : Row} (ck : CheckedS r) : ∀ n {h s w}, h.length ≤ n →
    Invariant installed h s w → SourceFacts h s → r.Track h s := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv _
    cases hreach : inv.reached with
    | boot _ loaded => exact track_bootS ck loaded
    | snoc => simp at len
  | succ n ih =>
    intro h s w len inv sf
    cases hreach : inv.reached with
    | boot _ loaded => exact track_bootS ck loaded
    | @snoc hist s0 d _ es _ step =>
      have short : hist.length ≤ n := by simp at len; omega
      obtain ⟨v, arch⟩ := inv.prefix hist.length ⟨s0, d, s, es⟩ (by simp)
      have prior : Invariant installed hist s0 v := by simpa only [List.take_left] using arch
      have sf0 : SourceFacts hist s0 := src_prefix (e := ⟨s0, d, s, es⟩) (tail := []) sf rfl
      exact track_stepS ck prior sf0 (ih short prior sf0) step

/-- The engine: a closed row whose `byHand` stores, call buffers and dead spans are proved with
source facts holds at a state with source facts. -/
theorem holds_srcS (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeepsS r pc)
    (calls : ∀ p ∈ r.live, CallMissesS r p)
    (never : ∀ p ∈ r.dead, NeverS p)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  (track_of_src ⟨closed, hand, .inr calls, never⟩ h.length (Nat.le_refl _) inv src).holds

/-- `holds_srcS` for a row that keeps registers only. -/
theorem holds_regs_srcS (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeepsS r pc) (noBytes : r.bytes = [])
    (never : ∀ p ∈ r.dead, NeverS p)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  (track_of_src ⟨closed, hand, .inl noBytes, never⟩ h.length (Nat.le_refl _) inv src).holds

end Pid1Entries.WeightsSrc
end ProvableZdr.Gate.Proof

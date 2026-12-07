import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateSince
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBytes
import ProvableZdr.Gate.Proof.Sub.Kept.R14Steps

/-! # State 3 behind the WEIGHTS arm's `jne` at `0x400e2a`

`gate_main`'s WEIGHTS arm, after `gate_phase(3)` returns:

```
400e23: 80 3d b6 02 15 00 03   cmpb $0x3, 0x1502b6(%rip)   # 0x5510e0, the state byte
400e2a: 0f 85 5a 02 00 00      jne  40108a
400e30: ...                    (falls through to the READY send)
```

`jneFall_state`: PID 1 at `0x400e2a` falling through to `0x400e30` sees state byte `3`.

* The fall-through needs ZF set at the `jne` (`condHolds 5 = !ZF`).
* `0x400e2a`'s only measured predecessor is `0x400e23` (`path_400e2a_protected`), so the history
  ends with PID 1's `cmpb` edge followed by edges that are no PID-1 instruction; those keep PID 1's
  context, flags included (`ctx_of_selected_idle`), so ZF is the one the `cmpb` set: the byte at the
  cmp's source is `3`.
* The `cmpb` stores nothing, and every later edge is no PID-1 instruction, so `StateStep` keeps
  the byte up to the `jne`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State

section History
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup Census
open Sub.Kept

/-- Copy of `Sub.Kept.R14.visible_reached_of_good` (private there). -/
private theorem visible_reached_of_good (p : InstructionPath) {h s} (reach : Reached installed h s)
    (good : ∀ e ∈ h, ∀ j : Fin p.steps, parentAt e.after (p.pc (j.val + 1)) → p.arrival e j.val)
    (away : ∀ j < p.steps, p.pc (j + 1) ≠ 0x400000) {k} (bound : k ≤ p.steps)
    (atTarget : parentAt s (p.pc k)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range k).map p.pc ∧
      ∀ e ∈ suffix, ∃ pc, parentAt e.before pc := by
  induction reach generalizing k with
  | boot ok loaded =>
    cases k with
    | zero => exact ⟨[], [], rfl, rfl, by simp⟩
    | succ j =>
      obtain ⟨ctx, found, ip⟩ := atTarget
      have start := (boot_machine (img := Img.image) rfl loaded).entry
      exact (away j (by omega) (ip.symm.trans (Control.bootContext start (boot_pid1_process loaded).2 _ found))).elim
  | @snoc h s d t es old step ih =>
    let e : Edge := ⟨s, d, t, es⟩
    have earlier : ∀ a ∈ h, ∀ j : Fin p.steps, parentAt a.after (p.pc (j.val + 1)) → p.arrival a j.val :=
      fun a mem => good a (List.mem_append_left _ mem)
    cases k with
    | zero => exact ⟨_, [], (List.append_nil _).symm, rfl, by simp⟩
    | succ j =>
      have now := good e (by simp [e]) ⟨j, by omega⟩ atTarget
      have attach {a b : List Edge} {pc} (prior : h = a ++ b) (before : parentAt s pc)
          (all : ∀ x ∈ b, ∃ y, parentAt x.before y) :
          h ++ [e] = a ++ (b ++ [e]) ∧ ∀ x ∈ b ++ [e], ∃ y, parentAt x.before y := by
        refine ⟨by rw [prior, List.append_assoc], ?_⟩
        intro x mem
        rcases List.mem_append.mp mem with inB | last
        · exact all x inB
        · cases List.mem_singleton.mp last
          exact ⟨pc, before⟩
      rcases now with ⟨quiet, before⟩ | ⟨ran, before⟩
      · obtain ⟨a, b, prior, pcs, vis⟩ := ih earlier bound before
        obtain ⟨eq, seen⟩ := attach prior before vis
        exact ⟨a, b ++ [e], eq, by simp [List.filterMap_append, quiet, pcs], seen⟩
      · obtain ⟨a, b, prior, pcs, vis⟩ := ih earlier (by omega : j ≤ p.steps) before
        obtain ⟨eq, seen⟩ := attach prior before vis
        exact ⟨a, b ++ [e], eq, by simp [List.filterMap_append, ran, pcs, List.range_succ], seen⟩

/-- Copy of `Sub.Kept.R14.visible_history_of_prior` (private there). -/
private theorem visible_history_of_prior {p : InstructionPath} {h s w}
    (past : PriorTransfers h) (inv : Invariant installed h s w)
    (clear : ProtectedInterior p)
    (single : ∀ j : Fin p.steps, (p.pc (j.val + 1)).toNat ∉ ReleasePC.repeatString)
    (away : ∀ j < p.steps, p.pc (j + 1) ≠ 0x400000)
    (atTarget : parentAt s (p.pc p.steps)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range p.steps).map p.pc ∧
      ∀ e ∈ suffix, ∃ pc, parentAt e.before pc := by
  have noExc := past.noExceptional inv clear single
  apply visible_reached_of_good p inv.reached _ away (Nat.le_refl _) atTarget
  intro e mem j target
  apply Classical.byContradiction
  intro bad
  obtain ⟨pre, tail, rfl, _⟩ := List.eq_append_cons_of_mem mem
  obtain ⟨cursor, src⟩ := inv.prefix pre.length e (by simp)
  exact noExc ⟨pre, e, tail, cursor, rfl, by simpa using src, j, target, bad⟩

/-- Copy of `Sub.Kept.R14.inv_after_split` (private there). -/
private theorem inv_after_split {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed (front ++ [e]) e.after c := by
  obtain ⟨_, path⟩ := last_segment (e := e) (split ▸ inv.reached)
  cases back with
  | nil =>
    cases path
    exact ⟨w, by simpa [split] using inv⟩
  | cons nxt rest =>
    have eqAfter : e.after = nxt.before := by cases path; rfl
    have hsplit : h = (front ++ [e]) ++ nxt :: rest := by simp [split]
    obtain ⟨v, arch⟩ := inv.prefix (front ++ [e]).length nxt (by simp [hsplit])
    have takeEq : h.take (front ++ [e]).length = front ++ [e] := by rw [hsplit, List.take_left]
    rw [eqAfter]
    exact ⟨v, takeEq ▸ arch⟩

/-- Copy of `Sub.Kept.R14.idle_segment_keeps_scrub` (private there). -/
private theorem idle_segment_keeps_scrub (visibleKept : Pid1VisibleKept)
    {h s w pre mid post} (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w)
    (hsplit : h = pre ++ mid ++ post)
    {st endSt : KernelState} (hpath : DispatcherPath st mid endSt)
    (hstart : ∀ e rest, mid = e :: rest → e.before = st)
    (hpre_inv : ∃ c, Invariant installed pre st c)
    (hq : ∀ e ∈ mid, parentInstruction e = none)
    {ctx : Machine.ThreadContext} (hsc : Control.scrubContext st = some ctx) :
    Control.scrubContext endSt = some ctx := by
  induction mid generalizing pre st with
  | nil =>
    cases hpath
    exact hsc
  | cons e rest ih =>
    rcases e with ⟨a, d, b, es⟩
    have ha : a = st := hstart ⟨a, d, b, es⟩ rest rfl
    subst ha
    cases hpath with
    | cons step _ restPath =>
      obtain ⟨c, invPre⟩ := hpre_inv
      have hscB : Control.scrubContext b = some ctx :=
        idle_keeps_scrub visibleKept invPre (machine ⟨a, d, b, es⟩ (by rw [hsplit]; simp)) step
          (hq ⟨a, d, b, es⟩ List.mem_cons_self) hsc
      have hsplit' : h = (pre ++ [⟨a, d, b, es⟩]) ++ rest ++ post := by
        simpa [List.append_assoc] using hsplit
      have hinvNext : ∃ c', Invariant installed (pre ++ [⟨a, d, b, es⟩]) b c' :=
        inv_after_split inv (by simpa [List.append_assoc] using hsplit)
      exact ih hsplit' restPath (fun _ _ he => by subst he; cases restPath; rfl) hinvNext
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hscB

/-- Copy of `Sub.Kept.R14.inv_at_split` (private there). -/
private theorem inv_at_split {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed front e.before c := by
  obtain ⟨c, arch⟩ := inv.prefix front.length e (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

/-- Copy of `Sub.Kept.R14.parentInstr_source` (private there). -/
private theorem parentInstr_source {e : Edge} {pc : BitVec 64}
    (h : parentInstruction e = some pc) :
    ∃ i, e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = pc := by
  cases hd : e.decision <;> simp only [parentInstruction, hd] at h <;> try contradiction
  split at h
  · rename_i hrun
    exact ⟨_, rfl, by simpa [Control.selected] using hrun, Option.some.inj h⟩
  · cases h

/-- Copy of `Sub.Kept.R14.ctx_of_selected_idle` (private there). -/
private theorem ctx_of_selected_idle (visibleKept : Pid1VisibleKept)
    {h s w front e mid back} (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w)
    (hsplit : h = front ++ e :: (mid ++ back))
    (selAfter : Control.selected e.after)
    (hq : ∀ x ∈ mid, parentInstruction x = none)
    {endSt : KernelState} (hseg : DispatcherPath e.after mid endSt)
    (selEnd : Control.selected endSt) :
    Machine.ThreadContext.capture endSt = Machine.ThreadContext.capture e.after := by
  have hscStart : Control.scrubContext e.after = some (Machine.ThreadContext.capture e.after) :=
    Control.activeContext selAfter.1 selAfter.2
  have hscEnd : Control.scrubContext endSt = some (Machine.ThreadContext.capture e.after) :=
    idle_segment_keeps_scrub visibleKept machine inv
      (by simpa [List.append_assoc] using hsplit) hseg
      (fun _ _ he => by cases he; cases hseg; rfl)
      (inv_after_split inv hsplit) hq hscStart
  exact Option.some.inj ((Control.activeContext selEnd.1 selEnd.2).symm.trans hscEnd)

/-- Copy of `Sub.Kept.R14.cmpPath` (private there): the one-step path `[cmp, jcc]`. -/
private def cmpPath (cmp jcc : BitVec 64) : InstructionPath :=
  ⟨fun i => (#[cmp, jcc] : Array (BitVec 64))[i]?.getD 0, 1⟩

set_option maxRecDepth 16384 in
private theorem path_400e2a_protected : ProtectedInterior (cmpPath 0x400e23 0x400e2a) := by
  unfold ProtectedInterior; decide +kernel

/-- PID 1 selected at `jcc`, whose only measured predecessor is `cmp`: the history ends with
PID 1's edge at `cmp`, then edges that are no PID-1 instruction (shape of `R14.flags_of_cmp`). -/
private theorem cmp_history {h s w} (machine : ∀ x ∈ h, MachineInv x.before)
    (past : PriorTransfers h) (inv : Invariant installed h s w) (active : Control.selected s)
    (cmp jcc : BitVec 64) (ip : s.RIP = jcc)
    (clear : ProtectedInterior (cmpPath cmp jcc))
    (single : jcc.toNat ∉ ReleasePC.repeatString) (away : jcc ≠ 0x400000) :
    ∃ h0 e0 i1 j0 w0, h = h0 ++ e0 :: i1 ∧ Invariant installed h0 e0.before w0 ∧
      e0.decision = .run j0 ∧ Control.selected e0.before ∧ e0.before.RIP = cmp ∧
      Engine.step P e0.before (.run j0) = .next e0.after e0.events ∧
      (∀ x ∈ i1, parentInstruction x = none) ∧
      (Control.selected e0.after →
        Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after) := by
  have pos : parentAt s ((cmpPath cmp jcc).pc (cmpPath cmp jcc).steps) :=
    ⟨_, Control.activeContext active.1 active.2, ip⟩
  obtain ⟨pre, suffix, hEq, seq, _⟩ := visible_history_of_prior past inv clear
    (fun j => by cases j using Fin.cases with
      | zero => exact single
      | succ j => exact j.elim0)
    (fun j hj => by
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      exact away) pos
  change suffix.filterMap parentInstruction = [cmp] at seq
  obtain ⟨i0, e0, i1, rfl, _, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
  have q1 : ∀ e ∈ i1, parentInstruction e = none := List.filterMap_eq_nil_iff.mp seq0
  have split0 : h = (pre ++ i0) ++ e0 :: i1 := by rw [hEq]; simp
  obtain ⟨j0, dec0, sel0, ip0⟩ := parentInstr_source run0
  obtain ⟨w0, inv0⟩ := inv_at_split inv split0
  obtain ⟨st0, path0⟩ := last_segment (e := e0) (split0 ▸ inv.reached)
  refine ⟨pre ++ i0, e0, i1, j0, w0, split0, inv0, dec0, sel0, ip0, dec0 ▸ st0, q1,
    fun selAfter => ?_⟩
  exact ctx_of_selected_idle Receive.pid1VisibleKept_closed machine inv (back := [])
    (by rw [List.append_nil]; exact split0) selAfter q1 path0 active

end History

section Byte
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Sub.Kept

/-- An edge that is no PID-1 instruction is no PID-1 `run` from a selected source. -/
private theorem not_run_of_quiet {x : Edge} (q : parentInstruction x = none) {j : StepInputs}
    (dec : x.decision = .run j) (sel : Control.selected x.before) : False := by
  unfold parentInstruction at q
  rw [dec] at q
  simp [sel.1, sel.2] at q

/-- The state byte is kept along edges after `e0` that are no PID-1 instruction (on the reversed
suffix; shape of `byte_suffix_rev`). -/
private theorem byte_quiet_rev (step : StateStep)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) (h0 : List Edge) (e0 : Edge) :
    ∀ (l : List Edge) {s w}, Invariant installed (h0 ++ e0 :: l.reverse) s w →
      (∀ x ∈ l, parentInstruction x = none) →
      Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  intro l
  induction l with
  | nil =>
    intro s w inv _
    rw [(Cut.reached_snoc (g := h0) (x := e0) inv.reached).2]
  | cons x l ih =>
    intro s w inv quiet
    have split : h0 ++ e0 :: (x :: l).reverse = (h0 ++ e0 :: l.reverse) ++ [x] := by simp
    rw [split] at inv
    obtain ⟨stepX, xs⟩ := Cut.reached_snoc inv.reached
    obtain ⟨c, invX⟩ := inv_cut inv (pre := h0 ++ e0 :: l.reverse) (x := x) (tail := []) rfl
    have old := ih invX (fun y mem => quiet y (List.mem_cons_of_mem _ mem))
    rw [← xs, step invX (partsOf invX) (past_parts partsOf invX) stepX ?_, old]
    intro i dec sel _
    exact (not_run_of_quiet (quiet x List.mem_cons_self) dec sel).elim

private theorem byte_quiet (step : StateStep)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) (h0 : List Edge) (e0 : Edge)
    (rest : List Edge) {s w} (inv : Invariant installed (h0 ++ e0 :: rest) s w)
    (quiet : ∀ x ∈ rest, parentInstruction x = none) :
    Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  rw [← List.reverse_reverse rest] at inv
  exact byte_quiet_rev step partsOf h0 e0 rest.reverse inv
    (fun x mem => quiet x (List.mem_reverse.mp mem))

/-- `byte_quiet_rev` at a state with source facts. -/
private theorem byte_quiet_revS (step : StateStepS) (h0 : List Edge) (e0 : Edge) :
    ∀ (l : List Edge) {s w}, Invariant installed (h0 ++ e0 :: l.reverse) s w →
      SourceFacts (h0 ++ e0 :: l.reverse) s →
      (∀ x ∈ l, parentInstruction x = none) →
      Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  intro l
  induction l with
  | nil =>
    intro s w inv _ _
    rw [(Cut.reached_snoc (g := h0) (x := e0) inv.reached).2]
  | cons x l ih =>
    intro s w inv src quiet
    have split : h0 ++ e0 :: (x :: l).reverse = (h0 ++ e0 :: l.reverse) ++ [x] := by simp
    rw [split] at inv src
    obtain ⟨stepX, xs⟩ := Cut.reached_snoc inv.reached
    obtain ⟨c, invX⟩ := inv_cut inv (pre := h0 ++ e0 :: l.reverse) (x := x) (tail := []) rfl
    have srcX : SourceFacts (h0 ++ e0 :: l.reverse) x.before := src_prefix src (tail := []) rfl
    have old := ih invX srcX (fun y mem => quiet y (List.mem_cons_of_mem _ mem))
    rw [← xs, step invX srcX stepX ?_, old]
    intro i dec sel _
    exact (not_run_of_quiet (quiet x List.mem_cons_self) dec sel).elim

private theorem byte_quietS (step : StateStepS) (h0 : List Edge) (e0 : Edge)
    (rest : List Edge) {s w} (inv : Invariant installed (h0 ++ e0 :: rest) s w)
    (src : SourceFacts (h0 ++ e0 :: rest) s)
    (quiet : ∀ x ∈ rest, parentInstruction x = none) :
    Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  rw [← List.reverse_reverse rest] at inv src
  exact byte_quiet_revS step h0 e0 rest.reverse inv src
    (fun x mem => quiet x (List.mem_reverse.mp mem))

end Byte

section Main
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census

/-- The `cmpb $3` at `0x400e23`: it stores nothing, and ZF set after it means the state byte at
its source is `3`. -/
private theorem cmp_400e23 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x400e23)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧
      ((StatusFlags.ofRFLAGS u.RFLAGS).ZF = true → Control.gateByte s stateAddr = some 3) := by
  obtain ⟨eff, ext⟩ := plain F400980P1.row400e23 m active ip run (fun _ => rfl)
  refine ⟨ext, fun zf => ?_⟩
  have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (memLoad s.external
      ((0x400e23 + BitVec.ofNat 64 7 : BitVec 64) +
        (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34).signExtend 64) 8)
      (3 : BitVec 8))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
  have rel : (0x400e23 + BitVec.ofNat 64 7 : BitVec 64) +
      (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34).signExtend 64 = 0x5510e0 := by
    decide +kernel
  rw [rel] at al
  have eq3 := (cmp_zf al).mp zf
  obtain ⟨ref, _, _⟩ := m.user active
  have present : (Control.gateByte s 0x5510e0).isSome = true :=
    m.images.gateBssReadable (Option.get_mem ref.present) (by decide) (by decide)
  obtain ⟨b, byte⟩ := Option.isSome_iff_exists.mp present
  have load := load8 m active (a := 0x5510e0) (by decide) (by decide) byte
  rw [load] at eq3
  have val : b.toNat = 3 := by
    have t := congrArg BitVec.toNat eq3
    rw [BitVec.toNat_ofNat] at t
    have lt := b.toNat_lt
    change b.toNat % 256 = 3 at t
    omega
  have b3 : b = 3 := UInt8.toNat_inj.mp val
  rw [← b3]
  exact byte

/-- **State 3 behind the `jne` at `0x400e2a`.** PID 1 at `0x400e2a` falling through to
`0x400e30` (the READY send) sees state byte `3`.

`machineOf` and `transfers` are the main-proof facts `Invariant.prefixMachineInv` and
`Pid1Phase.prior_transfers` (`Machine/Invariant.lean`), taken as hypotheses here;
the main proof proves them. -/
theorem jneFall_state (step : StateStep)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    (machineOf : ∀ {h s w}, Invariant installed h s w → ∀ e ∈ h, MachineInv e.before)
    (transfers : ∀ {h s w}, Invariant installed h s w → CallSetup.PriorTransfers h)
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400e2a) (run : Engine.step P s (.run i) = .next u es) (fall : u.RIP = 0x400e30) :
    Control.gateByte s stateAddr = some 3 := by
  have m := inv.endpoint.refined.machine
  -- The `jne` falls through: ZF is set at `s`.
  obtain ⟨_, _, _, target⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x25a) m sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run
  have rip : u.RIP = if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then
      (JumpForm.jcc32 5 0x25a).target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 (JumpForm.jcc32 5 0x25a).length) := target
  have zf : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true := by
    cases c : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) with
    | true =>
      rw [c, pc, fall] at rip
      exact absurd rip (by decide +kernel)
    | false =>
      rw [condHolds_5] at c
      simpa using c
  -- Back to the `cmpb` at `0x400e23`.
  obtain ⟨h0, e0, i1, j0, w0, split, inv0, _, sel0, ip0, st0, quiet, cap⟩ :=
    cmp_history (machineOf inv) (transfers inv) inv sel
      0x400e23 0x400e2a pc path_400e2a_protected (by decide +kernel) (by decide)
  obtain ⟨ext, byte3⟩ := cmp_400e23 inv0.endpoint.refined.machine sel0 ip0 st0
  have selAfter : Control.selected e0.after := by
    unfold Control.selected
    rw [ext]
    exact sel0
  have flags : s.RFLAGS = e0.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS (cap selAfter)
  rw [flags] at zf
  subst split
  rw [byte_quiet step partsOf h0 e0 i1 inv quiet, Pid1Entries.gateByte_ext ext]
  exact byte3 zf


/-- `jneFall_state` at a state with source facts. -/
theorem jneFall_stateS (step : StateStepS)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x400e2a) (run : Engine.step P s (.run i) = .next u es) (fall : u.RIP = 0x400e30) :
    Control.gateByte s stateAddr = some 3 := by
  have m := inv.endpoint.refined.machine
  -- The `jne` falls through: ZF is set at `s`.
  obtain ⟨_, _, _, target⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x25a) m sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run
  have rip : u.RIP = if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then
      (JumpForm.jcc32 5 0x25a).target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 (JumpForm.jcc32 5 0x25a).length) := target
  have zf : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true := by
    cases c : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) with
    | true =>
      rw [c, pc, fall] at rip
      exact absurd rip (by decide +kernel)
    | false =>
      rw [condHolds_5] at c
      simpa using c
  -- Back to the `cmpb` at `0x400e23`.
  obtain ⟨h0, e0, i1, j0, w0, split, inv0, _, sel0, ip0, st0, quiet, cap⟩ :=
    cmp_history (machines_of_src src) src.extra.transfers inv sel
      0x400e23 0x400e2a pc path_400e2a_protected (by decide +kernel) (by decide)
  obtain ⟨ext, byte3⟩ := cmp_400e23 inv0.endpoint.refined.machine sel0 ip0 st0
  have selAfter : Control.selected e0.after := by
    unfold Control.selected
    rw [ext]
    exact sel0
  have flags : s.RFLAGS = e0.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS (cap selAfter)
  rw [flags] at zf
  subst split
  rw [byte_quietS step h0 e0 i1 inv src quiet, Pid1Entries.gateByte_ext ext]
  exact byte3 zf

end Main

end ProvableZdr.Gate.Proof.Pid1Entries.State

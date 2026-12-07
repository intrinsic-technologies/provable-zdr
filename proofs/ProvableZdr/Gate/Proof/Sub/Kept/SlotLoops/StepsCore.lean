import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # Single steps and the previous instruction (slot loops)

Helpers for `SlotLoops`:
* `jcc8_step`: a `jcc rel8` keeps every register and goes to its target exactly when its
  condition holds (`Census.SwitchBounds`' private `jcc8_reg_step`, with both directions);
* `prev_step_src`: PID 1 selected at an instruction whose only measured predecessor is `prev`
  (`PrevOK`) has the context PID 1's last own step at `prev` left (the private history helpers
  of `Sub.Kept.R14`, copied, with the step fact `E` of the instruction at `prev` passed in);
* `OwnStep pc E`: PID 1's own step at `pc` keeps it selected and relates the states by `E`;
  `ownStep_of_row` gives it from a census effect row. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops

section Steps
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup

private theorem observed_reg {h s i u es pc bytes pre eff} (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = pc) (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (short : bytes.length < 2 ^ 32)
    (step : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (exactly : StepExactAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (guard : pre (attemptState s i.bits)) :
    (eff (attemptState s i.bits)).Holds s u ∧ Control.selected u := by
  obtain ⟨ref, live, _⟩ := m.user sel
  have ready := (m.gateAt sel (ip ▸ limits.1) (ip ▸ limits.2.1)).ready (ip ▸ limits.2.2) i
  have fetch := m.fetch sel text
  obtain ⟨stored, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from ip ▸ fetch)
    (refusalFree_ne_nil free) short
  obtain ⟨v, actual, _, holds, ext⟩ := engineStep_of_stepExact s pid1 ref i live ready
    step exactly fetch guard (refusal_of_codeAt s bytes free stored low)
  cases (Step.Result.next.inj (run.symm.trans actual)).1
  have tables := CryptoBridge.kernelTables_of_effect holds
  refine ⟨holds,
    (tables.project KernelData.current (fun _ _ => rfl)).trans sel.1,
    tables.project (fun k => k.task? pid1) (fun _ _ => rfl) ▸ sel.2⟩

/-- `jcc rel8`: registers kept; the target needs the condition, the fallthrough its failure. -/
theorem jcc8_step {h s i u es} {pc target : BitVec 64} (cc : BitVec 4) (d : BitVec 8)
    (m : Control.MachineControl h s) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc (jccOpcode8 cc :: immBytes 8 d), x ∈ Img.code)
    (free : refusalFree (jccOpcode8 cc :: immBytes 8 d) = true)
    (short : (jccOpcode8 cc :: immBytes 8 d).length < 2 ^ 32)
    (htgt : branchTarget pc 2 (d.signExtend 64) = target)
    (htgtLo : target.toNat < 2 ^ 47)
    (hne : target ≠ pc + (2 : BitVec 64)) :
    Control.selected u ∧ (∀ r, u.regValue r = s.regValue r) ∧
      (u.RIP = target ∨ u.RIP = pc + (2 : BitVec 64)) ∧
      (u.RIP = target → condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true) ∧
      (u.RIP = pc + (2 : BitVec 64) → condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run limits text free short
    (jcc_rel8_effect_step pc cc d) (jcc_rel8_effect_exact pc cc d) ⟨ip, fun _ => htgt ▸ htgtLo⟩
  have dest := holds.rip
  change u.RIP = (if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then branchTarget pc 2 (d.signExtend 64)
    else pc + 2) at dest
  rw [htgt] at dest
  refine ⟨selU, fun r => ?_, ?_, fun htaken => ?_, fun hfall => ?_⟩
  · have g := holds.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val)) (by simp [jccEffect]) rfl
    cases r <;> exact g
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) <;> simp [hcc] at dest <;> simp [dest]
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
    | true => rfl
    | false =>
      rw [hcc] at dest
      exact (hne (htaken.symm.trans dest)).elim
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rfl
    | true =>
      rw [hcc] at dest
      exact (hne (dest.symm.trans hfall)).elim

end Steps

section History
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup Census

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

private theorem inv_at_split {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed front e.before c := by
  obtain ⟨c, arch⟩ := inv.prefix front.length e (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

private theorem parentInstr_source {e : Edge} {pc : BitVec 64}
    (h : parentInstruction e = some pc) :
    ∃ i, e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = pc := by
  cases hd : e.decision <;> simp only [parentInstruction, hd] at h <;> try contradiction
  split at h
  · rename_i hrun
    exact ⟨_, rfl, by simpa [Control.selected] using hrun, Option.some.inj h⟩
  · cases h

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

/-- The one-step path `[prev, cur]`. -/
def prevPath (prev cur : BitVec 64) : InstructionPath :=
  ⟨fun i => (#[prev, cur] : Array (BitVec 64))[i]?.getD 0, 1⟩

/-- PID 1 selected at `cur`, whose only measured predecessor is `prev`: its last own step was at
`prev`, it has not run since, and that step satisfies whatever `stepE` says of a step at `prev`. -/
theorem prev_step_bv_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s)
    {prev cur : BitVec 64} (ip : s.RIP = cur)
    (clear : ProtectedInterior (prevPath prev cur))
    (single : cur.toNat ∉ ReleasePC.repeatString) (away : cur ≠ 0x400000)
    {E : KernelState → KernelState → Prop}
    (stepE : ∀ {g t w' i u es}, Invariant installed g t w' → Control.selected t → t.RIP = prev →
      Engine.step P t (.run i) = .next u es → Control.selected u ∧ E t u) :
    ∃ pre e0 post w0, h = pre ++ e0 :: post ∧ Control.selected e0.before ∧
      e0.before.RIP = prev ∧ Invariant installed pre e0.before w0 ∧ E e0.before e0.after ∧
      Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after := by
  have pos : parentAt s ((prevPath prev cur).pc (prevPath prev cur).steps) :=
    ⟨_, Control.activeContext active.1 active.2, ip⟩
  obtain ⟨pre, suffix, hEq, seq, _⟩ := visible_history_of_prior src.extra.transfers inv clear
    (fun j => by cases j using Fin.cases with
      | zero => exact single
      | succ j => exact j.elim0)
    (fun j hj => by
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      exact away) pos
  change suffix.filterMap parentInstruction = [prev] at seq
  obtain ⟨i0, e0, i1, rfl, _, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
  have q1 : ∀ e ∈ i1, parentInstruction e = none := List.filterMap_eq_nil_iff.mp seq0
  have split0 : h = (pre ++ i0) ++ e0 :: i1 := by rw [hEq]; simp
  obtain ⟨j0, dec0, sel0, ip0⟩ := parentInstr_source run0
  obtain ⟨w0, inv0⟩ := inv_at_split inv split0
  obtain ⟨st0, path0⟩ := last_segment (e := e0) (split0 ▸ inv.reached)
  obtain ⟨sel0', q⟩ := stepE inv0 sel0 ip0 (dec0 ▸ st0)
  have cap : Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after :=
    ctx_of_selected_idle Receive.pid1VisibleKept_closed src.prefixMachine inv (back := [])
      (by rw [List.append_nil]; exact split0) sel0' q1 path0 active
  exact ⟨pre ++ i0, e0, i1, w0, split0, sel0, ip0, inv0, q, cap⟩

end History

/-! ## The Nat-indexed interface -/

section Iface
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup

/-- PID 1's own step at `pc` keeps it selected and relates the states by `E`. -/
structure OwnStep (pc : Nat) (E : KernelState → KernelState → Prop) : Prop where
  step : ∀ {g t w' i u es}, Invariant installed g t w' → Control.selected t → t.RIP.toNat = pc →
    Engine.step P t (.run i) = .next u es → Control.selected u ∧ E t u

/-- `cur`'s only measured predecessor is `prev` (decidable). -/
def PrevOK (q : Nat × Nat) : Bool :=
  decide (q.1 < 2 ^ 64) && decide (q.2 < 2 ^ 64) && pathInteriorClear q.1 q.2 &&
    decide (q.2 ∉ ReleasePC.repeatString) && decide (q.2 ≠ 0x400000)

theorem prev_step_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s)
    {prev cur : Nat} (ip : s.RIP.toNat = cur) (ok : PrevOK (prev, cur) = true)
    {E : KernelState → KernelState → Prop} (stepE : OwnStep prev E) :
    ∃ pre e0 post w0, h = pre ++ e0 :: post ∧ Control.selected e0.before ∧
      e0.before.RIP.toNat = prev ∧ Invariant installed pre e0.before w0 ∧ E e0.before e0.after ∧
      Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after := by
  simp only [PrevOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lp, lc⟩, clear⟩, single⟩, away⟩ := ok
  have tp : (BitVec.ofNat 64 prev).toNat = prev := by simp [Nat.mod_eq_of_lt lp]
  have tc : (BitVec.ofNat 64 cur).toNat = cur := by simp [Nat.mod_eq_of_lt lc]
  have ipB : s.RIP = BitVec.ofNat 64 cur := BitVec.eq_of_toNat_eq (by rw [ip, tc])
  obtain ⟨pre, e0, post, w0, hEq, sel0, ip0, inv0, q, cap⟩ := prev_step_bv_src inv src active ipB
    (prev := BitVec.ofNat 64 prev)
    (fun j => by
      obtain ⟨j, hj⟩ := j
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      show pathInteriorClear (BitVec.ofNat 64 prev).toNat (BitVec.ofNat 64 cur).toNat = true
      rw [tp, tc]; exact clear)
    (by rw [tc]; exact single)
    (fun e => away (by have := congrArg BitVec.toNat e; rw [tc] at this; exact this))
    (fun inv sel ip st => stepE.step inv sel (by rw [ip, tp]) st)
  exact ⟨pre, e0, post, w0, hEq, sel0, by rw [ip0, tp], inv0, q, cap⟩

/-- The registers and flags of a context equality. -/
theorem reg_of_cap {s u : KernelState}
    (cap : Machine.ThreadContext.capture s = Machine.ThreadContext.capture u) (r : X86.Syntax.Reg) :
    s.regValue r = u.regValue r :=
  congrArg (fun c => c.get r) cap

theorem flags_of_cap {s u : KernelState}
    (cap : Machine.ThreadContext.capture s = Machine.ThreadContext.capture u) :
    StatusFlags.ofRFLAGS s.RFLAGS = StatusFlags.ofRFLAGS u.RFLAGS :=
  congrArg (fun c => StatusFlags.ofRFLAGS c.RFLAGS) cap

theorem rip_of_cap {s u : KernelState}
    (cap : Machine.ThreadContext.capture s = Machine.ThreadContext.capture u) :
    s.RIP = u.RIP :=
  congrArg Machine.ThreadContext.RIP cap

/-- A census effect row as an `OwnStep`. -/
theorem ownStep_of_row (row : GateEffectSite) {pc : Nat} (hpc : row.pc.toNat = pc)
    {E : KernelState → KernelState → Prop}
    (hE : ∀ {t u : KernelState} {bits}, (row.effect (attemptState t bits)).Holds t u → E t u) :
    OwnStep pc E := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = row.pc := BitVec.eq_of_toNat_eq (by rw [ip, hpc])
  obtain ⟨holds, ext⟩ := WriteCensus.gateStepExactBacking row inv.endpoint.refined.machine sel at_ st
  exact ⟨⟨by rw [ext]; exact sel.1, by rw [ext]; exact sel.2⟩, hE holds⟩

/-- The registers `rs` as a row, for `regsOK`. -/
def keepRow (rs : List X86.Syntax.Reg) : Row where
  anchors := []
  live := []
  regs := rs

/-- A census effect row whose instruction assigns none of `rs` (by the register table). -/
theorem ownStep_keep (row : GateEffectSite) {pc : Nat} (hpc : row.pc.toNat = pc)
    (rs : List X86.Syntax.Reg) (ok : regsOK (keepRow rs) pc = true)
    {E : KernelState → KernelState → Prop}
    (hE : ∀ {t u : KernelState} {bits}, (row.effect (attemptState t bits)).Holds t u → E t u) :
    OwnStep pc fun t u => E t u ∧ ∀ r ∈ rs, u.regValue r = t.regValue r := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  obtain ⟨selU, e⟩ := (ownStep_of_row row hpc hE).step inv sel ip st
  exact ⟨selU, e, own_regs (r := keepRow rs) ok inv sel ip st⟩

/-- A jcc whose exits are `taken` and `fall`. -/
def JccAt (pc taken fall : Nat) (cc : BitVec 4) : Prop :=
  OwnStep pc fun t u => (∀ r, u.regValue r = t.regValue r) ∧
    (u.RIP.toNat = taken ∨ u.RIP.toNat = fall) ∧
    (u.RIP.toNat = taken → condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) = true) ∧
    (u.RIP.toNat = fall → condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) = false)

theorem jccAt_of {pc : BitVec 64} {target : BitVec 64} (cc : BitVec 4) (d : BitVec 8)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc (jccOpcode8 cc :: immBytes 8 d), x ∈ Img.code)
    (free : refusalFree (jccOpcode8 cc :: immBytes 8 d) = true)
    (htgt : branchTarget pc 2 (d.signExtend 64) = target)
    (htgtLo : target.toNat < 2 ^ 47)
    (hne : target ≠ pc + (2 : BitVec 64)) :
    JccAt pc.toNat target.toNat (pc + 2).toNat cc := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = pc := BitVec.eq_of_toNat_eq ip
  obtain ⟨selU, keep, dir, tk, fl⟩ := jcc8_step cc d inv.endpoint.refined.machine sel at_ st limits
    text free (by simp [immBytes]) htgt htgtLo hne
  refine ⟨selU, keep, ?_, fun e => tk (BitVec.eq_of_toNat_eq e), fun e => fl (BitVec.eq_of_toNat_eq e)⟩
  rcases dir with d | d
  · exact .inl (by rw [d])
  · exact .inr (by rw [d])

end Iface

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops

import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Writable

/-! # Loads at a residue PC: shared shapes

Every pointer or index load of the residue is a lifted `exec` with precondition
`ForAllInputs (DataLoadPre p (fun s => AddrMode.addr am s (p + L)) w)` and an effect that writes no
memory. Its guard is "the `w` bytes at the address are readable".

* `load_guard_of_read`: the guard from `Readable` at the address (any readable window).
* `baseLoad_guard`: `[b + d]` with the base in `[lo, hi]` and the bytes in the gate BSS
  `[0x408000, 0x554728)` (`Facts.read`); the arithmetic is one `decide`.
* `regIn`, `regIn_sound`: a decidable check that every case of the provenance table
  (`Census.Prov.gateTable`, through `cases_of_table`) at `pc` bounds a register by a constant or
  phase-frame origin; `RunAfter.tableLoad` combines it with `baseLoad_guard` at a residue
  successor. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Census Census.Prov

theorem capture_get (s : KernelState) (r : X86.Syntax.Reg) :
    (Machine.ThreadContext.capture s).get r = s.regValue r := by cases r <;> rfl

/-! ## The guard of a load -/

/-- A load of `w` bytes that writes no memory: its guard is the bytes readable. -/
theorem load_guard_of_read {p : BitVec 64} {am : AddrMode} {L w : Nat}
    {eff : KernelState → X86Proofs.Effect} {st : KernelState} (hrip : st.RIP = p)
    (R : Readable st.external (am.addr st (p + BitVec.ofNat 64 L)) w)
    (noMem : ((eff st).components.all fun c => !c.isMem) = true) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr am s (p + BitVec.ofNat 64 L)) w))
      eff st st.external :=
  ⟨(forAllInputs_dataLoadPre hrip).2 R,
    X86Proofs.Lift.WriteGuard.writesOk_of_noMem _ _ _ (noMem_of_all noMem)⟩

/-- `[b + d]` with the base register in `[lo, hi]` and the bytes in the gate BSS. -/
theorem baseLoad_guard {p : BitVec 64} {b : BitVec 4} {d : Disp} {L w : Nat}
    {eff : KernelState → X86Proofs.Effect} {st : KernelState} {lo hi : Nat} (f : Facts p st)
    (base : lo ≤ (AddrMode.reg64 b st).toNat ∧ (AddrMode.reg64 b st).toNat ≤ hi)
    (fits : decide (0x408000 ≤ lo + d.value.toNat ∧ hi + d.value.toNat + w ≤ 0x554728) = true)
    (noMem : ((eff st).components.all fun c => !c.isMem) = true) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base b d) s (p + BitVec.ofNat 64 L)) w))
      eff st st.external := by
  have ok := of_decide_eq_true fits
  have e : (AddrMode.addr (.base b d) st (p + BitVec.ofNat 64 L)).toNat =
      (AddrMode.reg64 b st).toNat + d.value.toNat := by
    change (AddrMode.reg64 b st + d.value).toNat = _
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact load_guard_of_read f.rip (f.read _ w (by rw [e]; omega) (by rw [e]; omega)) noMem

/-! ## Register bounds from the provenance table -/

/-- The value an origin denotes, when it is a constant or the phase frame. -/
def originNat : Origin → Option Nat
  | .base (.constant c) => some c
  | .base .phase => some Control.phaseSP
  | _ => none

/-- The range lies in `[lo, hi]`. -/
def rangeIn (lo hi : Nat) (r : Range) : Bool :=
  match originNat r.origin with
  | some b => decide ((lo : Int) ≤ (b : Int) + r.lower ∧ (b : Int) + r.upper ≤ (hi : Int))
  | none => false

/-- Every case of the table at `pc` has a value fact for `reg` whose ranges lie in `[lo, hi]`. -/
def regIn (pc : Nat) (reg : X86.Syntax.Reg) (lo hi : Nat) : Bool :=
  (casesAt pc).all fun c => c.values.any fun f =>
    f.destination == .reg reg && f.alternatives.all (rangeIn lo hi)

theorem rangeIn_sound {lo hi : Nat} {r : Range} (ok : rangeIn lo hi r = true) {h s v}
    (c : r.Contains h s v) : lo ≤ v ∧ v ≤ hi := by
  obtain ⟨b, den, l, u⟩ := c
  rcases r with ⟨origin, lower, upper⟩
  cases origin with
  | base bs =>
    cases bs with
    | constant c =>
      simp only [rangeIn, originNat, decide_eq_true_eq] at ok
      change b = c at den
      subst den
      dsimp only at l u
      omega
    | phase =>
      simp only [rangeIn, originNat, decide_eq_true_eq] at ok
      change b = Control.phaseSP at den
      subst den
      dsimp only at l u
      omega
    | argument => simp [rangeIn, originNat] at ok
  | loaded _ => simp [rangeIn, originNat] at ok

theorem regIn_sound {h s ctx} {pc : Nat} {reg : X86.Syntax.Reg} {lo hi : Nat}
    (check : regIn pc reg lo hi = true) (facts : HoldsAt gateTable h s ctx)
    (at_ : ctx.RIP.toNat = pc) : lo ≤ (ctx.get reg).toNat ∧ (ctx.get reg).toNat ≤ hi := by
  obtain ⟨c, mem, holds⟩ := cases_of_table facts
  rw [at_] at mem
  have hc := List.all_eq_true.mp check c mem
  obtain ⟨f, fmem, fok⟩ := List.any_eq_true.mp hc
  rw [Bool.and_eq_true] at fok
  obtain ⟨dest, alts⟩ := fok
  have dest' : f.destination = .reg reg := by simpa using dest
  obtain ⟨v, hv, r, rmem, rc⟩ := holds.1 f fmem
  rw [dest'] at hv
  change v = (ctx.get reg).toNat at hv
  subst hv
  exact rangeIn_sound (List.all_eq_true.mp alts r rmem) rc

namespace RunAfter

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

/-- A register the provenance table bounds at the successor, at every framed attempt state. -/
theorem tableReg (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs)
    {reg : X86.Syntax.Reg} {lo hi : Nat} (check : regIn p.toNat reg lo hi = true) :
    lo ≤ ((attemptState t k.bits).regValue reg).toNat ∧
      ((attemptState t k.bits).regValue reg).toNat ≤ hi := by
  have bound := regIn_sound check r.table (by change u.RIP.toNat = _; rw [rip])
  rw [capture_get] at bound
  have same : (attemptState t k.bits).regValue reg = u.regValue reg := frame.regValue reg
  rw [same]
  exact bound

/-- `[b + d]` at a residue successor whose base register the provenance table bounds. -/
theorem tableLoad (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs)
    {reg : X86.Syntax.Reg} {b : BitVec 4} {d : Disp} {L wd lo hi : Nat}
    {eff : KernelState → X86Proofs.Effect}
    (check : regIn p.toNat reg lo hi = true)
    (fits : decide (0x408000 ≤ lo + d.value.toNat ∧ hi + d.value.toNat + wd ≤ 0x554728) = true)
    (base : ∀ st : KernelState, AddrMode.reg64 b st = st.regValue reg)
    (noMem : ∀ st : KernelState, ((eff st).components.all fun c => !c.isMem) = true) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base b d) s (p + BitVec.ofNat 64 L)) wd))
      eff (attemptState t k.bits) (attemptState t k.bits).external := by
  have facts := r.facts frame k
  rw [rip] at facts
  refine baseLoad_guard facts ?_ fits (noMem _)
  rw [base]
  exact r.tableReg rip frame k check

end RunAfter

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

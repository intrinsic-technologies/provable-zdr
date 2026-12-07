import ProvableZdr.Gate.Census.RunCensus

/-! # Leaf 4: `Receive.Pid1OnlyStartEntersMain`

Proves that across all 4,841 reached PID-1 gate PCs (plus certified crypto bodies),
the ONLY non-pop PID-1 instruction outside `gate_main` (`[0x400980, 0x4011a0)`) that lands
inside `gate_main` is `0x40000a` (`call 0x400980`).

Verified in a single `decide +kernel` sweep over `Census.All.allEntries` (using `Nat` bounds)
together with `LiveCryptoDF.liveCrypto_step_stack`! -/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Verbatim `Receive.InMain` (`Contracts/Receive/ReqEndPrelude.lean:68`). -/
def InMain (s : KernelState) : Prop :=
  ∃ ctx, Control.scrubContext s = some ctx ∧ 0x400980 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat < 0x4011a0

/-- Verbatim `Receive.Pid1OnlyStartEntersMain` (`Contracts/Receive/ReqEndPrelude.lean:74`). -/
def Pid1OnlyStartEntersMain : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run i) = .next u es →
    (s.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ s.RIP.toNat) →
    stackChange ⟨s, .run i, u, es⟩ ≠ .pop →
    InMain u → s.RIP = 0x40000a

/-- Verbatim `Receive.Pid1OnlyStartAt` (`Contracts/Receive/ReqEndPrelude.lean`). -/
def Pid1OnlyStartAt (h : List Edge) (s : KernelState) : Prop :=
  ∀ {w i u es}, Invariant installed h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run i) = .next u es →
    (s.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ s.RIP.toNat) →
    stackChange ⟨s, .run i, u, es⟩ ≠ .pop →
    InMain u → s.RIP = 0x40000a

private def inMainNat (n : Nat) : Bool :=
  decide (0x400980 ≤ n) && decide (n < 0x4011a0)

private def switchTargetsAvoidMain (j : GateJumpTable) : Bool :=
  (List.range j.count).all fun k => !inMainNat (rodataTarget (j.offset + 8 * k)).toNat

private def entryOkMain (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1.toNat
  if inMainNat pc || pc == 0x40000a then true
  else
    match p.2 with
    | .sys => true
    | .ord _ np =>
      match np with
      | .fall nxt => !inMainNat nxt.toNat
      | .branch tgt none => !inMainNat tgt.toNat
      | .branch tgt (some fl) => !inMainNat tgt.toNat && !inMainNat fl.toNat
      | .callDirect tgt => !inMainNat tgt.toNat
      | .callIndirect tgt => !inMainNat tgt.toNat
      | .rep fl => !inMainNat pc && !inMainNat fl.toNat
      | .switch j => switchTargetsAvoidMain j
      | .ret => true

set_option maxRecDepth 32768 in
private theorem allEntries_onlyStartMain :
    All.allEntries.all entryOkMain = true := by
  decide +kernel

private theorem not_inMainNat_iff {n : Nat} (h : !inMainNat n = true) :
    ¬ (0x400980 ≤ n ∧ n < 0x4011a0) := by
  intro ⟨hlo, hhi⟩
  simp [inMainNat, hlo, hhi] at h

/-- `SwitchBounds` at one state of a history. -/
def SwitchAt (h : List Edge) (s : KernelState) : Prop :=
  ∀ {w}, Invariant installed h s w → Control.selected s →
    ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count

/-- `Receive.Pid1OnlyStartAt` from the jump-table bounds at the same state. -/
theorem pid1OnlyStartAt_of_switch {h s} (sb : SwitchAt h s) : Pid1OnlyStartAt h s := by
  intro w i u es inv _mi active step outside notPop inMainU
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have hreached := gate_reached_of_gateInstruction gate
    obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached hreached
    have hok := List.all_eq_true.mp allEntries_onlyStartMain (s.RIP, kind) hmem
    by_cases hstart : s.RIP = 0x40000a
    · exact hstart
    · exfalso
      have hnotMain : inMainNat s.RIP.toNat = false := by
        unfold inMainNat
        rcases outside with hlt | hge
        · simp [Nat.not_le_of_gt hlt]
        · simp [Nat.not_lt_of_ge hge]
      have hne : (s.RIP.toNat == 0x40000a) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro eq
        exact hstart (BitVec.toNat_inj.mp eq)
      have hspec := hspecFn inv active rfl step
      dsimp only [entryOkMain] at hok
      rw [hnotMain, hne] at hok
      simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hok
      cases kind with
      | sys =>
        obtain ⟨task, entry, lookup, phase, _, _, _⟩ := hspec
        obtain ⟨ctx, found, _, _⟩ := inMainU
        simp [Control.scrubContext, lookup, phase, bind, Option.bind] at found
      | ord se np =>
        have row := hspec.1
        have selU : Control.selected u :=
          ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
        obtain ⟨ctx, found, hloU, hhiU⟩ := inMainU
        cases Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans found)
        change 0x400980 ≤ u.RIP.toNat at hloU
        change u.RIP.toNat < 0x4011a0 at hhiU
        have hnp := hspec.2.2
        cases np with
        | fall nxt =>
          exact not_inMainNat_iff hok ⟨hnp.1 ▸ hloU, hnp.1 ▸ hhiU⟩
        | branch tgt fallOpt =>
          cases fallOpt with
          | none =>
            rcases hnp.2.2.2.2 with ht | ⟨_, hbad, _, _⟩
            · exact not_inMainNat_iff hok ⟨ht ▸ hloU, ht ▸ hhiU⟩
            · cases hbad
          | some fl =>
            simp only [Bool.and_eq_true] at hok
            rcases hnp.2.2.2.2 with ht | ⟨f, hf, hrip, _⟩
            · exact not_inMainNat_iff hok.1 ⟨ht ▸ hloU, ht ▸ hhiU⟩
            · cases Option.some.inj hf
              exact not_inMainNat_iff hok.2 ⟨hrip ▸ hloU, hrip ▸ hhiU⟩
        | callDirect tgt =>
          exact not_inMainNat_iff hok ⟨hnp.1 ▸ hloU, hnp.1 ▸ hhiU⟩
        | callIndirect tgt =>
          exact not_inMainNat_iff hok ⟨hnp.1 ▸ hloU, hnp.1 ▸ hhiU⟩
        | rep fl =>
          simp only [Bool.and_eq_true] at hok
          rcases hnp.2.2.2 with hsame | hf
          · rw [hsame] at hloU hhiU; omega
          · exact not_inMainNat_iff hok.2 ⟨hf ▸ hloU, hf ▸ hhiU⟩
        | switch j =>
          obtain ⟨hrip, hbound⟩ := hnp
          have hlt := sb inv active j hrip
          have htarget := (hbound hlt).1
          have hmemIdx : (j.index s).toNat ∈ List.range j.count := List.mem_range.mpr hlt
          have hnot := List.all_eq_true.mp hok (j.index s).toNat hmemIdx
          exact not_inMainNat_iff hnot ⟨htarget ▸ hloU, htarget ▸ hhiU⟩
        | ret =>
          -- Every `.ret` row has `se = .retPop`, so `stackChange = .pop`, contradicting `notPop`!
          have hse : se = .retPop := by
            have hretPop : All.allEntries.all (fun p => match p.2 with
                | .ord se' .ret => se' == .retPop
                | _ => true) = true := by decide +kernel
            have h1 := List.all_eq_true.mp hretPop (s.RIP, .ord se .ret) hmem
            exact beq_iff_eq.mp h1
          subst hse
          exact notPop hspec.2.1.2
  · exfalso
    -- Inside LiveCrypto: `liveCrypto_step_stack` shows either `u` is still in crypto (outside gate text)
    -- or `u` returned from crypto (`stackChange = .pop`, contradicting `notPop`)!
    obtain ⟨_, _, selU, hstk⟩ := LiveCryptoDF.liveCrypto_step_stack inv live active step
    obtain ⟨ctx, found, hloU, hhiU⟩ := inMainU
    cases Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans found)
    change 0x400980 ≤ u.RIP.toNat at hloU
    change u.RIP.toNat < 0x4011a0 at hhiU
    rcases hstk with ⟨_, houtU, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpop⟩
    · omega
    · exact notPop hpop

/-- `Receive.Pid1OnlyStartEntersMain` from `SwitchBounds`. -/
theorem pid1OnlyStartEntersMain_of_switch (sb : SwitchBounds) : Pid1OnlyStartEntersMain :=
  fun inv => pid1OnlyStartAt_of_switch (fun inv' => sb inv') inv

/-- Leaf 4 (`Receive.Pid1OnlyStartEntersMain`) from `GateTransferCoverage`, `Pid1VisibleKept`,
and `ReachedMachineInv`. -/
theorem pid1OnlyStartEntersMain_of_coverage (cov : GateTransferCoverage)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv) : Pid1OnlyStartEntersMain :=
  pid1OnlyStartEntersMain_of_switch (switchBounds_of_coverage cov visibleKept machine)

end ProvableZdr.Gate.Proof.Census

import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.StateSrcDefs
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateCallsIssue
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCore
import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SessionErrCore
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400400
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10

/-! # `StateStepS` from the output spill word

`State.StateStep` (`StateTable.lean`'s `stateStep_of_spill_all`) with `SourceFacts` at the step's
source in place of the engine's parts. It is the state-byte `0x5510e0` copy of
the source-state child-slot step (`Sub.Kept.childSlotStep_src_of`,
`SlotLoose.childSlotStep_of_spill_src`),
as `StateStep.lean`'s `stateStep_of` is the copy of `childSlotStep_of`. An accepted step that is not
PID 1's own instruction at a writer is one of three kinds:
* PID 1's own gate instruction: the write census (`stateS_writes_ok`, a copy of `StateCensus.lean`
  on `Sub.Kept.ChildSlotCensusCore`) bounds every store away from the byte, except at the loose
  PCs, whose stores the source-state facts bound (`stateLoose_ofS`):
  - `gate_phase`'s `k(%rbx)` stores, with `rbx = 0x44e040` from `Session.Src.rbx_at`;
  - the exit wipe (`SlotLoose.wipe_stores_frame` with `Wipe.postInvS`);
  - `gate_main`'s body scrubs (`SlotLoops.c_end_indS`, which carries the end bound
    `rC ≤ 0x5510d0`, and `SlotLoops.a_atS`), its session wipe (`SlotLoops.const_stores_frame`
    with `Scrub.inv_ofS`) and its pipe-array store (`SlotLoops.Pipe.s_word_at_src`), the scrub
    length from the saved `%r14` (`SaveCalls.phaseR14Slot_src`);
  - `gate_phase`'s loops (`decrypt_withinS`, `zero_withinS`, `pipe_withinS`);
  - `memset`/`memcpy`'s `rep` stores (`LibStores.rep_keepsS`, `RepClear`) and the pipe store
    `0x400487` (`LibStores.cleanup_400487S`);
  - the cleanup's lane clear `0x40042e` (`LibStores.rbp_body_src`) and `gate_phase`'s failure-lane
    clear `0x4039a1` (`rbx = 0x44e040` from `Session.rbx_err_src`, the reap-error row);
* PID 1's step inside a crypto call: the callee's stack lies below `ACTIVE`, and its output misses
  the byte (`stateCryptoApartS`, a copy of `stateCryptoApart_of` on the output registers at the
  archived CALL, `callOutputRegs_of_src`);
* an edge on which PID 1 does not run: the kernel's copy-out for PID 1's saved call or wait misses
  the byte (`CallsCarrier`, from `Calls.stateBounds_at_issue` with the operands
  `⟨SlotCalls.ioctlRbx_src, spill⟩`), at the given source facts.

The copies sit in `State.StepSrc` with names ending in `S`: their originals (`StateCensus.lean`,
`StateLoose.lean`, `StateScrub.lean`, `StateCalls.lean`, `StateStep.lean`, `StateTable.lean`)
reach the history induction through `OfInv.lean`, `PhaseRows.lean` and `SaveCalls.lean`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State.StepSrc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open Sub.Kept

/-! ## The census -/

section Census

/-- The state byte as the bytes of a row. -/
def stateRowS : Row where
  anchors := []
  live := []
  bytes := [(0x5510e0, 0x5510e1)]

theorem stateRowS_Q : stateRowS.Q stateAddr :=
  ⟨(0x5510e0, 0x5510e1), by simp [stateRowS], by decide, by decide⟩

/-- The loose stores of the state byte that are not loose for the child slot. -/
def stateExtraPCsS : List Nat := [0x40042e, 0x4039a1]

/-- The census check of one store: a writer, a loose PC, or `writeOK`. -/
def stateStoreOKS (row : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  writerPCs.contains row.1.toNat || slotLoosePCs.contains row.1.toNat ||
    stateExtraPCsS.contains row.1.toNat || writeOK stateRowS row.1.toNat row.2

set_option maxRecDepth 100000

theorem stateS_SpecialRows : WriteCensus.SpecialRows.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400000 : WriteCensus.W400000.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400014 : WriteCensus.W400014.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400047 : WriteCensus.W400047.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400083 : WriteCensus.W400083.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4000c0 : WriteCensus.W4000c0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4000e0 : WriteCensus.W4000e0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400100 : WriteCensus.W400100.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400120 : WriteCensus.W400120.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400140 : WriteCensus.W400140.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400160 : WriteCensus.W400160.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400180 : WriteCensus.W400180.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4001a0 : WriteCensus.W4001a0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4001c0 : WriteCensus.W4001c0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4001e0 : WriteCensus.W4001e0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400200 : WriteCensus.W400200.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400220 : WriteCensus.W400220.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400240 : WriteCensus.W400240.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400260 : WriteCensus.W400260.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400280 : WriteCensus.W400280.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4002a0 : WriteCensus.W4002a0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4002c0 : WriteCensus.W4002c0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4002e0 : WriteCensus.W4002e0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400310 : WriteCensus.W400310.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400330 : WriteCensus.W400330.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400350 : WriteCensus.W400350.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400370 : WriteCensus.W400370.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400390 : WriteCensus.W400390.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4003b0 : WriteCensus.W4003b0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4003d0 : WriteCensus.W4003d0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4003f0 : WriteCensus.W4003f0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400400 : WriteCensus.W400400.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400510 : WriteCensus.W400510.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400560 : WriteCensus.W400560.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4005f0 : WriteCensus.W4005f0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400980P0 : WriteCensus.W400980P0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400980P1 : WriteCensus.W400980P1.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W400980P2 : WriteCensus.W400980P2.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P00 : WriteCensus.W4011a0P00.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P01 : WriteCensus.W4011a0P01.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P02 : WriteCensus.W4011a0P02.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P03 : WriteCensus.W4011a0P03.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P04 : WriteCensus.W4011a0P04.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P05 : WriteCensus.W4011a0P05.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P06 : WriteCensus.W4011a0P06.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P07 : WriteCensus.W4011a0P07.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P08 : WriteCensus.W4011a0P08.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P09 : WriteCensus.W4011a0P09.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P10 : WriteCensus.W4011a0P10.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P11 : WriteCensus.W4011a0P11.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P12 : WriteCensus.W4011a0P12.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P13 : WriteCensus.W4011a0P13.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P14 : WriteCensus.W4011a0P14.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P15 : WriteCensus.W4011a0P15.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P16 : WriteCensus.W4011a0P16.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P17 : WriteCensus.W4011a0P17.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P18 : WriteCensus.W4011a0P18.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P19 : WriteCensus.W4011a0P19.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4011a0P20 : WriteCensus.W4011a0P20.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W405e1f : WriteCensus.W405e1f.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W405e30 : WriteCensus.W405e30.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W405e40 : WriteCensus.W405e40.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W405e49 : WriteCensus.W405e49.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W405e60 : WriteCensus.W405e60.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W405e70 : WriteCensus.W405e70.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W406010 : WriteCensus.W406010.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W406060 : WriteCensus.W406060.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4062b0 : WriteCensus.W4062b0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W406310 : WriteCensus.W406310.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4063b0 : WriteCensus.W4063b0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W406410 : WriteCensus.W406410.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W406520 : WriteCensus.W406520.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W406578 : WriteCensus.W406578.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W406580 : WriteCensus.W406580.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4065d0 : WriteCensus.W4065d0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4066d0 : WriteCensus.W4066d0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W406720 : WriteCensus.W406720.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W4067f0 : WriteCensus.W4067f0.entries.all stateStoreOKS = true := by decide +kernel
theorem stateS_W406820 : WriteCensus.W406820.entries.all stateStoreOKS = true := by decide +kernel

/-- Every other store of the write census misses the state byte by `writeOK`. -/
theorem stateS_writes_ok : WriteCensus.All.allEntries.all stateStoreOKS = true := by
  rw [WriteCensus.All.allEntries, List.all_flatten]
  simp only [WriteCensus.All.allRegions, List.all_cons, List.all_nil, Bool.and_true,
    stateS_SpecialRows, stateS_W400000, stateS_W400014, stateS_W400047, stateS_W400083, stateS_W4000c0, stateS_W4000e0, stateS_W400100, stateS_W400120, stateS_W400140, stateS_W400160, stateS_W400180, stateS_W4001a0, stateS_W4001c0, stateS_W4001e0, stateS_W400200, stateS_W400220, stateS_W400240, stateS_W400260, stateS_W400280, stateS_W4002a0, stateS_W4002c0, stateS_W4002e0, stateS_W400310, stateS_W400330, stateS_W400350, stateS_W400370, stateS_W400390, stateS_W4003b0, stateS_W4003d0, stateS_W4003f0, stateS_W400400, stateS_W400510, stateS_W400560, stateS_W4005f0, stateS_W400980P0, stateS_W400980P1, stateS_W400980P2, stateS_W4011a0P00, stateS_W4011a0P01, stateS_W4011a0P02, stateS_W4011a0P03, stateS_W4011a0P04, stateS_W4011a0P05, stateS_W4011a0P06, stateS_W4011a0P07, stateS_W4011a0P08, stateS_W4011a0P09, stateS_W4011a0P10, stateS_W4011a0P11, stateS_W4011a0P12, stateS_W4011a0P13, stateS_W4011a0P14, stateS_W4011a0P15, stateS_W4011a0P16, stateS_W4011a0P17, stateS_W4011a0P18, stateS_W4011a0P19, stateS_W4011a0P20, stateS_W405e1f, stateS_W405e30, stateS_W405e40, stateS_W405e49, stateS_W405e60, stateS_W405e70, stateS_W406010, stateS_W406060, stateS_W4062b0, stateS_W406310, stateS_W4063b0, stateS_W406410, stateS_W406520, stateS_W406578, stateS_W406580, stateS_W4065d0, stateS_W4066d0, stateS_W406720, stateS_W4067f0, stateS_W406820]

end Census

/-! ## The loose stores -/

open WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc (ctxOf here_of)

/-- PID 1's selected step at `pc` keeps the state byte, at a state with source facts. -/
def StateKeepsS (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    Control.gateByte u stateAddr = Control.gateByte s stateAddr

/-- Copy of `State.keep_regDisp`: a `regDisp` store of the write census whose bytes miss the state
byte keeps it. -/
theorem keep_regDispS {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
    (spec : WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (nowrap : (gpr64 s reg).toNat + disp.toNat + wd < 2 ^ 64)
    (miss : (gpr64 s reg).toNat + disp.toNat + wd ≤ 0x5510e0 ∨
      0x5510e0 < (gpr64 s reg).toNat + disp.toNat) :
    Control.gateByte u stateAddr = Control.gateByte s stateAddr := by
  apply (spec inv sel ip step).1 stateAddr
  rintro ⟨j, hj, e⟩
  have one : (gpr64 s reg + disp).toNat = (gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [add_toNat_of_lt (by rw [one]; omega), one] at e
  have sa : stateAddr = 0x5510e0 := rfl
  omega

/-! ### Stores through the session pointer -/

/-- Copy of `State.stateRbxPCs`: `SlotLoose.rbxStorePCs` without the writers `0x402d77` and
`0x4032bb`. -/
def stateRbxPCsS : List Nat :=
  [0x4012c5, 0x4012d9, 0x4012e7, 0x402976, 0x40297d, 0x402984, 0x40298b, 0x402992, 0x402999,
   0x4029a0, 0x4029a7, 0x4029ae, 0x4029b5, 0x4029bc, 0x4029c3, 0x4029ca, 0x4029d1, 0x4029d8,
   0x4029df, 0x4029e6, 0x4029ed, 0x4029f4, 0x4029fb, 0x402a02, 0x402a09, 0x402a10, 0x402a17,
   0x402a1e, 0x402a25, 0x402a2c, 0x402a33, 0x402a3a, 0x402a41, 0x402a48, 0x402a4f, 0x402a6f,
   0x402a76, 0x402a7d, 0x402a84, 0x402a90, 0x402a9c, 0x402aa8, 0x402ab5, 0x402ac2, 0x402acf,
   0x402adc, 0x402ae9, 0x402af6, 0x402b06, 0x402b16, 0x402b25, 0x402b34, 0x402b43, 0x402b52,
   0x402b5e, 0x402b6a, 0x402b76, 0x402b82, 0x402b8e, 0x402b95, 0x402b9c, 0x402ba3, 0x402baa,
   0x402bb0, 0x402bb6, 0x402bbc, 0x402bc3, 0x402bca, 0x402bd1, 0x402c02, 0x402d4b, 0x402d52,
   0x402d61, 0x402d70, 0x403216, 0x403227, 0x40322e, 0x403235, 0x40323c, 0x403243,
   0x40324a, 0x403251, 0x403258, 0x40325f, 0x403266, 0x40326d, 0x403274, 0x40327b, 0x403282,
   0x403289, 0x403290, 0x40329e, 0x4033f6]

/-- Copy of `State.stateRbxOK`: the PC is measured, lies on a span of `gate_phase`'s own frame on
`Session.rbxRow`, and its census entries are `k(%rbx)` stores clear of the state byte when
`rbx = 0x44e040`. -/
def stateRbxOKS (pc : Nat) : Bool :=
  ReleasePC.reached pc && Session.rbxLive.any (fun p => p.chain.isEmpty && p.has pc) &&
    All.allEntries.all fun row => row.1.toNat != pc ||
      match row.2 with
      | .none => true
      | .regDisp reg disp w =>
          decide (reg = 3) && decide (0x44e040 + disp.toNat + w < 2 ^ 64) &&
            decide (0x44e040 + disp.toNat + w ≤ 0x5510e0 ∨ 0x5510e0 < 0x44e040 + disp.toNat)
      | _ => false

set_option maxRecDepth 100000 in
theorem stateRbxS_ok : stateRbxPCsS.all stateRbxOKS = true := by decide +kernel

/-- Copy of `State.stateRbxOK_keeps` with `Session.Src.rbx_at` (as `SlotLoose.rbxStoreOK_keepsS`). -/
theorem stateRbxOK_keepsS {pc : Nat} (ok : stateRbxOKS pc = true) : StateKeepsS pc := by
  intro h s w i u es inv sf active at_ step
  unfold stateRbxOKS at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨reach, span⟩, entries⟩ := ok
  obtain ⟨p, pmem, pok⟩ := List.any_eq_true.mp span
  rw [Bool.and_eq_true, List.isEmpty_iff, Span.has_iff] at pok
  obtain ⟨nil, lo, hi⟩ := pok
  subst at_
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    Session.Src.rbx_at _ (Nat.le_refl _) inv sf (ctxOf s) (here_of active)
      ⟨p, pmem, lo, hi, by rw [nil]; exact List.nil_prefix⟩
  obtain ⟨wk, row, spec⟩ := All.writeSpec_of_reached (pc := s.RIP) reach
  have e := List.all_eq_true.mp entries _ row
  simp only [bne_self_eq_false, Bool.false_or] at e
  refine (spec inv active rfl step).1 stateAddr ?_
  have sa : stateAddr = 0x5510e0 := rfl
  cases wk with
  | none => exact fun may => may
  | regDisp reg disp wd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨r3, nowrap⟩, miss⟩ := e
    subst r3
    rintro ⟨j, hj, eq⟩
    have g : gpr64 s 3 = 0x44e040 := rb
    rw [g] at eq
    have addrEq : ((0x44e040 : BitVec 64) + disp + BitVec.ofNat 64 j).toNat =
        0x44e040 + disp.toNat + j := by
      have k : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, k]
      omega
    rw [addrEq] at eq
    omega
  | _ => simp at e

theorem stateRbx_keepS : ∀ pc ∈ stateRbxPCsS, StateKeepsS pc := fun pc mem =>
  stateRbxOK_keepsS (List.all_eq_true.mp stateRbxS_ok pc mem)

/-! ### The exit wipe -/

/-- The exit wipe writes inside `[0x4510c0, 0x5510dc)` (`SlotLoose.wipe_stores_frame`, with the
post-call walk from the source facts). -/
theorem wipe_keepS : ∀ pc ∈ SlotLoose.wipeStorePCs, StateKeepsS pc := by
  intro pc mem h s w i u es inv sf active ip step
  exact SlotLoose.wipe_stores_frame pc mem inv (Pid1Entries.Wipe.postInvS inv sf) active ip step
    stateAddr (.inr (by decide))

/-! ### `gate_main`'s body scrubs, session wipe and pipe-array store -/

/-- Copy of `SlotLoops.Pid1State.storeCT` on `SlotLoops.c_end_indS`: the unrolled loop's stores
lie below `rC ≤ 0x5510d0`. -/
theorem storeCTS {b : Nat} {rP rC : X86.Syntax.Reg} (F : SlotLoops.ScrubS b rP rC) {pc k : Nat}
    (hk : k < 8) (lo : b + 40 ≤ pc) (hi : pc ≤ b + 67)
    (spec : WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1)) :
    StateKeepsS pc := by
  intro h s w i u es inv sf sel ip step
  obtain ⟨⟨c1, c2, _⟩, c4⟩ :=
    SlotLoops.c_end_indS F _ (Nat.le_refl _) inv sf sel (by omega) (by omega)
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine keep_regDispS spec inv sel (SlotLoops.ripOf ip (by have := F.small; omega)) step ?_ ?_
  · rw [SlotLoops.gpr_eq, kk]; omega
  · rw [SlotLoops.gpr_eq, kk]; omega

/-- Copy of `SlotLoops.Pid1State.storeA` on `SlotLoops.a_atS`: the byte loop's store lies below
`0x4510c8`. -/
theorem storeAS {b : Nat} {rP rC : X86.Syntax.Reg} (F : SlotLoops.ScrubS b rP rC) :
    StateKeepsS (b + 16) := by
  intro h s w i u es inv sf sel ip step
  obtain ⟨_, a2, a3, a4⟩ := SlotLoops.a_atS F inv sf sel ip
  have kk : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have ml := Nat.mod_lt (s.regValue .r14).toNat (by decide : 8 > 0)
  refine keep_regDispS F.w16 inv sel (SlotLoops.ripOf ip (by have := F.small; omega)) step ?_ ?_
  · rw [SlotLoops.gpr_eq, kk]; omega
  · rw [SlotLoops.gpr_eq, kk]; omega

/-- Every store of one scrub keeps the state byte. -/
theorem scrub_stateS {b : Nat} {rP rC : X86.Syntax.Reg} (F : SlotLoops.ScrubS b rP rC) :
    ∀ pc ∈ SlotLoops.scrubPCs b, StateKeepsS pc := by
  intro pc mem
  simp only [SlotLoops.scrubPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeAS F
  · exact @storeCTS b rP rC F _ 0 (by omega) (by omega) (by omega) F.w40
  · exact @storeCTS b rP rC F _ 1 (by omega) (by omega) (by omega) F.w43
  · exact @storeCTS b rP rC F _ 2 (by omega) (by omega) (by omega) F.w47
  · exact @storeCTS b rP rC F _ 3 (by omega) (by omega) (by omega) F.w51
  · exact @storeCTS b rP rC F _ 4 (by omega) (by omega) (by omega) F.w55
  · exact @storeCTS b rP rC F _ 5 (by omega) (by omega) (by omega) F.w59
  · exact @storeCTS b rP rC F _ 6 (by omega) (by omega) (by omega) F.w63
  · exact @storeCTS b rP rC F _ 7 (by omega) (by omega) (by omega) F.w67

/-- The session wipe writes at or above `0x5510e1` (`SlotLoops.const_stores_frame`). -/
theorem const_keepS (saved : PhaseR14SlotSrc) : ∀ pc ∈ SlotLoops.constPCs, StateKeepsS pc := by
  intro pc mem h s w i u es inv sf sel ip step
  exact SlotLoops.const_stores_frame pc mem inv
    (Pid1Entries.Scrub.inv_ofS (scrubLength_src saved) inv sf) sel ip step stateAddr (by decide)

/-- `movl $-1, (%rax)` at `0x400699` writes one of the six ints of `[0x451080, 0x451098)`. -/
theorem pipe_keepS : StateKeepsS 0x400699 := by
  intro h s w i u es inv sf sel ip step
  obtain ⟨k, lt, eq⟩ := SlotLoops.Pipe.s_word_at_src inv sf sel (.inr ip)
  have g : (gpr64 s 0).toNat = (s.regValue .rax).toNat := rfl
  have z : (0x0 : BitVec 64).toNat = 0 := rfl
  refine keep_regDispS W4005f0.write400699 inv sel (BitVec.eq_of_toNat_eq ip) step ?_ ?_
  · rw [g, z]; omega
  · rw [g, z]; omega

theorem mainStoreCasesS : ∀ pc ∈ SlotLoose.mainLoopPCs,
    pc ∈ SlotLoops.scrubPCs 0x400dca ∨ pc ∈ SlotLoops.scrubPCs 0x400edf ∨
      pc ∈ SlotLoops.scrubPCs 0x40100c ∨ pc ∈ SlotLoops.scrubPCs 0x4010ef ∨
      pc ∈ SlotLoops.constPCs ∨ pc = 0x400699 := by
  decide +kernel

/-- Copy of `SlotLoops.Pid1State.mainLoops_state` at the source: every store of `gate_main`'s body
scrubs, its session wipe and its pipe-array loop keeps the state byte. -/
theorem mainLoops_keepS (saved : PhaseR14SlotSrc) :
    ∀ pc ∈ SlotLoose.mainLoopPCs, StateKeepsS pc := by
  intro pc mem
  rcases mainStoreCasesS pc mem with m | m | m | m | m | rfl
  · exact scrub_stateS (SlotLoops.scrub_400dcaS saved) pc m
  · exact scrub_stateS (SlotLoops.scrub_400edfS saved) pc m
  · exact scrub_stateS (SlotLoops.scrub_40100cS saved) pc m
  · exact scrub_stateS (SlotLoops.scrub_4010efS saved) pc m
  · exact const_keepS saved pc m
  · exact pipe_keepS

/-! ### `gate_phase`'s loops and the library stores -/

/-- The decrypt-failure wipe writes inside `[0x4510c8, 0x5510d1)`, the zero loop inside
`[0x44e040, 0x451040)`, the pipe-close store inside `[0x451080, 0x451098)`. -/
theorem phase_keepS : ∀ pc ∈ PhaseLoops.phaseLoopPCs, StateKeepsS pc := by
  intro pc mem h s w i u es inv sf sel ip step
  rcases PhaseLoops.phaseLoopPCs_split pc mem with d | z | rfl
  · exact PhaseLoops.Decrypt.decrypt_withinS pc d inv sf sel ip step stateAddr (.inr (by decide))
  · exact PhaseLoops.Zero.zero_withinS pc z inv sf sel ip step stateAddr (.inr (by decide))
  · exact PhaseLoops.Pipe.pipe_withinS inv sf sel ip step stateAddr (.inr (by decide))

/-- The `rep` stores keep `RepClear`, which holds the state byte; the pipe store `0x400487` writes
inside `[0x451080, 0x451098)`. -/
theorem lib_keepS : ∀ pc ∈ LibStores.libStorePCs, StateKeepsS pc := by
  intro pc mem h s w i u es inv sf sel ip step
  simp only [LibStores.libStorePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6
    exact LibStores.rep_keepsS _ (by decide) inv sf sel ip step stateAddr
      ⟨by decide, by decide, .inr (by decide)⟩
  exact LibStores.cleanup_400487S inv sf sel ip step stateAddr (.inr (by decide))

/-- Copy of `State.cleanup_state` on `LibStores.rbp_body_src`: `movq $0,0x18(%rbp)` at `0x40042e`
writes `[0x451098, 0x4510a0)`, below the state byte. -/
theorem cleanup_keepS : StateKeepsS 0x40042e := by
  intro h s w i u es inv sf active at_ step
  have rb := LibStores.rbp_body_src inv sf active (by omega) (by omega)
  refine (W400400.write40042e inv active (BitVec.eq_of_toNat_eq at_) step).1 stateAddr ?_
  rintro ⟨j, jlt, e⟩
  have g : gpr64 s 5 = 0x451080 := rb
  rw [g] at e
  have e2 : ((0x451080 : BitVec 64) + 0x18 + BitVec.ofNat 64 j).toNat = 0x451098 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ((0x451080 : BitVec 64) + 0x18).toNat = 0x451098 := by decide
    rw [this]
    omega
  rw [e2] at e
  unfold stateAddr at e
  omega

/-- Copy of `State.laneClear_keep` with `rbx = 0x44e040` from the reap-error row
(`Session.rbx_err_src`, as `Session.fd_4039a1S`): `movq $0, 0x3058(%rbx)` at `0x4039a1` writes the
child slot `[0x451098, 0x4510a0)`, below the state byte. -/
theorem laneClear_keepS : StateKeepsS 0x4039a1 := by
  intro h s w i u es inv sf active at_ step
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    Session.rbx_err_src inv sf (here_of active)
      ⟨⟨0x40398d, 0x4039a1, []⟩, by simp [Session.errRow, Session.errLive],
        by show 0x40398d ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x4039a1; omega,
        List.nil_prefix⟩
  have g0 : gpr64 s 3 = 0x44e040 := rb
  have g : (gpr64 s 3).toNat = 0x44e040 := by rw [g0]; rfl
  have d : (0x3058 : BitVec 64).toNat = 0x3058 := rfl
  refine keep_regDispS W4011a0P10.write4039a1 inv active (BitVec.eq_of_toNat_eq at_) step ?_ ?_
  · rw [g, d]; omega
  · rw [g, d]; omega

/-! ### The groups -/

set_option maxRecDepth 100000 in
theorem loose_groupsS : slotLoosePCs.all (fun pc => writerPCs.contains pc ||
    stateRbxPCsS.contains pc || SlotLoose.wipeStorePCs.contains pc ||
    SlotLoose.mainLoopPCs.contains pc || PhaseLoops.phaseLoopPCs.contains pc ||
    LibStores.libStorePCs.contains pc) = true := by
  decide +kernel

/-- Every loose store other than a writer keeps the state byte, at a state with source facts
(a copy of `State.stateLoose_of`). -/
theorem stateLoose_ofS (spill : SlotCalls.OutputSpill) :
    ∀ pc, pc ∈ slotLoosePCs ∨ pc ∈ stateExtraPCsS → pc ∉ writerPCs → StateKeepsS pc := by
  intro pc mem nw
  rcases mem with mem | mem
  · have g := List.all_eq_true.mp loose_groupsS pc mem
    simp only [Bool.or_eq_true, List.contains_iff_mem] at g
    rcases g with ((((wr | r) | w) | m) | p) | l
    · exact (nw wr).elim
    · exact @stateRbx_keepS pc r
    · exact @wipe_keepS pc w
    · exact @mainLoops_keepS (SaveCalls.phaseR14Slot_src spill) pc m
    · exact @phase_keepS pc p
    · exact @lib_keepS pc l
  · simp only [stateExtraPCsS, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact @cleanup_keepS
    · exact @laneClear_keepS

/-! ## The crypto outputs -/

private theorem gateInstruction_in_gateS {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

set_option maxHeartbeats 1600000 in
/-- Copy of `State.stateCryptoApart_of` on the output registers at the CALL (`CallOutputRegsAt`,
as `Sub.Kept.crypto_output_apart_at`): the crypto outputs miss the state byte. -/
theorem stateCryptoApartS {h w im e ret} (inv : Invariant installed h e.before w)
    (regs : CallOutputRegsAt e.before) (call : CryptoCall im e ret) :
    ∀ a, a = stateAddr → ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro a addr out
  have addr' : a = 0x5510e0 := addr
  clear addr
  obtain ⟨s, d, u, es⟩ := e
  obtain ⟨i, dec, ordinary⟩ := call.run
  dsimp only at dec ordinary
  subst dec
  have ev : es = [] := call.events
  subst ev
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have active : Control.selected s := cryptoCall_selected call
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have mem := call.call
  dsimp only at mem img out
  have bounds := List.all_eq_true.mp crypto_sites_gate _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  by_cases scalar : s.RIP = 0x401547
  · have p1 : s.RIP.toNat = 0x401547 := by rw [scalar]; rfl
    have t1 : u.RIP.toNat = 0x1019f0 := by rw [p1] at mem; omega
    rw [t1] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
    subst img
    have frame := CallSetup.scalar_frame inv.endpoint.refined.machine call scalar
    change reg u .rcx ≤ a ∧ a < reg u .rcx + reg u .r8 at out
    rw [frame.output, frame.capacity] at out
    omega
  · have gate := gateInstruction_in_gateS inv.endpoint.refined.machine active bounds.1 bounds.2
    have R := regs active gate scalar step im ret call
    unfold Sub.Pid1Stack.ClaimsJCopy.RegsAt at R
    dsimp only at R
    rcases mem with ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩
    all_goals
      rw [p1] at R
      rw [t1] at img
      simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
      subst img
    all_goals first
      | exact absurd (BitVec.toNat_inj.mp (by rw [p1]; rfl)) scalar
      | skip
    all_goals
      obtain ⟨hp, hl⟩ := R _ _ _ _ rfl
      simp only [CryptoImage.output, CryptoBridge.inRange, t1] at out
      simp only [pR .rcx (by decide), pR .r8 (by decide), pR .r9 (by decide)] at out
      try simp at out
      first
        | (have hl' := hl _ rfl; omega)
        | omega

end ProvableZdr.Gate.Proof.Pid1Entries.State.StepSrc

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open Sub.Kept StepSrc

/-! ## The step -/

/-- **StateStepS** from the output spill word: `State.stateStep_of_spill_all` with the source
facts at the step's source. -/
theorem stateStepS_of_spill (spill : Sub.Kept.SlotCalls.OutputSpill) : State.StateStepS := by
  intro h s w d u es inv src step notWriter
  have parts : Sub.Kept.Parts h s := parts_of_src src
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before :=
    past_of_src src
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    have nw := notWriter i rfl active
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · have reached := Census.gate_reached_of_gateInstruction gate
      by_cases isLoose : s.RIP.toNat ∈ slotLoosePCs ∨ s.RIP.toNat ∈ stateExtraPCsS
      · exact stateLoose_ofS spill _ isLoose nw inv src active rfl step
      · refine own_bytes_of_ok (r := stateRowS) inv parts past active reached
          (fun wk row => ?_) step stateAddr stateRowS_Q
        have ok := List.all_eq_true.mp stateS_writes_ok _ row
        simp only [stateStoreOKS, Bool.or_eq_true, List.contains_iff_mem] at ok
        rcases ok with ((wr | lp) | ex) | ok
        · exact absurd wr nw
        · exact absurd (.inl lp) isLoose
        · exact absurd (.inr ex) isLoose
        · exact ok
    · obtain ⟨pre, e, suffix, im, ret, split, call, _, bytesK, _⟩ :=
        crypto_step inv liveC active step
      have hget : h[pre.length]? = some e := by rw [split]; simp
      obtain ⟨_, invPre⟩ := inv.prefix pre.length e hget
      rw [split, List.take_left] at invPre
      have partsPre : Sub.Kept.Parts pre e.before := past split
      have selE : Control.selected e.before := by
        obtain ⟨_, _, ordE⟩ := call.run
        obtain ⟨refE, _, _⟩ := ordE
        exact ⟨refE.selected, by rw [TaskAt.lookup refE.toTaskAt]; exact refE.user⟩
      have below := List.all_eq_true.mp crypto_rsp_below _ call.call
      dsimp only at below
      split at below
      · rename_i lo hi range
        have rspE := (partsPre.frames.2.1.visible _ (Control.activeContext selE.1 selE.2)).1
          lo hi range
        have r2 : (e.before.regValue .rsp).toNat ≤ hi := rspE.2
        have stk := call.stack
        have hb : hi ≤ 0x44e001 := of_decide_eq_true below
        have above : (e.after.regValue .rsp).toNat ≤ stateAddr := by
          show _ ≤ 0x5510e0
          omega
        exact bytesK stateAddr (by decide) (by decide) above
          (stateCryptoApartS invPre (callOutputRegs_of_src invPre (src_prefix src split)) call
            stateAddr rfl)
      · cases below
  · have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i hd sel => own ⟨i, hd, sel⟩
    have issue : CallsCarrier.IssueBounds (fun a => a = stateAddr) :=
      fun inv src on site step =>
        Calls.stateBounds_at_issue ⟨SlotCalls.ioctlRbx_src, spill⟩ inv src on site step
    exact peer_step_bytes (Q := fun a => a = stateAddr)
      (fun _ q => by subst q; exact ⟨by decide, by decide⟩) inv parts step notOwn
      (fun call => CallsCarrier.pendingCall_q issue inv src call)
      (fun _ _ _ found phase => CallsCarrier.blocked_q issue inv src found phase)
      stateAddr rfl

end ProvableZdr.Gate.Proof.Pid1Entries.State

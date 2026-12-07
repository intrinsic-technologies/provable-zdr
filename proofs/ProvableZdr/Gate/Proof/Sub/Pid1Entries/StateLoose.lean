import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseAll
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateDefs

/-! # Loose stores of the state-byte census that miss `0x5510e0`

The state byte `0x5510e0` lies in the SESSION block, like the child slot, so the stores
the provenance table bounds only by the whole block are loose for it too. The groups
(`Sub/Kept/SlotLooseAll.lean`) conclude for the child slot; their register facts bound the stores
away from the state byte as well:
* `stateRbxPCs`: `gate_phase`'s stores `k(%rbx)` with `rbx = 0x44e040` (`Session.rbx_at`), other
  than the two writers (one kernel check per PC, `stateRbxOK`);
* the exit wipe: `rax + k < 0x5510dc` (`SlotLoose.tailLow`, `SlotLoose.wordLow`);
* the session wipe: `0x5510e1 ≤ rax` (`SlotLoops.sess_at`);
* the pipe-array store at `0x400699`: `rax ≤ 0x451094` (`SlotLoops.Pipe.s_at`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Census.Prov WriteCensus Sub.Kept
open Pid1Entries.Phase (ctxOf here_of)

/-- PID 1's selected step at `pc` keeps the state byte. -/
def StateKeeps (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    Control.gateByte u stateAddr = Control.gateByte s stateAddr

/-- A `regDisp` store of the write census whose bytes miss the state byte keeps it. -/
theorem keep_regDisp {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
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

/-! ## Stores through the session pointer -/

/-- `SlotLoose.rbxStorePCs` without the writers `0x402d77` and `0x4032bb`. -/
def stateRbxPCs : List Nat :=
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

/-- Copy of `SlotLoose.rbxStoreOK` for the state byte. -/
def stateRbxOK (pc : Nat) : Bool :=
  ReleasePC.reached pc && Session.rbxLive.any (fun p => p.chain.isEmpty && p.has pc) &&
    All.allEntries.all fun row => row.1.toNat != pc ||
      match row.2 with
      | .none => true
      | .regDisp reg disp w =>
          decide (reg = 3) && decide (0x44e040 + disp.toNat + w < 2 ^ 64) &&
            decide (0x44e040 + disp.toNat + w ≤ 0x5510e0 ∨ 0x5510e0 < 0x44e040 + disp.toNat)
      | _ => false

set_option maxRecDepth 100000 in
theorem stateRbx_ok : stateRbxPCs.all stateRbxOK = true := by decide +kernel

/-- Copy of `SlotLoose.rbxStoreOK_keeps` for the state byte. -/
theorem stateRbxOK_keeps {pc : Nat} (ok : stateRbxOK pc = true) : StateKeeps pc := by
  intro h s w i u es inv _ _ active at_ step
  unfold stateRbxOK at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨reach, span⟩, entries⟩ := ok
  obtain ⟨p, pmem, pok⟩ := List.any_eq_true.mp span
  rw [Bool.and_eq_true, List.isEmpty_iff, Span.has_iff] at pok
  obtain ⟨nil, lo, hi⟩ := pok
  subst at_
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    Session.rbx_at _ (Nat.le_refl _) inv (ctxOf s) (here_of active)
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

theorem stateRbx_keep : ∀ pc ∈ stateRbxPCs, StateKeeps pc := fun pc mem =>
  stateRbxOK_keeps (List.all_eq_true.mp stateRbx_ok pc mem)

/-! ## The exit wipe -/

/-- Copy of `SlotLoose.wipe_store` for the state byte. -/
theorem wipe_state {a k : BitVec 64} (spec : WriteSpec a (.regDisp 0 k 1))
    (sh : Pid1Entries.Wipe.RegShape) (kn : Nat)
    (low : ∀ v, Pid1Entries.Wipe.RegFact sh v → 0x4510c0 ≤ v.a ∧ v.a + kn < 0x5510dc)
    (look : Pid1Entries.Wipe.postTable.lookup a.toNat = some (.reg sh) := by decide)
    (kv : k.toNat = kn := by rfl) : StateKeeps a.toNat := by
  intro h s w i u es inv _ _ active pc step
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have c : Pid1Entries.Wipe.Clause Pid1Entries.Wipe.postTable a.toNat (ctxOf s) := by
    rw [← pc]
    exact SlotLoose.wipe_walk inv (ctxOf s) (Control.activeContext active.1 active.2)
  have fact : Pid1Entries.Wipe.RegFact sh (Pid1Entries.Wipe.vals (ctxOf s)) :=
    Pid1Entries.Wipe.source look c
  have bnd := low _ fact
  refine (spec inv active at_ step).1 stateAddr ?_
  rintro ⟨j, jlt, eq⟩
  obtain rfl : j = 0 := by omega
  have g : (gpr64 s 0).toNat = Pid1Entries.Tail.rv (ctxOf s) .rax := rfl
  have z : (BitVec.ofNat 64 0 : BitVec 64).toNat = 0 := rfl
  simp only [Pid1Entries.Wipe.vals] at bnd
  have addrEq : (gpr64 s 0 + k + BitVec.ofNat 64 0).toNat =
      Pid1Entries.Tail.rv (ctxOf s) .rax + kn := by
    rw [BitVec.toNat_add, BitVec.toNat_add, kv, g, z, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [addrEq] at eq
  have sa : stateAddr = 0x5510e0 := rfl
  omega

theorem wipe_keep : ∀ pc ∈ SlotLoose.wipeStorePCs, StateKeeps pc := by
  intro pc mem
  simp only [SlotLoose.wipeStorePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wipe_state W4011a0P00.write4013c0 .tail 0 SlotLoose.tailLow
  · exact wipe_state W4011a0P00.write4013d0 .word 0 (SlotLoose.wordLow 0 (by decide))
  · exact wipe_state W4011a0P00.write4013d3 .word 1 (SlotLoose.wordLow 1 (by decide))
  · exact wipe_state W4011a0P00.write4013d7 .word 2 (SlotLoose.wordLow 2 (by decide))
  · exact wipe_state W4011a0P00.write4013db .word 3 (SlotLoose.wordLow 3 (by decide))
  · exact wipe_state W4011a0P00.write4013df .word 4 (SlotLoose.wordLow 4 (by decide))
  · exact wipe_state W4011a0P00.write4013e3 .word 5 (SlotLoose.wordLow 5 (by decide))
  · exact wipe_state W4011a0P00.write4013e7 .word 6 (SlotLoose.wordLow 6 (by decide))
  · exact wipe_state W4011a0P00.write4013eb .word 7 (SlotLoose.wordLow 7 (by decide))

/-! ## The session wipe and the pipe-array store -/

theorem storeK {pc k : Nat} (apart : PhaseSaveApart) (hk : k ≤ 18) (mem : pc ∈ SlotLoops.constPCs)
    (spec : WriteSpec (BitVec.ofNat 64 pc) (.regDisp 0 (BitVec.ofNat 64 k) 1)) : StateKeeps pc := by
  intro h s w i u es inv _ _ sel ip step
  obtain ⟨lo, hi⟩ := SlotLoops.sess_at apart inv sel (ip ▸ mem)
  have small : pc < 2 ^ 64 := by
    simp only [SlotLoops.constPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
    omega
  have g : (gpr64 s 0).toNat = (s.regValue .rax).toNat := rfl
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine keep_regDisp spec inv sel (SlotLoops.ripOf ip small) step ?_ ?_
  · rw [g, kk]; omega
  · rw [g, kk]; omega

theorem const_keep (apart : PhaseSaveApart) : ∀ pc ∈ SlotLoops.constPCs, StateKeeps pc := by
  intro pc mem
  have m := mem
  simp only [SlotLoops.constPCs, List.mem_cons, List.mem_nil_iff, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @storeK _ 0 apart (by omega) mem W400980P2.write401091
  · exact @storeK _ 1 apart (by omega) mem W400980P2.write401094
  · exact @storeK _ 2 apart (by omega) mem W400980P2.write401098
  · exact @storeK _ 3 apart (by omega) mem W400980P2.write40109c
  · exact @storeK _ 4 apart (by omega) mem W400980P2.write4010a0
  · exact @storeK _ 5 apart (by omega) mem W400980P2.write4010a4
  · exact @storeK _ 6 apart (by omega) mem W400980P2.write4010a8
  · exact @storeK _ 7 apart (by omega) mem W400980P2.write4010ac
  · exact @storeK _ 8 apart (by omega) mem W400980P2.write4010b0
  · exact @storeK _ 9 apart (by omega) mem W400980P2.write4010b4
  · exact @storeK _ 10 apart (by omega) mem W400980P2.write4010b8
  · exact @storeK _ 11 apart (by omega) mem W400980P2.write4010bc
  · exact @storeK _ 12 apart (by omega) mem W400980P2.write4010c0
  · exact @storeK _ 13 apart (by omega) mem W400980P2.write4010c4
  · exact @storeK _ 14 apart (by omega) mem W400980P2.write4010c8
  · exact @storeK _ 15 apart (by omega) mem W400980P2.write4010cc
  · exact @storeK _ 16 apart (by omega) mem W400980P2.write4010d0
  · exact @storeK _ 17 apart (by omega) mem W400980P2.write4010d4
  · exact @storeK _ 18 apart (by omega) mem W400980P2.write4010d8

/-- `movl $-1, (%rax)` at `0x400699` keeps the state byte. -/
theorem pipe_keep : StateKeeps 0x400699 := by
  intro h s w i u es inv _ _ sel ip step
  obtain ⟨lo, hi⟩ := SlotLoops.Pipe.s_at inv sel ip
  have g : (gpr64 s 0).toNat = (s.regValue .rax).toNat := rfl
  have z : (0x0 : BitVec 64).toNat = 0 := rfl
  refine keep_regDisp W4005f0.write400699 inv sel (BitVec.eq_of_toNat_eq ip) step ?_ ?_
  · rw [g, z]; omega
  · rw [g, z]; omega

end ProvableZdr.Gate.Proof.Pid1Entries.State

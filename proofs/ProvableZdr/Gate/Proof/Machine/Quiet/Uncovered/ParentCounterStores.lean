import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentChunkStores
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsDecryptTightSrc

/-! # The stores that keep the SESSION reply counter

Copy of the chunk index's store checks (`ParentChunkWipe`, `ParentChunkBody`, `ParentChunkStores`,
`ParentChunkGate`) for the counter `[0x5510d0, 0x5510d8)`, the eight bytes below the chunk index.
The differences:
* the exit wipe and the request-body scrubs end at or below `0x5510d0` (`Chunk.wordLow`, `cb_atS`);
* the decrypt-failure wipe is checked by its tight copy (`PhaseLoops.DecryptTightS`, below
  `0x5510d0`), the original's bound `0x5510d1` reaching the counter's low byte;
* the chunk index's store `0x403216` is a session store here, and the exempt store is the REP
  arm's counter store `0x400fa2`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Counter

/-- The SESSION reply counter's bytes. -/
def CounterByte (a : Nat) : Prop := 0x5510d0 ≤ a ∧ a < 0x5510d8

section Wipe
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Census.Prov WriteCensus Sub.Kept Sub.Kept.SlotLoose

/-- Copy of `Chunk.wipe_store_frame`: the post-phase wipe runs below the counter. -/
theorem wipe_store_frame {a k : BitVec 64} (spec : WriteSpec a (.regDisp 0 k 1))
    (sh : Pid1Entries.Wipe.RegShape) (kn : Nat)
    (low : ∀ v, Pid1Entries.Wipe.RegFact sh v → 0x4510c0 ≤ v.a ∧ v.a + kn < 0x5510d0)
    (look : Pid1Entries.Wipe.postTable.lookup a.toNat = some (.reg sh) := by decide)
    (kv : k.toNat = kn := by rfl) : LibStores.StoreKeepsQS CounterByte a.toNat := by
  intro h s w i u es inv src active pc step x outside
  have walk := Pid1Entries.Wipe.postInvS inv src
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have c : Pid1Entries.Wipe.Clause Pid1Entries.Wipe.postTable a.toNat (ThreadContext.capture s) := by
    rw [← pc]
    exact walk (ThreadContext.capture s) (Control.activeContext active.1 active.2)
  have fact : Pid1Entries.Wipe.RegFact sh (Pid1Entries.Wipe.vals (ThreadContext.capture s)) :=
    Pid1Entries.Wipe.source look c
  have bnd := low _ fact
  refine (spec inv active at_ step).1 x ?_
  rintro ⟨j, jlt, eq⟩
  obtain rfl : j = 0 := by omega
  have g : (gpr64 s 0).toNat = Pid1Entries.Tail.rv (ThreadContext.capture s) .rax := rfl
  have z : (BitVec.ofNat 64 0 : BitVec 64).toNat = 0 := rfl
  simp only [Pid1Entries.Wipe.vals] at bnd
  have addrEq : (gpr64 s 0 + k + BitVec.ofNat 64 0).toNat =
      Pid1Entries.Tail.rv (ThreadContext.capture s) .rax + kn := by
    rw [BitVec.toNat_add, BitVec.toNat_add, kv, g, z, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [addrEq] at eq
  unfold CounterByte at *
  omega

theorem wipe_stores_frame : ∀ pc ∈ wipeStorePCs, LibStores.StoreKeepsQS CounterByte pc := by
  intro pc mem
  simp only [wipeStorePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wipe_store_frame W4011a0P00.write4013c0 .tail 0 Chunk.tailLow
  · exact wipe_store_frame W4011a0P00.write4013d0 .word 0 (Chunk.wordLow 0 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013d3 .word 1 (Chunk.wordLow 1 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013d7 .word 2 (Chunk.wordLow 2 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013db .word 3 (Chunk.wordLow 3 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013df .word 4 (Chunk.wordLow 4 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013e3 .word 5 (Chunk.wordLow 5 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013e7 .word 6 (Chunk.wordLow 6 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013eb .word 7 (Chunk.wordLow 7 (by decide))

end Wipe

section Body
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup
open X86.Syntax (Reg)
open Sub.Kept Sub.Kept.SlotLoops

/-- Copy of `Chunk.below`: a `regDisp` store ending at or below `0x5510d0` keeps the counter. -/
theorem below {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (bound : (WriteCensus.gpr64 s reg).toNat + disp.toNat + wd ≤ 0x5510d0) :
    ∀ a, CounterByte a → Control.gateByte u a = Control.gateByte s a := by
  intro a ha
  apply (spec inv sel ip step).1 a
  rintro ⟨j, hj, rfl⟩
  have base : (WriteCensus.gpr64 s reg + disp).toNat =
      (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  unfold CounterByte at ha
  rw [add_toNat_of_lt (by rw [base]; omega), base] at ha
  omega

private theorem body_word {b : Nat} {rP rC : Reg} (F : ScrubS b rP rC)
    {pc k : Nat} (hk : k < 8) (lo : b + 40 ≤ pc) (hi : pc ≤ b + 67)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1))
    {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP.toNat = pc) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, CounterByte a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨_, room, _⟩ := c_atS F inv sf sel (by omega) (by omega)
  have cap := cb_atS F inv sf sel (by omega) (by omega)
  apply below spec inv sel (ripOf ip (by have := F.small; omega)) step
  rw [gpr_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Copy of `Chunk.body_stores_frame`: all stores of a request-body scrub precede the counter. -/
theorem body_stores_frame {b : Nat} {rP rC : Reg} (F : ScrubS b rP rC) :
    ∀ pc ∈ scrubPCs b, LibStores.StoreKeepsQS CounterByte pc := by
  intro pc mem h s w i u es inv sf sel ip step
  simp only [scrubPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, ptr, count, room⟩ := a_atS F inv sf sel ip
    apply below F.w16 inv sel (ripOf ip (by have := F.small; omega)) step
    rw [gpr_eq]
    change (s.regValue rP).toNat + 0 + 1 ≤ 0x5510d0
    omega
  · exact body_word F (k := 0) (by omega) (by omega) (by omega) F.w40 inv sf sel ip step
  · exact body_word F (k := 1) (by omega) (by omega) (by omega) F.w43 inv sf sel ip step
  · exact body_word F (k := 2) (by omega) (by omega) (by omega) F.w47 inv sf sel ip step
  · exact body_word F (k := 3) (by omega) (by omega) (by omega) F.w51 inv sf sel ip step
  · exact body_word F (k := 4) (by omega) (by omega) (by omega) F.w55 inv sf sel ip step
  · exact body_word F (k := 5) (by omega) (by omega) (by omega) F.w59 inv sf sel ip step
  · exact body_word F (k := 6) (by omega) (by omega) (by omega) F.w63 inv sf sel ip step
  · exact body_word F (k := 7) (by omega) (by omega) (by omega) F.w67 inv sf sel ip step

end Body

section Stores
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census WriteCensus
open Sub.Kept Sub.Kept.SlotLoops

private def sessionStores := SlotLoose.rbxStorePCs

set_option maxRecDepth 100000 in
private theorem session_clear : sessionStores.all (rbxClearIn 0x5510d0 0x5510d8) = true := by decide +kernel

private theorem main_frame (pc : Nat) (m : pc ∈ SlotLoose.mainLoopPCs) :
    LibStores.StoreKeepsQS CounterByte pc := by
  have cases : ∀ p ∈ SlotLoose.mainLoopPCs, p ∈ scrubPCs 0x400dca ∨ p ∈ scrubPCs 0x400edf ∨
      p ∈ scrubPCs 0x40100c ∨ p ∈ scrubPCs 0x4010ef ∨ p ∈ constPCs ∨ p = 0x400699 := by decide +kernel
  have saved : PhaseR14SlotSrc := SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill
  rcases cases pc m with p | p | p | p | p | rfl
  · exact @body_stores_frame _ _ _ (scrub_400dcaS saved) pc p
  · exact @body_stores_frame _ _ _ (scrub_400edfS saved) pc p
  · exact @body_stores_frame _ _ _ (scrub_40100cS saved) pc p
  · exact @body_stores_frame _ _ _ (scrub_4010efS saved) pc p
  · intro h s w i u es inv src sel ip step a addr
    exact const_stores_frame pc p inv (Pid1Entries.Scrub.inv_ofS (scrubLength_src saved) inv src)
      sel ip step a (by unfold CounterByte at addr; omega)
  · intro h s w i u es inv src sel ip step
    obtain ⟨k, lt, eq⟩ := Pipe.s_word_at_src inv src sel (.inr ip)
    apply below W4005f0.write400699 inv sel (BitVec.eq_of_toNat_eq ip) step
    change (s.regValue .rax).toNat + 0 + 4 ≤ 0x5510d0
    omega

def checkedPCs := sessionStores ++ PhaseLoops.phaseLoopPCs ++ SlotLoose.wipeStorePCs ++
  LibStores.repStorePCs ++ SlotLoose.mainLoopPCs ++ [0x40042e,0x400487,0x4039a1]

theorem checked_stores (pc : Nat) (mem : pc ∈ checkedPCs) : LibStores.StoreKeepsQS CounterByte pc := by
  simp only [checkedPCs,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with ((((s | p) | w) | l) | m) | rfl | rfl | rfl
  · exact rbxClearIn_keeps (List.all_eq_true.mp session_clear _ s)
  · intro h s w i u es inv src sel ip run a q
    rcases PhaseLoops.phaseLoopPCs_split pc p with d | z | rfl
    · exact PhaseLoops.DecryptTightS.decrypt_withinS pc d inv src sel ip run a
        (.inr (by unfold CounterByte at q; omega))
    · exact PhaseLoops.Zero.zero_withinS pc z inv src sel ip run a (.inr (by unfold CounterByte at q; omega))
    · exact PhaseLoops.Pipe.pipe_withinS inv src sel ip run a (.inr (by unfold CounterByte at q; omega))
  · exact @wipe_stores_frame pc w
  · intro h s w i u es inv src sel ip run a q
    exact LibStores.rep_keepsS pc l inv src sel ip run a (by unfold LibStores.RepClear CounterByte at *; omega)
  · exact @main_frame pc m
  · intro h s w i u es inv src sel ip step
    have rb : gpr64 s 5 = 0x451080 := LibStores.rbp_body_src inv src sel (by omega) (by omega)
    apply below W400400.write40042e inv sel (BitVec.eq_of_toNat_eq ip) step
    rw [rb]; decide
  · intro h s w i u es inv src sel ip step a q
    exact LibStores.cleanup_400487S inv src sel ip step a (.inr (by unfold CounterByte at q; omega))
  · intro h s w i u es inv src sel ip step
    have rb : gpr64 s 3 = 0x44e040 :=
      Session.rbx_err_src inv src (PhaseSrc.here_of sel)
        ⟨⟨0x40398d,0x4039a1,[]⟩,by decide,by show 0x40398d ≤ s.RIP.toNat; omega,
          by show s.RIP.toNat ≤ 0x4039a1; omega,List.nil_prefix⟩
    apply below W4011a0P10.write4039a1 inv sel (BitVec.eq_of_toNat_eq ip) step
    rw [rb]; decide

end Stores

section Gate
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept WriteCensus

private def counterRow : Row where
  anchors := []
  live := []
  bytes := [(0x5510d0,0x5510d8)]

private def storeOK (entry : BitVec 64 × WriteKind) : Bool :=
  writeOK counterRow entry.1.toNat entry.2 || entry.1 == 0x4000a7 ||
    entry.1 == 0x400fa2 || checkedPCs.contains entry.1.toNat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem census : All.allEntries.all storeOK = true := by decide +kernel

/-- Every measured gate instruction except the terminal scrub and the REP arm's counter store
keeps the eight bytes of the counter. -/
theorem gate_keeps {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) (scrub : s.RIP ≠ 0x4000a7)
    (inc : s.RIP ≠ 0x400fa2) (a : Nat) (addr : CounterByte a) :
    Control.gateByte u a = Control.gateByte s a := by
  by_cases known : s.RIP.toNat ∈ checkedPCs
  · exact checked_stores _ known inv src sel rfl step a addr
  apply own_bytes_of_ok (r := counterRow) inv (parts_of_src src) (past_of_src src) sel
    (Census.gate_reached_of_gateInstruction gate) _ step a ⟨_,List.mem_cons_self,addr⟩
  intro wk row
  have ok := List.all_eq_true.mp census _ row
  simpa only [storeOK,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem, scrub,inc,known,or_false] using ok

end Gate

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Counter

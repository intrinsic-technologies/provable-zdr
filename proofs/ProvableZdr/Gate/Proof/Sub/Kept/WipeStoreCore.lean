import ProvableZdr.Gate.Proof.Sub.Kept.FdLooseAllCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseWipe

/-! # The nine exit-wipe stores of gate_phase

At each tail or word store the post-call walk bounds the destination within the
receive buffer. The descriptor bytes and the child slot both lie outside this interval. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Census.Prov WriteCensus Sub.Kept

/-- An exit-wipe store preserves every byte outside its destination interval. -/
def WipeStoreFrame (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Pid1Entries.Wipe.Inv Pid1Entries.Wipe.postTable s →
    Control.selected s → s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ x, x < 0x4510c0 ∨ 0x5510dc ≤ x → Control.gateByte u x = Control.gateByte s x

theorem wipe_store_frame {a k : BitVec 64} (spec : WriteSpec a (.regDisp 0 k 1))
    (sh : Pid1Entries.Wipe.RegShape) (kn : Nat)
    (low : ∀ v, Pid1Entries.Wipe.RegFact sh v → 0x4510c0 ≤ v.a ∧ v.a + kn < 0x5510dc)
    (look : Pid1Entries.Wipe.postTable.lookup a.toNat = some (.reg sh) := by decide)
    (kv : k.toNat = kn := by rfl) : WipeStoreFrame a.toNat := by
  intro h s w i u es inv walk active pc step x outside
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
  omega

theorem tailLow : ∀ v, Pid1Entries.Wipe.RegFact .tail v → 0x4510c0 ≤ v.a ∧ v.a + 0 < 0x5510dc := by
  intro v fact
  obtain ⟨_, _, _, d1, sum, low⟩ := fact
  omega

theorem wordLow (kn : Nat) (le : kn ≤ 7) :
    ∀ v, Pid1Entries.Wipe.RegFact .word v → 0x4510c0 ≤ v.a ∧ v.a + kn < 0x5510dc := by
  intro v fact
  obtain ⟨rhi, ar, _, low⟩ := fact
  omega

theorem wipe_stores_frame : ∀ pc ∈ wipeStorePCs, WipeStoreFrame pc := by
  intro pc mem
  simp only [wipeStorePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wipe_store_frame W4011a0P00.write4013c0 .tail 0 tailLow
  · exact wipe_store_frame W4011a0P00.write4013d0 .word 0 (wordLow 0 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013d3 .word 1 (wordLow 1 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013d7 .word 2 (wordLow 2 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013db .word 3 (wordLow 3 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013df .word 4 (wordLow 4 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013e3 .word 5 (wordLow 5 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013e7 .word 6 (wordLow 6 (by decide))
  · exact wipe_store_frame W4011a0P00.write4013eb .word 7 (wordLow 7 (by decide))

theorem child_outside_wipe {x} (addr : Sub.MTruncate.ChildSlotAddress x) :
    x < 0x4510c0 ∨ 0x5510dc ≤ x := by unfold Sub.MTruncate.ChildSlotAddress at addr; omega

theorem fd_outside_wipe {x} (addr : BssFdAddress x) :
    x < 0x4510c0 ∨ 0x5510dc ≤ x := by unfold BssFdAddress at addr; omega

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose

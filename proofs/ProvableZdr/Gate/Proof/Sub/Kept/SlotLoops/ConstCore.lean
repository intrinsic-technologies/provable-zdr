import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubKeeps

/-! # The nineteen byte stores of the session wipe

The scrub walk bounds RAX. Each store writes between zero and eighteen bytes above
this address, which places the destination above the child slot and the descriptor bytes. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census

/-- The 19 stores of the session wipe. -/
def constPCs : List Nat :=
  [0x401091, 0x401094, 0x401098, 0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0,
   0x4010b4, 0x4010b8, 0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4,
   0x4010d8]

theorem sess_at_walk {s} (walk : Pid1Entries.Scrub.Inv s) (sel : Control.selected s)
    (mem : s.RIP.toNat ∈ constPCs) :
    0x5510e1 ≤ (s.regValue .rax).toNat ∧ (s.regValue .rax).toNat < 0x554722 := by
  have c := walk (Pid1Entries.Scrub.ctxOf s) (Control.activeContext sel.1 sel.2)
  have look : Pid1Entries.Scrub.shapeTable.lookup s.RIP.toNat = some (.reg .sess) := by
    simp only [constPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with e | e | e | e | e | e | e | e | e | e |
        e | e | e | e | e | e | e | e | e <;> rw [e] <;> decide
  have f : Pid1Entries.Scrub.RegFact .sess (s.regValue .rax).toNat (s.regValue .rcx).toNat
      (s.regValue .r14).toNat := Pid1Entries.Scrub.source look c
  exact ⟨f.1, f.2.1⟩


/-- Every byte below the session wipe retains its value on this store. -/
def ConstStoreFrame (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Pid1Entries.Scrub.Inv s → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ x, x < 0x5510e1 → Control.gateByte u x = Control.gateByte s x

theorem const_store_frame {pc k : Nat} (hk : k ≤ 18) (mem : pc ∈ constPCs)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp 0 (BitVec.ofNat 64 k) 1)) :
    ConstStoreFrame pc := by
  intro h s w i u es inv walk sel ip step x below
  obtain ⟨lo, hi⟩ := sess_at_walk walk sel (ip ▸ mem)
  have small : pc < 2 ^ 64 := by
    simp only [constPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
    omega
  have g : (WriteCensus.gpr64 s 0).toNat = (s.regValue .rax).toNat := rfl
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply (spec inv sel (ripOf ip small) step).1 x
  rintro ⟨j, hj, rfl⟩
  rw [BitVec.toNat_add, BitVec.toNat_add, kk, g, BitVec.toNat_ofNat] at below
  omega

theorem const_stores_frame : ∀ pc ∈ constPCs, ConstStoreFrame pc := by
  intro pc mem h s w i u es inv walk sel ip step
  have m := mem
  simp only [constPCs, List.mem_cons, List.mem_nil_iff, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact const_store_frame (k := 0) (by omega) mem WriteCensus.W400980P2.write401091 inv walk sel ip step
  · exact const_store_frame (k := 1) (by omega) mem WriteCensus.W400980P2.write401094 inv walk sel ip step
  · exact const_store_frame (k := 2) (by omega) mem WriteCensus.W400980P2.write401098 inv walk sel ip step
  · exact const_store_frame (k := 3) (by omega) mem WriteCensus.W400980P2.write40109c inv walk sel ip step
  · exact const_store_frame (k := 4) (by omega) mem WriteCensus.W400980P2.write4010a0 inv walk sel ip step
  · exact const_store_frame (k := 5) (by omega) mem WriteCensus.W400980P2.write4010a4 inv walk sel ip step
  · exact const_store_frame (k := 6) (by omega) mem WriteCensus.W400980P2.write4010a8 inv walk sel ip step
  · exact const_store_frame (k := 7) (by omega) mem WriteCensus.W400980P2.write4010ac inv walk sel ip step
  · exact const_store_frame (k := 8) (by omega) mem WriteCensus.W400980P2.write4010b0 inv walk sel ip step
  · exact const_store_frame (k := 9) (by omega) mem WriteCensus.W400980P2.write4010b4 inv walk sel ip step
  · exact const_store_frame (k := 10) (by omega) mem WriteCensus.W400980P2.write4010b8 inv walk sel ip step
  · exact const_store_frame (k := 11) (by omega) mem WriteCensus.W400980P2.write4010bc inv walk sel ip step
  · exact const_store_frame (k := 12) (by omega) mem WriteCensus.W400980P2.write4010c0 inv walk sel ip step
  · exact const_store_frame (k := 13) (by omega) mem WriteCensus.W400980P2.write4010c4 inv walk sel ip step
  · exact const_store_frame (k := 14) (by omega) mem WriteCensus.W400980P2.write4010c8 inv walk sel ip step
  · exact const_store_frame (k := 15) (by omega) mem WriteCensus.W400980P2.write4010cc inv walk sel ip step
  · exact const_store_frame (k := 16) (by omega) mem WriteCensus.W400980P2.write4010d0 inv walk sel ip step
  · exact const_store_frame (k := 17) (by omega) mem WriteCensus.W400980P2.write4010d4 inv walk sel ip step
  · exact const_store_frame (k := 18) (by omega) mem WriteCensus.W400980P2.write4010d8 inv walk sel ip step

theorem child_below_const {a} (addr : Sub.MTruncate.ChildSlotAddress a) : a < 0x5510e1 := by
  unfold Sub.MTruncate.ChildSlotAddress at addr
  omega

theorem fd_below_const {a} (addr : BssFdAddress a) : a < 0x5510e1 := by
  unfold BssFdAddress at addr
  omega

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops

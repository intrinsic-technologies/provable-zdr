import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentChunkWipe
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.FdScrubSrc

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup
open X86.Syntax (Reg)
open Sub.Kept Sub.Kept.SlotLoops

theorem below {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (bound : (WriteCensus.gpr64 s reg).toNat + disp.toNat + wd ≤ 0x5510d8) :
    ∀ a, IndexByte a → Control.gateByte u a = Control.gateByte s a := by
  intro a ha
  apply (spec inv sel ip step).1 a
  rintro ⟨j, hj, rfl⟩
  have base : (WriteCensus.gpr64 s reg + disp).toNat =
      (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  unfold IndexByte at ha
  rw [add_toNat_of_lt (by rw [base]; omega), base] at ha
  omega

private theorem body_word {b : Nat} {rP rC : Reg} (F : ScrubS b rP rC)
    {pc k : Nat} (hk : k < 8) (lo : b + 40 ≤ pc) (hi : pc ≤ b + 67)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1))
    {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP.toNat = pc) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, IndexByte a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨_, room, _⟩ := c_atS F inv sf sel (by omega) (by omega)
  have cap := cb_atS F inv sf sel (by omega) (by omega)
  apply below spec inv sel (ripOf ip (by have := F.small; omega)) step
  rw [gpr_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- All stores of a request-body scrub precede the chunk-index word. -/
theorem body_stores_frame {b : Nat} {rP rC : Reg} (F : ScrubS b rP rC) :
    ∀ pc ∈ scrubPCs b, LibStores.StoreKeepsQS IndexByte pc := by
  intro pc mem h s w i u es inv sf sel ip step
  simp only [scrubPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, ptr, count, room⟩ := a_atS F inv sf sel ip
    apply below F.w16 inv sel (ripOf ip (by have := F.small; omega)) step
    rw [gpr_eq]
    change (s.regValue rP).toNat + 0 + 1 ≤ 0x5510d8
    omega
  · exact body_word F (k := 0) (by omega) (by omega) (by omega) F.w40 inv sf sel ip step
  · exact body_word F (k := 1) (by omega) (by omega) (by omega) F.w43 inv sf sel ip step
  · exact body_word F (k := 2) (by omega) (by omega) (by omega) F.w47 inv sf sel ip step
  · exact body_word F (k := 3) (by omega) (by omega) (by omega) F.w51 inv sf sel ip step
  · exact body_word F (k := 4) (by omega) (by omega) (by omega) F.w55 inv sf sel ip step
  · exact body_word F (k := 5) (by omega) (by omega) (by omega) F.w59 inv sf sel ip step
  · exact body_word F (k := 6) (by omega) (by omega) (by omega) F.w63 inv sf sel ip step
  · exact body_word F (k := 7) (by omega) (by omega) (by omega) F.w67 inv sf sel ip step

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk

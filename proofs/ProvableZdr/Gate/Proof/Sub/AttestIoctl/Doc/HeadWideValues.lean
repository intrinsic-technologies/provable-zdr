import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadValues

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_quiet)

private theorem low16_merge (v : BitVec 16) (x : BitVec 64) :
    (mergeGPR 16 v x).setWidth 16 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [mergeGPR, show (16 : Nat) ≠ 32 by decide, ite_false, BitVec.getLsbD_setWidth,
    hk, decide_true, Bool.true_and]
  rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp [hk]

variable {E : Env} {h : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (step : Engine.step P x (.run i) = .next y es)

include inv sel step

theorem s_f58 (src : HPos.f58.holds E x) : Next E .f5a x y i es := by
  obtain ⟨pc, com, after_, pos, room, di, word, ax, bytes⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f58 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f58 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405f58 inv.endpoint.refined.machine sel pc step rfl
  obtain ⟨body, _, r14, bx, hp, ai, _, _⟩ := after_
  have be := bswap32_fromBE (a := E.pos + 1) word room fun j hj =>
    UInt8.toNat_inj.mp ((bytes j hj).trans (E.byte_at _ (by omega)))
  have wr : y.regValue .rax = (bswapSpec ((x.regValue .rax).setWidth 32)).setWidth 64 := eff.writes
  have low : (x.regValue .rax).setWidth 32 = word := by rw [ax]; simp
  rw [low] at wr
  have val := longVal (j := 2) hp ai (by decide) room be (by have := (bswapSpec word).isLt; omega)
  refine ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    Body.of (ks _ (by decide)) ms body, (ks _ (by decide)).trans di, (ks _ (by decide)).trans r14,
    E.hd / 32, (bswapSpec word).toNat, E.pos + 5, (ks _ (by decide)).trans bx, ?_, PosAt.same ms pos, val⟩
  rw [BitVec.ofNat_toNat]
  exact wr

theorem s_f8b (src : HPos.f8b.holds E x) : Next E .f8e x y i es := by
  obtain ⟨pc, com, after_, pos, room, di, bytes⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f8b inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f8b inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405f8b inv.endpoint.refined.machine sel pc step rfl
  obtain ⟨body, _, r14, bx, hp, ai, _, _⟩ := after_
  have be := bswap64_fromBE (a := E.pos + 1) (x.regValue .rax) room fun j hj =>
    UInt8.toNat_inj.mp ((bytes j hj).trans (E.byte_at _ (by omega)))
  have wr : y.regValue .rax = bswapSpec (x.regValue .rax) := eff.writes
  have val := longVal (j := 3) hp ai (by decide) room be (by have := (bswapSpec (x.regValue .rax)).isLt; omega)
  refine ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    Body.of (ks _ (by decide)) ms body, (ks _ (by decide)).trans di, (ks _ (by decide)).trans r14,
    E.hd / 32, (bswapSpec (x.regValue .rax)).toNat, E.pos + 9, (ks _ (by decide)).trans bx, ?_, PosAt.same ms pos, val⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using wr

theorem s_fc4 (src : HPos.fc4.holds E x) : Next E .fc8 x y i es := by
  obtain ⟨pc, com, after_, pos, room, di, word, ax, b0, b1⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fc4 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fc4 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405fc4 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .rax = mergeGPR 16 (((x.regValue .rax).setWidth 16).rotateLeft 8)
      (x.regValue .rax) := eff.writes
  have low : (x.regValue .rax).setWidth 16 = word := by rw [ax]; simp
  refine ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    After.of ks (by decide) ms after_, PosAt.same ms pos, room, (ks _ (by decide)).trans di,
    word, ?_, b0, b1⟩
  rw [wr, low16_merge, low]

theorem s_fc8 (src : HPos.fc8.holds E x) : Next E .fcb x y i es := by
  obtain ⟨pc, com, after_, pos, room, di, word, ax, b0, b1⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fc8 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fc8 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405fc8 inv.endpoint.refined.machine sel pc step rfl
  obtain ⟨body, _, r14, bx, hp, ai, _, _⟩ := after_
  have be := rol16_fromBE (a := E.pos + 1) word room
    (UInt8.toNat_inj.mp (b0.trans (E.byte_at _ (by omega))))
    (UInt8.toNat_inj.mp (b1.trans (E.byte_at _ (by omega))))
  have wr : y.regValue .rax = (((x.regValue .rax).setWidth 16).setWidth 32).setWidth 64 := eff.writes
  rw [ax] at wr
  have val := longVal (j := 1) hp ai (by decide) room be (by have := (word.rotateLeft 8).isLt; omega)
  refine ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    Body.of (ks _ (by decide)) ms body, (ks _ (by decide)).trans di, (ks _ (by decide)).trans r14,
    E.hd / 32, (word.rotateLeft 8).toNat, E.pos + 3, (ks _ (by decide)).trans bx, ?_, PosAt.same ms pos, val⟩
  rw [BitVec.ofNat_toNat]
  exact wr.trans (by simp)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head

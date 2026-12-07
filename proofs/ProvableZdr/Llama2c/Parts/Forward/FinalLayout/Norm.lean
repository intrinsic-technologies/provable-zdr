import ProvableZdr.Llama2c.Parts.Forward.FinalLayout.Geometry

namespace ProvableZdr.Llama2c.Parts.Forward.FinalLayout
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward Llama2c.ChatLoop Llama2c.ChatLoop.HqFault
open HqFault.ChatZoneGeom (sp tr)
set_option maxRecDepth 24000

theorem norm {m t file wp ptr} (g : HqFault.ChatZoneGeom m t file wp ptr) {r : Regs}
    (hs : word r 4 = sp t) (ht : word r 7 = tr t) (hx : word r 14 = ptr .x)
    (dim : memLoad m (sp t+92) 32 = 4096) : RMSNorm.Final.Space r m := by
  have xne := g.checked_ne_zero .x rfl
  have xr := g.sRW .x xne
  have width := g.stackAdd_read (off := 92) (n := 4) (by decide) (by decide)
  have slot := g.stackAdd_read (off := 8) (n := 4) (by decide) (by decide)
  have ret := g.stackSub_read (d := 8) (n := 8) (by decide) (by decide)
  have high : (sp t + 92).toNat = (sp t).toNat + 92 := g.sp_add_toNat (off := 92) (by decide)
  have mid : (sp t + 8).toNat = (sp t).toNat + 8 := g.sp_add_toNat (off := 8) (by decide)
  have low : (sp t - 8).toNat = (sp t).toNat - 8 := g.sp_sub_toNat (d := 8) (by decide)
  have := g.sp_toNat
  have := g.top_low
  have sep₁ : NumDisjoint (sp t+8,4) (sp t-8,8) := Or.inr (by dsimp only; omega)
  have sep₂ : NumDisjoint (sp t+92,4) (sp t+8,4) := Or.inr (by dsimp only; omega)
  have sep₃ : NumDisjoint (sp t+92,4) (sp t-8,8) := Or.inr (by dsimp only; omega)
  have ro (p : BitVec 64) (h : 0x413000 ≤ p.toNat ∧ p.toNat+4 ≤ 0x415de8) :=
    g.rodata.access p 4 h.1 h.2
  have root : RMSNorm.Root.Space m (sp t) :=
    ⟨ro _ (by decide +kernel),slot,g.stackAdd_write (off := 8) (by decide) (by decide),
      ret,g.stackSub_write (d := 8) (by decide) (by decide),g.injective.apart slot.1 ret.1 sep₁,
      width,dim,by
        intro w hw
        simp only [RMSNorm.Root.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl | rfl
        · exact g.injective.apart width.1 slot.1 sep₂
        · exact g.injective.apart width.1 ret.1 sep₃⟩
  have weights : RMSNorm.Final.weights r m = file+1048832 := by
    unfold RMSNorm.Final.weights
    rw [ht, show tr t+120 = tr t+32+88 by bv_omega]
    exact g.wObj.rmsFinal
  have fit : Fits 1048832 16384 Spec.Llama2c.ckptLen := ⟨by decide,by decide⟩
  have addr : (file+1048832).toNat = file.toNat+1048832 :=
    toNat_add_ofNat g.fileRead.1 (by decide)
  have sub : Within (file+1048832,16384) (file,Spec.Llama2c.ckptLen) := by
    have h := fit.2
    unfold Within
    dsimp only
    rw [addr]
    omega
  constructor
  · rwa [hs]
  · exact ro _ (by decide +kernel)
  · exact ro _ (by decide +kernel)
  · rw [ht]; exact (⟨by decide,by decide⟩ : Fits 120 8 264).read g.model_read
  · rw [weights]; exact fit.read g.fileRead
  · rw [hx]; exact xr.1
  · rw [hx]; exact xr.2.1
  · rw [weights,hx]; exact numDisjoint_within_left_cg sub (g.sDisjFile .x xne).symm
  · rw [hs,hx]
    exact g.injective.apart width.1 xr.2.2 (numDisjoint_within_left_cg
      (g.stackAdd_within_window (off := 92) (n := 4) (by decide) (by decide)) (g.sDisjWin .x xne).symm)

end ProvableZdr.Llama2c.Parts.Forward.FinalLayout

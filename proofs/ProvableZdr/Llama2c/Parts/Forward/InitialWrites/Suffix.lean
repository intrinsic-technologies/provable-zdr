import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Geometry

namespace ProvableZdr.Llama2c.Parts.Forward.InitialWrites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute Compute.Forward Llama2c.ChatLoop HqFault LayerNorm Llama2c.Calls
open Projection (Outside)
set_option maxRecDepth 24000

theorem suffixOutside {m top file wptr sptr} (g : HqFault.ChatZoneGeom m top file wptr sptr)
    (nonzero : ∀ f, sptr f ≠ 0) {r : Regs} {i : Nat}
    (sp : word r 4 = ChatZoneGeom.sp top) (model : Scores.model r m = ChatZoneGeom.tr top)
    (x : word r 14 = sptr .x) :
    Apart m (Scores.model r m) 264 (word r 4) 280 ∧
    Outside (word r 4 + 112,8)
      (FFN.layerSuffix r (FFN.Incoming.reference r m i) i file
        (sptr .xq) (sptr .xs) (sptr .hq) (sptr .hs) ++ [(word r 4 + 176,8)]) := by
  have stack : Musl.Fmt.Region m (word r 4) 280 := sp ▸ g.stack_region (by decide)
  have rd : Readable m (Scores.model r m) 264 := model ▸ g.model_read
  have apart : Apart m (Scores.model r m) 264 (word r 4) 280 := by
    apply g.injective.apart rd.1 stack.read.1
    right
    have := g.tr_toNat; have := g.sp_toNat; have := g.top_low
    dsimp only; rw [model,sp]; omega
  refine ⟨apart,?_⟩
  let ref := FFN.Incoming.reference r m i
  have refs : FFN.Incoming.Refers r m ref i := FFN.Incoming.refers stack rd apart
  have base : Scores.model r ref = Scores.model r m := refs.model
  have xb : memLoad ref (Scores.model r ref + 144) 64 = sptr .xb := by
    rw [base]; apply (refs.fields 144 64 ⟨by decide, by decide⟩).trans; rw [model]; exact g.load_xb
  have hb : memLoad ref (Scores.model r ref + 160) 64 = sptr .hb := by
    rw [base]; apply (refs.fields 160 64 ⟨by decide, by decide⟩).trans; rw [model]; exact g.load_hb
  have hb2 : memLoad ref (Scores.model r ref + 168) 64 = sptr .hb2 := by
    rw [base]; apply (refs.fields 168 64 ⟨by decide, by decide⟩).trans; rw [model]; exact g.load_hb2
  let p := ChatZoneGeom.sp top
  have sub (a n : Nat) (ha : a ≤ 128) (hn : n ≤ a) :
      Outside (p+112,8) [(p-BitVec.ofNat 64 a,n)] := by
    apply outside_stackSlot_of_split g (nonzero .xq) (nonzero .xs) (by decide) (by decide)
    intro w hw; rcases List.mem_singleton.mp hw with rfl
    exact Or.inl (stackSubRange_disj g ha hn)
  have add (a n : Nat) (h : a+n ≤ 368) (sep : a+n ≤ 112 ∨ 120 ≤ a) :
      Outside (p+112,8) [(p+BitVec.ofNat 64 a,n)] := by
    apply outside_stackSlot_of_split g (nonzero .xq) (nonzero .xs) (by decide) (by decide)
    intro w hw; rcases List.mem_singleton.mp hw with rfl
    exact Or.inl (stackRange_disj g (by omega) h sep)
  have heap (f : ProvableZdr.Llama2c.RunState.Field) (n : Nat) (hn : n ≤ f.bytes) :
      Outside (p+112,8) [(sptr f,n)] := by
    intro w hw; rcases List.mem_singleton.mp hw with rfl
    have bound := (g.sRW f (nonzero f)).2.2
    refine ⟨by dsimp only; omega, ?_⟩
    exact Mallocng.NumDisjoint.within (g.stackAdd_within_window (by decide) (by decide))
      (show Mallocng.Within (sptr f,n) (sptr f,f.bytes) from ⟨Nat.le_refl _, Nat.add_le_add_left hn _⟩) (g.sDisjWin f (nonzero f)).symm
  change Outside (word r 4 + 112,8) (FFN.layerSuffix r ref i file _ _ _ _ ++ _)
  intro w hw
  have residual : memLoad ref (ChatZoneGeom.sp top + 264) 64 = sptr .x := by
    rw [← sp]; exact refs.residual.trans x
  simp only [FFN.layerSuffix,FFN.downSuffix,FFN.activatedSuffix,FFN.mat,FFN.downMatrix,
    FFN.normOutput,Projection.Matrix.writes,Projection.Matrix.bottom,Projection.Hidden.Site.outputField,
    Projection.Hidden.Site.kind,SwiGLU.activationWrites,FFN.downLayout,Quantization.Layout.writes,
    Quantization.Layout.bottom,Heads.Layer.callWrites,xb,hb,hb2,residual,sp,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [sp]
  change _ ∧ NumDisjoint (p+112,8) w
  have b128 : ChatZoneGeom.sp top - 8 - 120 = p - 128 := by dsimp [p]; bv_omega
  have b92 : ChatZoneGeom.sp top - 8 - 84 = p - 92 := by dsimp [p]; bv_omega
  have b12 : ChatZoneGeom.sp top - 8 - 4 = p - 12 := by dsimp [p]; bv_omega
  simp only [b128,b92,b12] at hw
  rcases hw with ((((rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl))|((rfl|rfl)|(rfl|rfl|rfl)))|((rfl|rfl|rfl)|rfl))|rfl
  all_goals first
    | exact add _ _ (by decide) (by decide) _ (List.mem_singleton_self _)
    | exact sub _ _ (by decide) (by decide) _ (List.mem_singleton_self _)
    | exact heap _ _ (by decide) _ (List.mem_singleton_self _)

end ProvableZdr.Llama2c.Parts.Forward.InitialWrites

import ProvableZdr.Llama2c.Parts.Forward.FinalLayout.Ranges
import ProvableZdr.Llama2c.Parts.Forward.FinalLayout.Norm

namespace ProvableZdr.Llama2c.Parts.Forward.FinalLayout
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward Llama2c.ChatLoop Llama2c.ChatLoop.HqFault
open HqFault.ChatZoneGeom (sp tr)
open Projection (Outside)
open Quantization
set_option maxRecDepth 24000

theorem finalInput {m t file wp ptr} (g : HqFault.ChatZoneGeom m t file wp ptr)
    (nn : ∀ f, ptr f ≠ 0) {r : Regs} {c : Call} {pos W}
    (shape : Run.Shape c pos 32 r m W)
    (cs : Entry.sp c = sp t) (ct : Entry.model c = tr t) (hx : word r 14 = ptr .x)
    (cover : ∀ {ws}, (∀ w ∈ ws, FinalWrite t ptr w) → Run.Contained ws W) :
    Run.FinalInput c r m ⟨file,ptr .xq,ptr .xs,ptr .hq,ptr .hs⟩ W := by
  have hs := shape.regs.sp.trans cs
  have ht := shape.regs.model.trans ct
  have dim : memLoad m (sp t+92) 32 = 4096 :=
    cs ▸ shape.memory.slots ⟨92,32,4096⟩ (by simp [Run.permanent])
  have model : Projection.Classifier.transformer r m = tr t :=
    (Run.modelAt shape.memory shape.regs.sp).trans ct
  have desc : Site.classifier.descriptor r m = tr t + 176 := by
    unfold Site.descriptor
    rw [shape.regs.sp]
    exact shape.memory.ptr.trans (congrArg (· + 176) ct)
  have lay : Site.classifier.layout r m (ptr .xq) (ptr .xs) =
      ⟨sp t,ptr .x,tr t+176,ptr .xq,ptr .xs,4096⟩ := by
    unfold Site.layout Site.input
    rw [hs,hx,desc]
    rfl
  have mat : classifierMatrix r m file (ptr .xq) (ptr .xs) =
      ⟨.classifier,0,file,ptr .xq,ptr .xs,tr t+176,wp (.descriptor .classifier),ptr .logits,sp t⟩ := by
    unfold classifierMatrix
    rw [hs,desc,model,g.load_logits]
    exact congrArg (fun p => Projection.Matrix.mk .classifier 0 file (ptr .xq) (ptr .xs)
      (tr t+176) p (ptr .logits) (sp t)) (g.load_weightTable .classifier)
  have q0 := g.quantizeSpaceXq (nn .xq) (nn .xs)
  have quant : Space Img.image.code Img.place_quantize m (Site.classifier.layout r m (ptr .xq) (ptr .xs)) := by
    rw [lay]
    exact { q0 with body := { q0.body with input := (g.sRW .x (nn .x)).1 } }
  have matrix : Projection.MemoryPre Img.image.code Img.place_matmul m
      (classifierMatrix r m file (ptr .xq) (ptr .xs)) := by
    rw [mat]
    simpa only [show wp (.descriptor .classifier) + 0 = wp (.descriptor .classifier) by bv_omega] using
      g.projectionMemoryPre .classifier .logits rfl rfl (nn .logits) (nn .xq) (nn .xs) (by decide)
  have setupWrites : ∀ w ∈ Site.classifier.setupWrites r, FinalWrite t ptr w := by
    intro w hw
    simp only [Site.setupWrites,Site.spills,List.nil_append,List.mem_singleton,hs] at hw
    subst w
    exact scratchSub g (d := 8) (by decide) (by decide)
  have clsWrites : ∀ w ∈ classifierWrites r m (ptr .xq) (ptr .xs), FinalWrite t ptr w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact setupWrites w h
    rw [lay] at h
    simp only [Layout.writes,Layout.bottom,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · rw [show sp t-8-84 = sp t-92 by bv_omega]
      exact scratchSub g (d := 92) (by decide) (by decide)
    · exact bufferWrite .xq (by decide)
    · exact bufferWrite .xs (by decide)
  have matWrites : ∀ w ∈ (classifierMatrix r m file (ptr .xq) (ptr .xs)).writes, FinalWrite t ptr w := by
    rw [mat]
    intro w hw
    simp only [Projection.Matrix.writes,Projection.Matrix.bottom,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact scratchSub g (d := 8) (by decide) (by decide)
    · rw [show sp t-8-120 = sp t-128 by bv_omega]
      exact scratchSub g (d := 128) (by decide) (by decide)
    · exact bufferWrite .logits (by decide)
  have normWrites : ∀ w ∈ RMSNorm.Final.writes (word r 4) (word r 14), FinalWrite t ptr w := by
    rw [hs,hx]
    intro w hw
    simp only [RMSNorm.Final.writes,RMSNorm.Root.writes,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact scratchAdd g (d := 8) (by decide)
    · exact scratchSub g (d := 8) (by decide) (by decide)
    · exact bufferWrite .x (by decide)
  have trSub : Within (tr t,248) (tr t,264) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 248 ≤ 264) _⟩
  have descSub : Within (tr t+176,16) (tr t,264) := by
    have h : (tr t+176).toNat = (tr t).toNat+176 := toNat_add_ofNat g.model_read.1 (by decide)
    unfold Within
    dsimp only
    omega
  have trOut {ws} (hw : ∀ w ∈ ws, FinalWrite t ptr w) : Outside (Projection.Classifier.transformer r m,248) ws :=
    model ▸ outside_within_left_cg trSub (outsideModel g nn hw)
  have descOut {ws} (hw : ∀ w ∈ ws, FinalWrite t ptr w) : Outside (Site.classifier.descriptor r m,16) ws :=
    desc ▸ outside_within_left_cg descSub (outsideModel g nn hw)
  have wtOut {ws} (hw : ∀ w ∈ ws, FinalWrite t ptr w) :
      Outside ((classifierMatrix r m file (ptr .xq) (ptr .xs)).weightDesc,16) ws := by
    rw [mat]; exact outsideWeight g nn hw
  refine ⟨norm g hs ht hx dim,?_,?_,?_⟩
  · refine ⟨⟨hs ▸ (g.stack_region (n := 276) (by decide)).read,?_,fun h => (h rfl).elim,fun h => by cases h⟩,
      quant,descOut setupWrites,?_,matrix,?_,?_,trOut clsWrites,?_,descOut clsWrites,wtOut clsWrites,?_,
      shape.regs.sp ▸ shape.memory.abi,?_,?_⟩
    · change memLoad m (word r 4+92) 32 = 4096; rwa [hs]
    · exact outsideGroup g nn setupWrites
    · rw [hs]; exact outsideSlot g nn clsWrites (off := 56) (by decide) (by decide)
    · rw [model]; exact g.model_read.sub trSub.1 trSub.2
    · rw [model]; exact g.config.2 20 32000 (by decide)
    · exact outsideGroup g nn clsWrites
    · rw [hs]; exact outsideSlot g nn clsWrites (off := 312) (by decide) (by decide)
    · rw [hs,mat]; exact numDisjoint_within_left_cg
        (g.stackAdd_within_window (off := 312) (n := 56) (by decide) (by decide)) (g.sDisjWin .logits (nn .logits)).symm
  · exact ⟨hs ▸ outsideSlot g nn normWrites (off := 56) (n := 64) (by decide) (by decide),
      hs ▸ outsideSlot g nn normWrites (off := 312) (n := 56) (by decide) (by decide),
      trOut normWrites,descOut normWrites,wtOut normWrites,outsideGroup g nn normWrites⟩
  · apply cover
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact normWrites w h
    rcases List.mem_append.mp h with h | h
    · exact clsWrites w h
    · exact matWrites w h

end ProvableZdr.Llama2c.Parts.Forward.FinalLayout

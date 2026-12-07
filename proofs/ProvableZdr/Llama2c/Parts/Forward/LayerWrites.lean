import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

open Compute Llama2c.Calls

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace LayerWrites

private def frameAddr (top : BitVec 64) (k : Nat) := top - 3848 + BitVec.ofNat 64 k

private theorem frameNat {m top} (win : Window m top 32712 56) {k : Nat} (hk : k ≤ 3848) :
    (frameAddr top k).toNat = top.toNat - 3848 + k := by
  have h := win.at_ (k := 3848) (by decide)
  have lo := win.low
  have hi := win.high
  unfold Memory.userLimit at hi
  change (top - 3848).toNat = top.toNat - 3848 at h
  unfold frameAddr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem frameWithin {m top} (win : Window m top 32712 56) {k n : Nat}
    (fit : k + n ≤ 3848) : Within (frameAddr top k,n) (windowRange top 32712 56) := by
  have a := frameNat win (show k ≤ 3848 by omega)
  have b := win.base
  have lo := win.low
  change _ ≤ (frameAddr top k).toNat ∧ (frameAddr top k).toNat+n ≤ _
  dsimp only [windowRange, Prod.fst, Prod.snd]
  omega

private theorem fieldWithin {p : BitVec 64} {size off n : Nat}
    (lim : p.toNat + size ≤ Memory.userLimit) (fit : off + n ≤ size) :
    Within (p + BitVec.ofNat 64 off,n) (p,size) := by
  unfold Memory.userLimit at lim
  have a : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  change p.toNat ≤ (p + BitVec.ofNat 64 off).toNat ∧ (p + BitVec.ofNat 64 off).toNat+n ≤ p.toNat+size
  rw [a]; omega

private def Keeps (top : BitVec 64) (cells : List (Nat × Nat)) (w : Range) : Prop :=
  ∀ s ∈ cells, w.1.toNat + w.2 ≤ Memory.userLimit ∧
    NumDisjoint (frameAddr top (128+s.1),s.2/8) w

private theorem keepFrame {m top} {cells : List (Nat × Nat)} {k n : Nat} (win : Window m top 32712 56)
    (fit : k+n ≤ 3848)
    (valid : cells.all (fun (s : Nat × Nat) => decide (128+s.1 ≤ 3848 ∧
      (128+s.1+s.2/8 ≤ k ∨ k+n ≤ 128+s.1))) = true) :
    Keeps top cells (frameAddr top k,n) := by
  intro s hs
  have ok := of_decide_eq_true (List.all_eq_true.mp valid s hs)
  have a := frameNat win ok.1
  have b := frameNat win (show k ≤ 3848 by omega)
  have high := win.high
  have low := win.low
  change (frameAddr top k).toNat+n ≤ _ ∧
    ((frameAddr top (128+s.1)).toNat+s.2/8 ≤ _ ∨ (frameAddr top k).toNat+n ≤ _)
  dsimp only [Prod.fst,Prod.snd]
  omega

private theorem keepBuffer {m top file wp p} (g : ForwardZoneGeom m top file wp p)
    (nn : ∀ f, p f ≠ 0) (f : ProvableZdr.Llama2c.RunState.Field) {w : Range} {cells : List (Nat × Nat)} (inside : Within w (p f,f.bytes))
    (fits : cells.all (fun (s : Nat × Nat) => decide (128+s.1+s.2/8 ≤ 3848)) = true) :
    Keeps top cells w := by
  intro s hs
  exact ⟨Nat.le_trans inside.2 (g.sRW f (nn f)).2.2, NumDisjoint.within
    (frameWithin g.window (of_decide_eq_true (List.all_eq_true.mp fits s hs)))
    inside (g.sDisjWin f (nn f)).symm⟩


-- Offsets are relative to forward's stack pointer. Include the saved ABI
-- and transformer object alongside the permanent local slots.
private def protectedCells : List (Nat × Nat) :=
  [(312,448),(2832,2112),(40,32),(48,64),(56,64),(76,32),(88,32),(92,32),
   (120,64),(136,32),(140,32),(152,64),(168,64),(216,64),(224,64),
   (232,64),(240,64),(248,64),(272,32)]

private def allowed (top : BitVec 64) (p : ProvableZdr.Llama2c.RunState.Pointers) : List Range :=
  (frameAddr top 0,488) :: ProvableZdr.Llama2c.RunState.Field.all.map (fun f => (p f, f.bytes))

private def Safe (top : BitVec 64) (p : ProvableZdr.Llama2c.RunState.Pointers) (w : Range) :=
  (∃ b ∈ allowed top p, Within w b ∧ b.1.toNat+b.2 ≤ Memory.userLimit) ∧
  Keeps top protectedCells w

private theorem safeFrame {m top p k n} (win : Window m top 32712 56)
    (fit : k+n ≤ 488) (apart : protectedCells.all (fun s => decide
      (128+s.1 ≤ 3848 ∧ (128+s.1+s.2/8 ≤ k ∨ k+n ≤ 128+s.1))) = true) :
    Safe top p (frameAddr top k,n) := by
  refine ⟨⟨(frameAddr top 0,488),List.mem_cons_self,?_,?_⟩,
    keepFrame win (by omega) apart⟩
  · change _ ≤ (frameAddr top k).toNat ∧ (frameAddr top k).toNat+n ≤ _
    rw [frameNat win (by decide : 0 ≤ 3848),frameNat win (by omega : k ≤ 3848)]
    omega
  · change (frameAddr top 0).toNat + 488 ≤ _
    rw [frameNat win (by decide)]
    have := win.low
    have := win.high
    omega

private theorem safeBuffer {m top file wp p} (g : ForwardZoneGeom m top file wp p)
    (nn : ∀ f, p f ≠ 0) (f : ProvableZdr.Llama2c.RunState.Field) {w : Range} (inside : Within w (p f,f.bytes)) :
    Safe top p w := by
  have mem : f ∈ ProvableZdr.Llama2c.RunState.Field.all := by cases f <;> decide
  exact ⟨⟨(p f,f.bytes), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,mem,rfl⟩),
    inside,(g.sRW f (nn f)).2.2⟩,keepBuffer g nn f inside (by decide)⟩

private theorem allHeads {r m pos} {P : Range → Prop}
    (step : ∀ i < 32, ∀ w ∈ Heads.Layer.stepWrites r m i pos, P w)
    (n i : Nat) (fit : i+n ≤ 32) : ∀ w ∈ Heads.Layer.writesFrom r m pos n i, P w := by
  induction n generalizing i with
  | zero => simp [Heads.Layer.writesFrom]
  | succ n ih =>
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact step i (by omega) w hw
    · exact ih (i+1) (by omega) w hw

private theorem preserves {m top file wp p} (g : ForwardZoneGeom m top file wp p)
    (nn : ∀ f, p f ≠ 0) {c : Call} {pos layer r W}
    (shape : Run.Shape c pos layer r m W)
    (cs : Entry.sp c = frameAddr top 128) (cm : Entry.model c = top - 888)
    (hp : pos < 512) (hl : layer < 32) :
    Run.Preserves c pos (FFN.Incoming.runWrites r m layer pos file (p .xq) (p .xs) (p .hq) (p .hs)) (allowed top p) := by
  let sp := word r 4
  let u := AttentionNorm.queryArgs r m
  let cv := QKV.cacheArgs u m
  let tr := top - 888
  have hs : sp = frameAddr top 128 := shape.regs.sp.trans cs
  have us : word u 4 = sp := by simp [u, AttentionNorm.queryArgs, sp, word]
  have um : QKV.model u m = tr := by
    unfold QKV.model; rw [us]
    exact (Run.modelAt shape.memory shape.regs.sp).trans cm
  have vs : word cv 4 = sp := (QKV.cacheSP u m).trans us
  have vm : Cache.model cv m = tr := (QKV.cacheModel u m).trans um
  have slot (f : ProvableZdr.Llama2c.RunState.Field) : memLoad m (tr + BitVec.ofNat 64 (136+f.offset)) 64 = p f := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact g.sInst.slot f
  have l144 : memLoad m (tr+144) 64 = p .xb := slot .xb
  have l208 : memLoad m (tr+208) 64 = p .q := slot .q
  have l216 : memLoad m (tr+216) 64 = p .k := slot .k
  have l224 : memLoad m (tr+224) 64 = p .v := slot .v
  have l232 : memLoad m (tr+232) 64 = p .att := slot .att
  have l248 : memLoad m (tr+248) 64 = p .keyCache := slot .keyCache
  have l256 : memLoad m (tr+256) 64 = p .valueCache := slot .valueCache
  have out : word r 3 = p .xb := by
    have field := shape.memory.fields 144 64 ⟨by decide, by decide⟩
    exact shape.regs.out.trans (field.symm.trans (cm ▸ slot .xb))
  have addSp (a : Nat) : sp + BitVec.ofNat 64 a = frameAddr top (128+a) := by
    rw [hs]; simp only [frameAddr, BitVec.ofNat_add, BitVec.add_assoc]
  have sub8 : sp-8 = frameAddr top 120 := by rw [hs]; unfold frameAddr; bv_omega
  have sub12 : sp-8-4 = frameAddr top 116 := by rw [hs]; unfold frameAddr; bv_omega
  have sub92 : sp-8-84 = frameAddr top 36 := by rw [hs]; unfold frameAddr; bv_omega
  have sub104 : sp-104 = frameAddr top 24 := by rw [hs]; unfold frameAddr; bv_omega
  have sub128 : sp-8-120 = frameAddr top 0 := by rw [hs]; unfold frameAddr; bv_omega
  have modelAddr : tr = frameAddr top 2960 := by unfold tr frameAddr; bv_omega
  have rwf (f : ProvableZdr.Llama2c.RunState.Field) := g.sRW f (nn f)
  have inside (f : ProvableZdr.Llama2c.RunState.Field) {off n : Nat} (fit : off+n ≤ f.bytes) :=
    fieldWithin (p := p f) (rwf f).2.2 fit
  have fieldPrefix (f : ProvableZdr.Llama2c.RunState.Field) {n : Nat} (fit : n ≤ f.bytes) : Within (p f,n) (p f,f.bytes) := by
    change _ ≤ _ ∧ _ + n ≤ _ + f.bytes
    exact ⟨Nat.le_refl _,Nat.add_le_add_left fit _⟩
  have scoresIdx (i : Nat) : Scores.headIndex i <<< 2 = BitVec.ofNat 64 (16384*i) := by
    simp only [Scores.headIndex, BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 by rfl, ← BitVec.ofNat_mul]
    congr 1; omega
  have before : ∀ w ∈ AttentionNorm.beforeWrites r m pos (p .xq) (p .xs), Safe top p w := by
    intro w hw
    simp only [AttentionNorm.beforeWrites, AttentionNorm.preparedWrites, AttentionNorm.normWrites,
      AttentionNorm.writes, AttentionNorm.savedSlots, AttentionNorm.prepSlots, Slot.range,
      AttentionNorm.setupWrites, AttentionNorm.quantLayout, Quantization.Layout.writes,
      Quantization.Layout.bottom, List.cons_append, List.nil_append, List.map] at hw
    change w ∈ [(sp+BitVec.ofNat 64 32,4),(sp+BitVec.ofNat 64 24,4),(sp+BitVec.ofNat 64 16,8),(sp+BitVec.ofNat 64 8,8),
      (sp+BitVec.ofNat 64 64,4),(sp-8,8),(word r 3,16384),(sp+BitVec.ofNat 64 16,8),
      (sp+BitVec.ofNat 64 144,8),(sp+BitVec.ofNat 64 200,8),(sp+BitVec.ofNat 64 184,8),(sp+BitVec.ofNat 64 256,8),
      (sp+BitVec.ofNat 64 160,8),(sp+BitVec.ofNat 64 192,4),(sp+BitVec.ofNat 64 196,4),(sp+BitVec.ofNat 64 8,4),
      (sp-8,8),(sp-8-84,84),(p .xq,4096),(p .xs,256)] at hw
    simp only [out, addSp, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (try first | rw [sub128] | rw [sub92] | rw [sub104] | rw [sub8]) <;> first
      | exact safeFrame g.window (by decide) (by decide)
      | exact safeBuffer g nn _ (fieldPrefix _ (by decide))
  have afterQ : ∀ w ∈ QKV.toHeadsWrites u m layer pos file (p .xq) (p .xs), Safe top p w := by
    intro w hw
    change w ∈ [(word u 4+BitVec.ofNat 64 112,8),(word u 4+BitVec.ofNat 64 208,8),(word u 4-8,8),(word u 4-8-120,120),
      (memLoad m (QKV.model u m+208) 64,16384),(word u 4-8,8),(word u 4-8-120,120),(memLoad m (QKV.model u m+216) 64,16384),
      (word u 4-8,8),(word u 4-8-120,120),(memLoad m (QKV.model u m+224) 64,16384),(word u 4+BitVec.ofNat 64 64,8),
      (word u 4+BitVec.ofNat 64 32,4),(word u 4+BitVec.ofNat 64 8,4),(word u 4+BitVec.ofNat 64 24,4),(word u 4-104,104),
      (word u 4+BitVec.ofNat 64 296,8),(memLoad m (QKV.model u m+208) 64,16384),(memLoad m (QKV.model u m+216) 64,16384),(word cv 4+BitVec.ofNat 64 8,4),
      (word cv 4+BitVec.ofNat 64 128,8),(word cv 4-8,8),(Cache.byteIndex layer pos + memLoad m (Cache.model cv m+248) 64,16384),(word cv 4-8,8),
      (memLoad m (Cache.model cv m+256) 64 + Cache.byteIndex layer pos,16384),(word cv 4+BitVec.ofNat 64 72,4),(word cv 4+BitVec.ofNat 64 44,4),(word cv 4+BitVec.ofNat 64 276,4),
      (word cv 4+BitVec.ofNat 64 264,8)] at hw
    simp only [us, vs, um, vm, l208, l216, l224, l248, l256, addSp, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (try first | rw [sub128] | rw [sub92] | rw [sub104] | rw [sub8]) <;> first
      | exact safeFrame g.window (by decide) (by decide)
      | exact safeBuffer g nn _ (fieldPrefix _ (by decide))
      | rw [BitVec.add_comm (Cache.byteIndex layer pos)]
        exact safeBuffer g nn .keyCache (inside .keyCache
          (by change layer*67108864+pos*16384+16384 ≤ 2147483648; omega))
      | exact safeBuffer g nn .valueCache (inside .valueCache
          (by change layer*67108864+pos*16384+16384 ≤ 2147483648; omega))

  let ref := FFN.Incoming.reference r m layer
  have modM : Scores.model r m = tr := (Run.modelAt shape.memory shape.regs.sp).trans cm
  have spEq : sp = top - 3720 := by rw [hs]; unfold frameAddr; bv_omega
  have stack : Musl.Fmt.Region m sp 280 := by
    rw [spEq]
    exact ⟨g.window.readAt (k := 3720) (by decide) (by decide),
      g.window.writeAt (k := 3720) (by decide) (by decide),
      fun x y _ _ => g.window.injective x y trivial trivial⟩
  have sep : Apart m (Scores.model r m) 264 sp 280 := by
    rw [modM,spEq]
    exact g.window.apartAt (k := 888) (k' := 3720) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have refers : FFN.Incoming.Refers r m ref layer := FFN.Incoming.refers stack
    (modM ▸ g.window.readAt (k := 888) (by decide) (by decide)) sep
  have modR : Scores.model r ref = tr := refers.model.trans modM
  have state (f : ProvableZdr.Llama2c.RunState.Field) (fit : Fits (136+f.offset) 8 264) :
      memLoad ref (Scores.model r ref+BitVec.ofNat 64 (136+f.offset)) 64 = p f := by
    rw [modR, ← modM, refers.fields _ 64 fit,modM]
    exact slot f
  have ref144 : memLoad ref (Scores.model r ref+144) 64 = p .xb := state .xb ⟨by decide,by decide⟩
  have ref152 : memLoad ref (Scores.model r ref+152) 64 = p .xb2 := state .xb2 ⟨by decide,by decide⟩
  have ref160 : memLoad ref (Scores.model r ref+160) 64 = p .hb := state .hb ⟨by decide,by decide⟩
  have ref168 : memLoad ref (Scores.model r ref+168) 64 = p .hb2 := state .hb2 ⟨by decide,by decide⟩
  have ref232 : memLoad ref (Scores.model r ref+232) 64 = p .att := state .att ⟨by decide,by decide⟩

  have x : memLoad ref (sp+264) 64 = p .x := by
    rw [refers.residual,shape.regs.residual]
    exact (shape.memory.fields 136 64 ⟨by decide,by decide⟩).symm.trans (cm ▸ slot .x)
  have heads : ∀ w ∈ Heads.Layer.writesFrom r ref pos 32 0, Safe top p w := by
    refine allHeads ?_ 32 0 (by decide)
    intro i hi w hw
    change w ∈ [(sp+96,8),(sp+104,8),(sp+32,8),(sp+64,8),(sp+80,4),(sp+24,4),(sp+8,4),
      (sp-8,8),(sp-8-4,4),(Scores.headRow r ref i,4*(pos+1)),(sp+8,8),(sp+24,8),
      (sp-8,8),(Heads.Layer.output r ref i,512),(sp+72,4)] at hw
    simp only [Scores.headRow,Scores.table,scoresIdx,ref232,Heads.Layer.output,ref144,
      BitVec.add_comm (BitVec.ofNat 64 (512*i)), List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | exact safeBuffer g nn .att (inside .att (by change 16384*i+4*(pos+1) ≤ 524288; omega))
      | exact safeBuffer g nn .xb (inside .xb (by change 512*i+512 ≤ 16384; omega))
      | rw [sub12]
        exact safeFrame g.window (by decide) (by decide)
      | simp only [sub8,show sp+96 = _ from addSp 96,show sp+104 = _ from addSp 104,show sp+32 = _ from addSp 32,show sp+64 = _ from addSp 64,show sp+80 = _ from addSp 80,show sp+24 = _ from addSp 24,show sp+8 = _ from addSp 8,show sp+72 = _ from addSp 72]
        exact safeFrame g.window (by decide) (by decide)
  have allSafe : ∀ w ∈ FFN.Incoming.runWrites r m layer pos file (p .xq) (p .xs) (p .hq) (p .hs),
      Safe top p w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · rcases List.mem_append.mp h with h | h
      · exact before w h
      · exact afterQ w h
    simp only [FFN.layerWrites,FFN.downWrites,FFN.activatedWrites,FFN.hiddenWrites,
      FFN.normalizedWrites,FFN.beforeScale,FFN.projectedWrites,Heads.Layer.beforeMatmul,List.append_assoc] at h
    rcases List.mem_append.mp h with h | h
    · exact heads w h
    · simp only [Heads.Layer.callWrites,Heads.Layer.qLayout,Quantization.Layout.writes,
        Quantization.Layout.bottom,Heads.Layer.matrix,Projection.Matrix.writes,Projection.Matrix.bottom,
        RMSNorm.Root.writes,FFN.normOutput,FFN.activationFrame,FFN.mat,SwiGLU.projectionWrites,
        Projection.Hidden.gateWrites,Projection.Hidden.Site.spills,Projection.Hidden.Site.outputField,
        SwiGLU.activationWrites,FFN.downLayout,FFN.downMatrix,List.cons_append,List.nil_append] at h
      change w ∈ [(sp+BitVec.ofNat 64 8,4),(sp-8,8),(sp-8-84,84),
        (p .xq,4096),(p .xs,256),(sp-8,8),
        (sp-8-120,120),(memLoad ref (Scores.model r ref+152) 64,16384),(memLoad ref (sp+264) 64,16384),
        (sp+BitVec.ofNat 64 8,4),(sp-8,8),(memLoad ref (Scores.model r ref+144) 64,16384),
        (sp+BitVec.ofNat 64 8,4),(sp-8,8),(sp-8-84,84),
        (p .xq,4096),(p .xs,256),(sp+BitVec.ofNat 64 112,8),
        (sp-8,8),(sp-8-120,120),(memLoad ref (Scores.model r ref+160) 64,44032),
        (sp-8,8),(sp-8-120,120),(memLoad ref (Scores.model r ref+168) 64,44032),
        (sp+BitVec.ofNat 64 32,8),(sp+BitVec.ofNat 64 24,4),(sp+BitVec.ofNat 64 8,4),
        (sp-8,8),(sp-8-4,4),(memLoad ref (Scores.model r ref+160) 64,44032),
        (sp+BitVec.ofNat 64 8,4),(sp-8,8),(sp-8-84,84),
        (p .hq,11008),(p .hs,688),(sp-8,8),
        (sp-8-120,120),(memLoad ref (Scores.model r ref+144) 64,16384),(memLoad ref (sp+264) 64,16384),
        (sp+BitVec.ofNat 64 176,8)] at h
      simp only [x,ref144,ref152,ref160,ref168,addSp,
        List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (try first | rw [sub128] | rw [sub92] | rw [sub12] | rw [sub8]) <;> first
        | exact safeFrame g.window (by decide) (by decide)
        | exact safeBuffer g nn _ (fieldPrefix _ (by decide))
  have keep {s : Nat × Nat} (hm : s ∈ protectedCells) :
      Projection.Outside (frameAddr top (128+s.1),s.2/8)
        (FFN.Incoming.runWrites r m layer pos file (p .xq) (p .xs) (p .hq) (p .hs)) :=
    fun w hw => (allSafe w hw).2 s hm
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨b,hb,h,lim⟩ := (allSafe w hw).1
    exact ⟨b,hb,h.1,h.2,lim⟩
  · rw [← shape.regs.sp]
    exact (addSp 312).symm ▸ keep (s := (312,448)) (by decide)
  · intro s hm
    have member : (s.off,s.bits) ∈ protectedCells := by
      simp only [Run.permanent,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide
    unfold Slot.range
    rw [← shape.regs.sp,show word r 4 + BitVec.ofNat 64 s.off = _ from addSp s.off]
    exact keep member
  · rw [cm,show top-888 = frameAddr top 2960 from modelAddr]
    exact keep (s := (2832,2112)) (by decide)

end LayerWrites

/-- Cover all layer writes and preserve the forward frame. -/
theorem layerWrites {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    ∀ i < 32, ∀ r m, Run.Shape a.call a.pos i r m a.writable →
      AttentionNorm.LayerWeights r m i → memLoad m (Entry.sp a.call + 44) 32 = BitVec.ofNat 32 i → v.geometryAt m →
      Run.Preserves a.call a.pos (FFN.Incoming.runWrites r m i a.pos a.arrays.file a.arrays.q a.arrays.s a.arrays.hq a.arrays.hs) a.writable := by
  intro a i hi r m shape _ _ gm
  let top := mainBase v.entry + 968
  have sel : word v.regs 4 = Alloc.sp (chatCaller v.entry) := v.selected.stack
  have cs : Entry.sp a.call = LayerWrites.frameAddr top 128 := by
    change Entry.sp (ForwardSite.call v.site v.regs v.store) = _
    unfold Entry.sp LayerWrites.frameAddr
    rw [ForwardSite.stack,sel,chatCaller_sp_eq]
    dsimp only [top]; bv_omega
  have cm : Entry.model a.call = top - 888 := by
    have arg : Entry.model a.call = memLoad v.store (word v.regs 4 + 24) 64 := by
      change Entry.model (ForwardSite.call v.site v.regs v.store) = _
      cases v.site <;> rfl
    rw [arg,sel,v.memory.transformer,chatTrObj_of_cut v.cut]
    change mainBase v.entry + 80 = (mainBase v.entry + 968) - 888
    bv_omega
  have cover : a.writable = LayerWrites.allowed top (fun f => memLoad v.store
      ((mainBase v.entry + 80 + 136) + BitVec.ofNat 64 f.offset) 64) := by
    unfold LayerWrites.allowed LayerWrites.frameAddr
    change (word v.regs 4 - 496,488) :: _ = _ :: _
    rw [sel,chatCaller_sp_eq]
    congr 2
    dsimp only [top]
    bv_omega
  rw [cover]
  exact LayerWrites.preserves gm (fun f => (owned f).1) shape cs cm
    (by change (ForwardSite.position v.site v.regs).toNat < 512; rw [v.selected.position]; exact v.limit) hi

end ProvableZdr.Llama2c.Parts.Forward

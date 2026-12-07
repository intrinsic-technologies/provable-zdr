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

namespace HqHeads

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

private theorem expReads {m : KernelData} (ro : RodataAtLaunch m) :
    Musl.Libm.Expf.Reads Img.place_expf m := by
  have read (a : BitVec 64) (n : Nat) (h : 0x413000 ≤ a.toNat ∧ a.toNat+n ≤ 0x415de8) :=
    ro.access a n h.1 h.2
  refine ⟨⟨read _ 16 (by decide +kernel), by decide +kernel, read _ 4 (by decide +kernel),
    read _ 4 (by decide +kernel)⟩, read _ 4 (by decide +kernel), read _ 4 (by decide +kernel),
    read _ 8 (by decide +kernel), read _ 8 (by decide +kernel), read _ 8 (by decide +kernel),
    read _ 8 (by decide +kernel), read _ 8 (by decide +kernel), read _ 8 (by decide +kernel), ?_⟩
  intro i hi
  let base := Img.place_expf.pc Img.Fn.expf.code 10 + 7 +
    (Img.place_expf.rel32 Img.Fn.expf.code 2).signExtend 64
  change Readable m (base + (i <<< 3)) 8
  have lo : 0x413000 ≤ base.toNat := by decide +kernel
  have high : base.toNat + 256 ≤ 0x415de8 := by decide +kernel
  have shift : (i <<< 3).toNat = 8*i.toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have addr : (base + (i <<< 3)).toNat = base.toNat + 8*i.toNat := by
    rw [BitVec.toNat_add, shift, Nat.mod_eq_of_lt (by omega)]
  exact ro.access _ _ (by rw [addr]; omega) (by rw [addr]; omega)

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
    (f : ProvableZdr.Llama2c.RunState.Field) (nn : p f ≠ 0) {w : Range} {cells : List (Nat × Nat)} (inside : Within w (p f,f.bytes))
    (fits : cells.all (fun (s : Nat × Nat) => decide (128+s.1+s.2/8 ≤ 3848)) = true) :
    Keeps top cells w := by
  intro s hs
  exact ⟨Nat.le_trans inside.2 (g.sRW f nn).2.2, NumDisjoint.within
    (frameWithin g.window (of_decide_eq_true (List.all_eq_true.mp fits s hs)))
    inside (g.sDisjWin f nn).symm⟩

private theorem headIdx (layer i : Nat) :
    (BitVec.ofNat 64 (128*i) + Cache.index layer) <<< 2 =
      BitVec.ofNat 64 (512*i + 67108864*layer) := by
  simp only [Cache.index, ← BitVec.ofNat_add, BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 by rfl, ← BitVec.ofNat_mul]
  congr 1; omega

theorem headData {m top file wp p} (g : ForwardZoneGeom m top file wp p)
    (qx : p .xq ≠ 0) (sx : p .xs ≠ 0) {c : Call} {pos token r}
    (start : Entry.Started c r m pos token) (loc : Entry.LayerLocals c pos m)
    (out : word r 3 = p .xb)
    (cs : Entry.sp c = frameAddr top 128) (cm : Entry.model c = top - 888)
    (hp : pos < 512) :
    Heads.Data r m 0 pos file (p .xq) (p .xs) := by
  let layer : Nat := 0
  have hl : layer < 32 := by decide
  let sp := word r 4
  let u := AttentionNorm.queryArgs r m
  let cv := QKV.cacheArgs u m
  let tr := top - 888
  have hs : sp = frameAddr top 128 := start.registers.sp.trans cs
  have us : word u 4 = sp := by simp [u, AttentionNorm.queryArgs, sp, word]
  have um : QKV.model u m = tr := by
    unfold QKV.model; rw [us]
    change memLoad m (word r 4 + 56) 64 = _
    rw [start.registers.sp]; exact loc.model.trans cm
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
  have addSp (a : Nat) : sp + BitVec.ofNat 64 a = frameAddr top (128+a) := by
    rw [hs]; simp only [frameAddr, BitVec.ofNat_add, BitVec.add_assoc]
  have sub8 : sp-8 = frameAddr top 120 := by rw [hs]; unfold frameAddr; bv_omega
  have sub12 : sp-8-4 = frameAddr top 116 := by rw [hs]; unfold frameAddr; bv_omega
  have sub92 : sp-8-84 = frameAddr top 36 := by rw [hs]; unfold frameAddr; bv_omega
  have sub104 : sp-104 = frameAddr top 24 := by rw [hs]; unfold frameAddr; bv_omega
  have sub128 : sp-8-120 = frameAddr top 0 := by rw [hs]; unfold frameAddr; bv_omega
  have modelAddr : tr = frameAddr top 2960 := by unfold tr frameAddr; bv_omega
  have modelFit := frameWithin g.window (k := 2960) (n := 264) (by decide)
  have rwf (f : ProvableZdr.Llama2c.RunState.Field) (checked : f.checked = true) := g.sRW f (g.sChecked f checked)
  have inside (f : ProvableZdr.Llama2c.RunState.Field) (checked : f.checked = true) {off n : Nat} (fit : off+n ≤ f.bytes) :=
    fieldWithin (p := p f) (rwf f checked).2.2 fit
  have fieldPrefix (f : ProvableZdr.Llama2c.RunState.Field) {n : Nat} (fit : n ≤ f.bytes) : Within (p f,n) (p f,f.bytes) := by
    change _ ≤ _ ∧ _ + n ≤ _ + f.bytes
    exact ⟨Nat.le_refl _,Nat.add_le_add_left fit _⟩
  have scoresIdx (i : Nat) : Scores.headIndex i <<< 2 = BitVec.ofNat 64 (16384*i) := by
    simp only [Scores.headIndex, BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 by rfl, ← BitVec.ofNat_mul]
    congr 1; omega
  let b : Heads.Layout := ⟨sp,tr,p .q,p .keyCache,p .valueCache,p .att,p .xb,layer⟩
  have layoutEq : Heads.layout u m layer = b := by
    unfold Heads.layout; rw [us,um]
    dsimp only
    rw [l208,l248,l256,l232,l144]
  have buf : Heads.Buffers Img.image.code m b pos := by
    have q (i : Nat) (hi : i < 32) : Within (b.query i,512) (p .q,ProvableZdr.Llama2c.RunState.Field.q.bytes) :=
      inside .q rfl (by change 512*i+512 ≤ 16384; omega)
    have k (i : Nat) (hi : i < 32) : Within (b.key i,16384*pos+512) (p .keyCache,ProvableZdr.Llama2c.RunState.Field.keyCache.bytes) := by
      change Within (p .keyCache + ((BitVec.ofNat 64 (128*i) + Cache.index layer) <<< 2),_) _
      rw [headIdx layer]; exact inside .keyCache rfl (by change _ ≤ 2147483648; omega)
    have v (i : Nat) (hi : i < 32) : Within (b.value i,16384*pos+512) (p .valueCache,ProvableZdr.Llama2c.RunState.Field.valueCache.bytes) := by
      change Within (p .valueCache + ((BitVec.ofNat 64 (128*i) + Cache.index layer) <<< 2),_) _
      rw [headIdx layer]; exact inside .valueCache rfl (by change _ ≤ 2147483648; omega)
    have att (i : Nat) (hi : i < 32) : Within (b.score i,4*(pos+1)) (p .att,ProvableZdr.Llama2c.RunState.Field.att.bytes) := by
      change Within (p .att + (Scores.headIndex i <<< 2),_) _
      rw [scoresIdx]; exact inside .att rfl (by change _ ≤ 524288; omega)
    have xb (i : Nat) (hi : i < 32) : Within (b.out i,512) (p .xb,ProvableZdr.Llama2c.RunState.Field.xb.bytes) := by
      change Within (BitVec.ofNat 64 (512*i) + p .xb,_) _
      rw [BitVec.add_comm]; exact inside .xb rfl (by change _ ≤ 16384; omega)
    have stack {n : Nat} (hn : n ≤ 280) : Within (sp,n) (windowRange top 32712 56) :=
      hs ▸ frameWithin g.window (by omega)
    have limit := g.window.high
    have low := g.window.low
    have addrNat := frameNat g.window (k := 128) (by decide)
    have spLimit : sp.toNat+168 ≤ Memory.userLimit := by rw [hs]; omega
    have inj := g.window.injective
    refine ⟨fun i hi => (rwf .q rfl).1.sub (q i hi).1 (q i hi).2,
      fun i hi => (rwf .keyCache rfl).1.sub (k i hi).1 (k i hi).2,
      fun i hi => (rwf .att rfl).1.sub (att i hi).1 (att i hi).2,
      fun i hi => (rwf .att rfl).2.1.sub (att i hi).1 (att i hi).2,
      fun i hi => inj.apart (Nat.le_trans (att i hi).2 (rwf .att rfl).2.2) spLimit
        (NumDisjoint.within (att i hi) (stack (by decide)) (g.sDisjWin .att (g.sChecked _ rfl))),
      fun i hi => (rwf .valueCache rfl).1.sub (v i hi).1 (v i hi).2,
      fun i hi => (rwf .xb rfl).1.sub (xb i hi).1 (xb i hi).2,
      fun i hi => (rwf .xb rfl).2.1.sub (xb i hi).1 (xb i hi).2,
      fun i hi => NumDisjoint.within (v i hi) (xb i hi) (g.sDisjS _ _ (by decide) (g.sChecked _ rfl) (g.sChecked _ rfl)),
      fun i hi => NumDisjoint.within (stack (by decide)) (xb i hi) (g.sDisjWin .xb (g.sChecked _ rfl)).symm,
      fun i hi => NumDisjoint.within (stack (by decide)) (att i hi) (g.sDisjWin .att (g.sChecked _ rfl)).symm,
      fun i hi => NumDisjoint.within (sub8 ▸ frameWithin g.window (k := 120) (by decide))
        (xb i hi) (g.sDisjWin .xb (g.sChecked _ rfl)).symm, ?_⟩
    intro i hi w hw
    have modelLim : tr.toNat+264 ≤ Memory.userLimit := by
      rw [modelAddr,frameNat g.window (by decide)]; omega
    have stackApart (k n : Nat) (hk : k+n ≤ 2960) : Apart m tr 264 (frameAddr top k) n := by
      have small := frameNat g.window (show k ≤ 3848 by omega)
      have big := frameNat g.window (k := 2960) (by decide)
      apply inj.apart modelLim (by omega)
      right; change (frameAddr top k).toNat+n ≤ tr.toNat
      rw [modelAddr]; omega
    change w ∈ [(sp+96,8),(sp+104,8),(sp+32,8),(sp+64,8),(sp+80,4),(sp+24,4),
      (sp+8,4),(sp-8,8),(sp-8-4,4),(b.score i,4*(pos+1)),(sp+8,8),(sp+24,8),
      (sp-8,8),(b.out i,512)] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals change Apart m tr 264 _ _
    all_goals dsimp only [Prod.fst,Prod.snd]
    · exact addSp 96 ▸ stackApart 224 8 (by decide)
    · exact addSp 104 ▸ stackApart 232 8 (by decide)
    · exact addSp 32 ▸ stackApart 160 8 (by decide)
    · exact addSp 64 ▸ stackApart 192 8 (by decide)
    · exact addSp 80 ▸ stackApart 208 4 (by decide)
    · exact addSp 24 ▸ stackApart 152 4 (by decide)
    · exact addSp 8 ▸ stackApart 136 4 (by decide)
    · exact sub8 ▸ stackApart 120 8 (by decide)
    · exact sub12 ▸ stackApart 116 4 (by decide)
    · exact inj.apart modelLim (Nat.le_trans (att i hi).2 (rwf .att rfl).2.2)
        (NumDisjoint.within (modelAddr ▸ modelFit) (att i hi) (g.sDisjWin .att (g.sChecked _ rfl)).symm)
    · exact addSp 8 ▸ stackApart 136 8 (by decide)
    · exact addSp 24 ▸ stackApart 152 8 (by decide)
    · exact sub8 ▸ stackApart 120 8 (by decide)
    · exact inj.apart modelLim (Nat.le_trans (xb i hi).2 (rwf .xb rfl).2.2)
        (NumDisjoint.within (modelAddr ▸ modelFit) (xb i hi) (g.sDisjWin .xb (g.sChecked _ rfl)).symm)

  let saved := Heads.permanent
  let both := Heads.permanent ++ AttentionNorm.fieldOffsets
  have before : ∀ w ∈ AttentionNorm.beforeWrites r m pos (p .xq) (p .xs), Keeps top saved w := by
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
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · rw [sub8]
      exact keepFrame g.window (by decide) (by decide)
    · exact keepBuffer g .xb (g.sChecked _ rfl) (fieldPrefix .xb (by decide)) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · rw [sub8]
      exact keepFrame g.window (by decide) (by decide)
    · rw [sub92]
      exact keepFrame g.window (by decide) (by decide)
    · exact keepBuffer g .xq qx (fieldPrefix .xq (by decide)) (by decide)
    · exact keepBuffer g .xs sx (fieldPrefix .xs (by decide)) (by decide)
  have afterQ : ∀ w ∈ QKV.toHeadsWrites u m layer pos file (p .xq) (p .xs), Keeps top both w := by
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
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · rw [sub8]
      exact keepFrame g.window (by decide) (by decide)
    · rw [sub128]
      exact keepFrame g.window (by decide) (by decide)
    · exact keepBuffer g .q (g.sChecked _ rfl) (fieldPrefix .q (by decide)) (by decide)
    · rw [sub8]
      exact keepFrame g.window (by decide) (by decide)
    · rw [sub128]
      exact keepFrame g.window (by decide) (by decide)
    · exact keepBuffer g .k (g.sChecked _ rfl) (fieldPrefix .k (by decide)) (by decide)
    · rw [sub8]
      exact keepFrame g.window (by decide) (by decide)
    · rw [sub128]
      exact keepFrame g.window (by decide) (by decide)
    · exact keepBuffer g .v (g.sChecked _ rfl) (fieldPrefix .v (by decide)) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · rw [sub104]
      exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepBuffer g .q (g.sChecked _ rfl) (fieldPrefix .q (by decide)) (by decide)
    · exact keepBuffer g .k (g.sChecked _ rfl) (fieldPrefix .k (by decide)) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · rw [sub8]
      exact keepFrame g.window (by decide) (by decide)
    · rw [BitVec.add_comm (Cache.byteIndex layer pos)]
      exact keepBuffer g .keyCache (g.sChecked _ rfl) (inside .keyCache rfl
          (by change layer*67108864+pos*16384+16384 ≤ 2147483648; omega)) (by decide)
    · rw [sub8]
      exact keepFrame g.window (by decide) (by decide)
    · exact keepBuffer g .valueCache (g.sChecked _ rfl) (inside .valueCache rfl
          (by change layer*67108864+pos*16384+16384 ≤ 2147483648; omega)) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
    · exact keepFrame g.window (by decide) (by decide)
  have access (k n : Nat) (hk : k+n ≤ 3848) :
      Readable m (frameAddr top k) n ∧ Writable Img.image.code m (frameAddr top k) n := by
    have a : frameAddr top k = top - BitVec.ofNat 64 (3848-k) := by
      have e : BitVec.ofNat 64 (3848-k) + BitVec.ofNat 64 k = 3848 := by
        rw [← BitVec.ofNat_add, show 3848-k+k=3848 by omega]; rfl
      unfold frameAddr; bv_omega
    rw [a]
    exact ⟨g.window.readAt (by omega) (by omega),g.window.writeAt (by omega) (by omega)⟩
  have expSpace : Softmax.Exp.Space Img.image.code Img.place_forward Img.place_expf m sp := by
    refine ⟨expReads g.rodata, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact addSp 24 ▸ (access 152 4 (by decide)).1
    · exact addSp 8 ▸ (access 136 4 (by decide)).2
    · exact addSp 8 ▸ (access 136 4 (by decide)).1
    · exact sub8 ▸ (access 120 8 (by decide)).2
    · exact sub8 ▸ (access 120 8 (by decide)).1
    · exact sub12 ▸ (access 116 4 (by decide)).2
    · exact sub12 ▸ (access 116 4 (by decide)).1
    · rw [sub12,sub8]
      apply g.window.injective.apart (access 120 8 (by decide)).1.1 (access 116 4 (by decide)).1.1
      right
      change (frameAddr top 116).toNat+4 ≤ (frameAddr top 120).toNat
      rw [frameNat g.window (by decide),frameNat g.window (by decide)]; omega
  refine ⟨layoutEq ▸ buf, ?_, ?_, ?_, start.registers.stride,
    g.rodata.access _ _ (by decide +kernel) (by decide +kernel), expSpace, ?_⟩
  · constructor <;> rw [start.registers.sp]
    · exact loc.groups
    · exact loc.bound
    · exact loc.stride
    · exact loc.count
    · exact loc.last
    · exact loc.width
  · intro i bits hi w hw
    change w ∈ _ ++ _ at hw
    change _ ∧ NumDisjoint (sp + BitVec.ofNat 64 i,bits/8) _
    rw [addSp]
    rcases List.mem_append.mp hw with h|h
    · exact before w h (i,bits) hi
    · exact afterQ w h (i,bits) (List.mem_append_left _ hi)
  · intro i bits hi w hw
    change _ ∧ NumDisjoint (sp + BitVec.ofNat 64 i,bits/8) _
    rw [addSp]
    exact afterQ w hw (i,bits) (List.mem_append_right _ hi)
  · change 12 ≤ sp.toNat
    rw [hs,frameNat g.window (by decide)]
    have := g.window.low; omega

end HqHeads

end ProvableZdr.Llama2c.Parts.Forward

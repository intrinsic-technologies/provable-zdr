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
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace FfnProject

/- A stack slice is indexed by its distance below the top of the chat window. -/
private inductive Slice
  | stack (depth bytes : Nat)
  | buffer (field : ProvableZdr.Llama2c.RunState.Field) (bytes : Nat)
  | weight
  | group

private def region (top wt : BitVec 64) (ptr : ProvableZdr.Llama2c.RunState.Pointers) : Slice → Range
  | .stack d n => (top - BitVec.ofNat 64 d, n)
  | .buffer f n => (ptr f, n)
  | .weight => (wt,512)
  | .group => (0x417324, 4)

private def fits : Slice → Bool
  | .stack d n => decide (d ≤ 32712 ∧ n ≤ d)
  | .buffer f n => decide (n ≤ f.bytes)
  | .weight | .group => true

private def separate : Slice → Slice → Bool
  | .stack d n, .stack e k => decide (d + k ≤ e ∨ e + n ≤ d)
  | .buffer f _, .buffer h _ => decide (f ≠ h)
  | .weight, .weight | .group, .group => false
  | _, _ => true

variable {m : KernelData} {top file : BitVec 64}
  {wp : ProvableZdr.Llama2c.MapWeights.Allocation → BitVec 64} {ptr : ProvableZdr.Llama2c.RunState.Pointers}

private theorem bounds (g : ForwardZoneGeom m top file wp ptr)
    (nz : ∀ f, ptr f ≠ 0)
    (a b : Slice) (ha : fits a) (hb : fits b) (dis : separate a b) :
    let x := region top (wp (.descriptor .attentionOut)) ptr a
    let y := region top (wp (.descriptor .attentionOut)) ptr b
    y.1.toNat + y.2 ≤ Memory.userLimit ∧ NumDisjoint x y := by
  have win {d n : Nat} (h : d ≤ 32712 ∧ n ≤ d) :
      Within (top - BitVec.ofNat 64 d, n) (windowRange top 32712 56) :=
    HeapHere.within g.window ⟨d, h.1, by dsimp only; omega, rfl⟩
  have buf {f : ProvableZdr.Llama2c.RunState.Field} {n : Nat} (h : n ≤ f.bytes) :
      Within (ptr f, n) (ptr f, f.bytes) := ⟨Nat.le_refl _, Nat.add_le_add_left h _⟩
  have gs : NumDisjoint (0x417324, 4) (windowRange top 32712 56) := by
    left
    change 0x417324 + 4 ≤ (top - BitVec.ofNat 64 32712).toNat
    rw [g.window.base]
    have := g.stackBase
    omega
  constructor
  · cases b with
    | stack d n =>
      have h : d ≤ 32712 ∧ n ≤ d := of_decide_eq_true hb
      exact (g.window.readAt h.1 (by omega : n ≤ d + 56)).1
    | buffer f n =>
      have h : n ≤ f.bytes := of_decide_eq_true hb
      exact Nat.le_trans (Nat.add_le_add_left h _) (g.sRW f (nz f)).2.2
    | weight => exact (g.wRW (.descriptor .attentionOut)).2.2
    | group => change 0x417324 + 4 ≤ Memory.userLimit; decide
  · cases a <;> cases b <;> simp only [region]
    all_goals simp only [fits, separate, decide_eq_true_eq, Bool.false_eq_true] at ha hb dis
    · rcases ha with ⟨a, an⟩; rcases hb with ⟨b, bn⟩
      unfold NumDisjoint
      dsimp only
      rw [g.window.at_ a, g.window.at_ b]
      have := g.window.low
      omega
    · exact NumDisjoint.within (win ha) (buf hb) (g.sDisjWin _ (nz _)).symm
    · exact NumDisjoint.within (win ha) ⟨Nat.le_refl _, Nat.le_refl _⟩ (g.wDisjWin (.descriptor .attentionOut)).symm
    · exact NumDisjoint.within (win ha) ⟨Nat.le_refl _, Nat.le_refl _⟩ gs.symm
    · exact NumDisjoint.within (buf ha) (win hb) (g.sDisjWin _ (nz _))
    · exact NumDisjoint.within (buf ha) (buf hb) (g.sDisjS _ _ dis (nz _) (nz _))
    · exact NumDisjoint.within (buf ha) ⟨Nat.le_refl _, Nat.le_refl _⟩ (g.sDisjW _ (.descriptor .attentionOut) (nz _))
    · exact NumDisjoint.within (buf ha) ⟨Nat.le_refl _, Nat.le_refl _⟩ (g.sDisjGs _ (nz _))
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (win hb) (g.wDisjWin (.descriptor .attentionOut))
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (buf hb) (g.sDisjW _ (.descriptor .attentionOut) (nz _)).symm
    · exact g.wDisjGs (.descriptor .attentionOut)
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (win hb) gs
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (buf hb) (g.sDisjGs _ (nz _)).symm
    · exact (g.wDisjGs (.descriptor .attentionOut)).symm

private theorem outside (g : ForwardZoneGeom m top file wp ptr)
    (nz : ∀ f, ptr f ≠ 0)
    (a : Slice) (ws : List Slice) (ha : fits a)
    (hw : ws.all (fun b => fits b && separate a b)) :
    Projection.Outside (region top (wp (.descriptor .attentionOut)) ptr a) (ws.map (region top (wp (.descriptor .attentionOut)) ptr)) := by
  intro w mem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
  obtain ⟨fit, dis⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw b hb)
  exact bounds g nz a b ha fit dis

private def bodyWrites : List Slice :=
  [.stack 3812 12, .stack 3792 4, .buffer .xq 4096, .buffer .xs 256]

private def setupWrites : List Slice := [.stack 3712 4, .stack 3728 8]
private def quantWrites : List Slice := [.stack 3812 84, .buffer .xq 4096, .buffer .xs 256]

/- Normalize concrete stack addresses to a single addition to the window top. -/
local macro "stack_addr" : tactic => `(tactic|
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.reduceOfNat, Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub])

private theorem roAddr_in_bounds {m : KernelData} (ro : RodataAtLaunch m)
    (a : BitVec 64) (n : Nat) (h : 0x413000 ≤ a.toNat ∧ a.toNat + n ≤ 0x415de8) :
    Readable m a n :=
  ro.access a n h.1 h.2

theorem quantizeConstants_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Quantize.Constants Img.place_quantize m :=
  ⟨roAddr_in_bounds ro _ 16 (by decide +kernel), by decide +kernel,
   roAddr_in_bounds ro _ 4 (by decide +kernel)⟩

theorem roundfReads_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Musl.Libm.Roundf.Reads (Musl.Libm.placement Img.place_quantize.sym "roundf") m :=
  ⟨roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 16 (by decide +kernel), by decide +kernel,
   roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 16 (by decide +kernel), by decide +kernel⟩
theorem quantizeContBelow_cg :
    (Img.place_quantize.pc Img.Fn.quantize.code 53).toNat < Memory.userLimit := by
  unfold Memory.userLimit; decide +kernel

private def layout (top : BitVec 64) (ptr : ProvableZdr.Llama2c.RunState.Pointers) : Quantization.Layout :=
  ⟨top - 3720, ptr .xb, top - 712, ptr .xq, ptr .xs, 4096⟩

local macro "via_slots " e:term : tactic => `(tactic|
  simpa only [image_code, layout, Quantization.Layout.buffers, Quantization.Layout.bottom, Quantization.Layout.writes,
    Quantize.Buffers.writes, region, bodyWrites, setupWrites, quantWrites,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, Nat.reduceDiv, Nat.reduceMul,
    BitVec.reduceOfNat, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    using $e)

private theorem space (g : ForwardZoneGeom m top file wp ptr) (nz : ∀ f, ptr f ≠ 0) :
    Quantization.Space Img.image.code Img.place_quantize m (layout top ptr) := by
  have small (d : Nat) (hd : d ≤ 32712) := g.window.at_ hd
  have low := g.window.low
  have gs : Quantize.groupSize Img.place_quantize = 0x417324 := Quantize.Frozen.gsAddress.2
  have slot (f : ProvableZdr.Llama2c.RunState.Field) := g.sInst.slot f
  have apart (a b : Slice) (ha : fits a) (hb : fits b) (hd : separate a b) :=
    (bounds g nz a b ha hb hd).2
  have body (a : Slice) (ha : fits a) (hw : bodyWrites.all (fun b => fits b && separate a b)) :=
    outside g nz a bodyWrites ha hw
  refine ⟨⟨Or.inl rfl, ?_, ?_, ?_, (g.sRW .xb (g.sChecked .xb rfl)).1,
    (g.sRW .xq (nz _)).2.1, ?_, g.window.readAt (k := 712) (by decide) (by decide), ?_, ?_,
    gs ▸ g.gs.1, gs ▸ g.gs.2, ?_, ?_, ?_, ?_, g.window.injective, roundfReads_of_rodata g.rodata,
    quantizeContBelow_cg⟩, quantizeConstants_of_rodata g.rodata, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := small 3800 (by decide)
    have h' : 12 ≤ (top - BitVec.ofNat 64 3800).toNat := by omega
    via_slots h'
  · via_slots (g.window.readAt (k := 3812) (n := 28) (by decide) (by decide))
  · via_slots (g.window.writeAt (k := 3812) (n := 28) (by decide) (by decide))
  · apply (g.sRW .xs (nz _)).2.1.sub (Nat.le_refl _)
    apply Nat.add_le_add_left
    simp only [layout, Quantization.Layout.buffers, Nat.reduceDiv, Nat.reduceMul]
    decide +kernel
  · have h := slot .xq
    change memLoad m (top - 888 + 136 + 40) 64 = _ at h
    via_slots h
  · have h := slot .xs
    change memLoad m (top - 888 + 136 + 48) 64 = _ at h
    via_slots h
  · have h : Projection.Outside ((layout top ptr).descriptor, 16) (layout top ptr).buffers.writes := by
      via_slots (body (.stack 712 16) (by decide) (by decide))
    exact fun w hw => (h w hw).2
  · rw [gs]
    have h : Projection.Outside (0x417324, 4) (layout top ptr).buffers.writes := by
      via_slots (body .group (by decide) (by decide))
    exact fun w hw => (h w hw).2
  · via_slots (apart (.stack 3812 28) (.buffer .xq 4096) (by decide) (by decide) (by decide))
  · via_slots (apart (.stack 3812 28) (.buffer .xs 256) (by decide) (by decide) (by decide))
  · change 92 ≤ (top - 3720).toNat
    rw [show (top - 3720).toNat = top.toNat - 3720 from small 3720 (by decide)]
    omega
  · via_slots (g.window.readAt (k := 3812) (n := 92) (by decide) (by decide))
  · via_slots (g.window.writeAt (k := 3812) (n := 92) (by decide) (by decide))
  · via_slots (apart (.stack 712 16) (.stack 3812 84) (by decide) (by decide) (by decide))
  · rw [gs]
    via_slots (apart .group (.stack 3812 84) (by decide) (by decide) (by decide))
  · via_slots (apart (.stack 3812 92) (.buffer .xq 4096) (by decide) (by decide) (by decide))
  · via_slots (apart (.stack 3812 92) (.buffer .xs 256) (by decide) (by decide) (by decide))

private def mat (top file wt : BitVec 64) (ptr : ProvableZdr.Llama2c.RunState.Pointers) (i : Nat) : Projection.Matrix :=
  ⟨.attentionOut, i, file, ptr .xq, ptr .xs, top - 712,
    ProvableZdr.Llama2c.MapWeights.slot wt i, ptr .xb2, top - 3720⟩

private theorem fieldWithin {p : BitVec 64} {size off n : Nat}
    (lim : p.toNat + size ≤ Memory.userLimit) (fit : off + n ≤ size) :
    Within (p + BitVec.ofNat 64 off,n) (p,size) := by
  unfold Memory.userLimit at lim
  have a : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  change p.toNat ≤ (p + BitVec.ofNat 64 off).toNat ∧ _
  dsimp only; rw [a]; omega

private theorem rowWithin (g : ForwardZoneGeom m top file wp ptr) {i : Nat} (hi : i < 32) :
    Within (ProvableZdr.Llama2c.MapWeights.slot (wp (.descriptor .attentionOut)) i,16)
      (wp (.descriptor .attentionOut),512) :=
  fieldWithin (g.wRW (.descriptor .attentionOut)).2.2 (by change 16*i+16 ≤ 512; omega)

private theorem kernel (g : ForwardZoneGeom m top file wp ptr) (nz : ∀ f, ptr f ≠ 0) {i : Nat} (hi : i < 32) :
    Projection.MemoryPre Img.image.code Img.place_matmul m (mat top file (wp (.descriptor .attentionOut)) ptr i) := by
  let wt := wp (.descriptor .attentionOut)
  have row := rowWithin g hi
  have dis (a b : Slice) (ha : fits a) (hb : fits b) (hd : separate a b) := (bounds g nz a b ha hb hd).2
  have rowDis (x : Range) (h : NumDisjoint (wt,512) x) :=
    NumDisjoint.within row (show Within x x from ⟨Nat.le_refl _, Nat.le_refl _⟩) h
  have addr : (mat top file wt ptr i).bottom = top - BitVec.ofNat 64 3848 := by unfold mat Projection.Matrix.bottom; bv_omega
  have xq := g.sInst.slot .xq
  have xs := g.sInst.slot .xs
  have sc : Readable m (ptr .xs) 256 := (g.sRW .xs (nz _)).1.sub (Nat.le_refl _) (Nat.add_le_add_left (by decide : 256 ≤ ProvableZdr.Llama2c.RunState.Field.xs.bytes) _)
  have input : memLoad m (top - 712) 64 = ptr .xq := by
    change memLoad m (top - 888 + 136 + 40) 64 = _ at xq
    via_slots xq
  have scale : memLoad m (top - 712 + 8) 64 = ptr .xs := by
    change memLoad m (top - 888 + 136 + 48) 64 = _ at xs
    via_slots xs
  have gs := Matmul.Frozen.gsAddress
  refine ⟨hi, ?_, addr ▸ g.window.readAt (by decide) (by decide), addr ▸ g.window.writeAt (by decide) (by decide),
    g.fileRead, (g.sRW .xq (nz _)).1, (by simpa only [mat, show Weight.attentionOut.cols = 4096 by rfl, Nat.reduceDiv, Nat.reduceMul] using sc), (g.sRW .xb2 (nz _)).2.1,
    g.window.readAt (k := 712) (by decide) (by decide),
    (g.wRW (.descriptor .attentionOut)).1.sub row.1 row.2, input, scale,
    (g.wObj.entries .attentionOut).quant i hi, (by simpa only [ProvableZdr.Llama2c.MapWeights.scaleAddr, ProvableZdr.Llama2c.MapWeights.qAddr, mat, Projection.Matrix.buffers, Matmul.Buffers.weightS, BitVec.ofNat_add, BitVec.add_assoc] using (g.wObj.entries .attentionOut).scale i hi),
    gs ▸ g.gs.1, gs ▸ g.gs.2, ?_, ?_, ?_, ?_, ?_, ?_, g.window.injective⟩
  · change 128 ≤ (top - 3720).toNat
    rw [show (top - 3720).toNat = top.toNat - 3720 from g.window.at_ (by decide)]
    have := g.window.low; omega
  · rw [addr,gs]; exact dis .group (.stack 3848 128) (by decide) (by decide) (by decide)
  · rw [addr]; exact dis (.stack 3848 128) (.buffer .xb2 16384) (by decide) (by decide) (by decide)
  · rw [addr]; exact dis (.stack 712 16) (.stack 3848 128) (by decide) (by decide) (by decide)
  · rw [addr]; exact rowDis _ (dis .weight (.stack 3848 128) (by decide) (by decide) (by decide))
  · exact dis (.stack 712 16) (.buffer .xb2 16384) (by decide) (by decide) (by decide)
  · exact rowDis _ (dis .weight (.buffer .xb2 16384) (by decide) (by decide) (by decide))

/-- Stack writes made during one attention head, in execution order. -/
private def headStack : List Slice :=
  [.stack 3624 8,.stack 3616 8,.stack 3688 8,.stack 3656 8,.stack 3640 4,.stack 3696 4,
   .stack 3712 4,.stack 3728 8,.stack 3732 4,.stack 3712 8,.stack 3696 8,.stack 3648 4]

private def headAreas := headStack ++ [.buffer .att 524288,.buffer .xb 16384]
private def projectedAreas := headAreas ++ (setupWrites ++ quantWrites) ++
  [.stack 3728 8,.stack 3848 120,.buffer .xb2 16384,.buffer .x 16384]

private theorem insideOutside {a b w : Range} (h : b.1.toNat + b.2 ≤ Memory.userLimit ∧ NumDisjoint a b)
    (inc : Within w b) : w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint a w :=
  ⟨Nat.le_trans inc.2 h.1, NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ inc h.2⟩

/-- Bound each head row and output slice by its owning run buffer. -/
private theorem headsOutside {r : Regs} {ref : KernelData} {pos : Nat}
    (g : ForwardZoneGeom m top file wp ptr) (nz : ∀ f, ptr f ≠ 0)
    (hp : pos < 512) (hs : word r 4 = top - 3720)
    (att : Scores.table r ref = ptr .att) (xb : memLoad ref (Scores.model r ref + 144) 64 = ptr .xb)
    (a : Range) (safe : Projection.Outside a (headAreas.map (region top (wp (.descriptor .attentionOut)) ptr))) :
    Projection.Outside a (Heads.Layer.writesFrom r ref pos 32 0) := by
  have stack : ∀ w ∈ headStack.map (region top (wp (.descriptor .attentionOut)) ptr),
      w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint a w := by
    intro w hw; apply safe w; simp [headAreas,hw]
  have buf (f : ProvableZdr.Llama2c.RunState.Field) (n off len : Nat)
      (h : Slice.buffer f n ∈ headAreas) (hn : n = f.bytes) (hl : off + len ≤ n) :=
    insideOutside (safe _ (List.mem_map_of_mem (f := region top (wp (.descriptor .attentionOut)) ptr) h))
      (fieldWithin (p := ptr f) (size := n) (off := off) (n := len) (hn ▸ (g.sRW f (nz f)).2.2) hl)
  suffices ∀ k j, k+j ≤ 32 → Projection.Outside a (Heads.Layer.writesFrom r ref pos k j) from this 32 0 (by decide)
  intro k; induction k with
  | zero => intro j hj w hw; cases hw
  | succ k ih =>
    intro j hj w hw
    rcases List.mem_append.mp hw with t|t
    · have row : Scores.headRow r ref j = ptr .att + BitVec.ofNat 64 (16384*j) := by
        unfold Scores.headRow Scores.headIndex
        rw [att, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 by rfl, ← BitVec.ofNat_mul]
        congr 2; omega
      have dst : Heads.Layer.output r ref j = ptr .xb + BitVec.ofNat 64 (512*j) := by unfold Heads.Layer.output; rw [xb, BitVec.add_comm]
      simp only [Heads.Layer.stepWrites,Heads.Layer.footprint,Scores.Slots.writes,Softmax.Scan.writes,Softmax.Scan.expWrites,
        Softmax.Exp.stackWrites,WeightedSum.Clear.writes,hs,row,dst,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at t
      rcases t with ((rfl|rfl|rfl|rfl)|(((rfl|rfl)|((rfl|rfl|rfl)|rfl))|(rfl|rfl|rfl|rfl)))|rfl
      all_goals first
        | exact buf .att 524288 (16384*j) (4*(pos+1)) (by simp [headAreas]) rfl (by omega)
        | exact buf .xb 16384 (512*j) 512 (by simp [headAreas]) rfl (by omega)
        | apply stack; simp only [headStack,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,region]; stack_addr <;> simp
    · exact ih (j+1) (by omega) w t

/-- The six stack writes that construct the FFN reference store. -/
private def referenceAreas : List Slice :=
  [.stack 3592 8,.stack 3528 4,.stack 3512 8,.stack 3456 8,.stack 3520 8,.stack 3536 8]

private theorem restrictRow {x y : Range} {W : List Range} (inc : Within x y) (h : Projection.Outside y W) :
    Projection.Outside x W := fun w hw =>
  ⟨(h w hw).1, NumDisjoint.within inc ⟨Nat.le_refl _,Nat.le_refl _⟩ (h w hw).2⟩

private theorem body (g : ForwardZoneGeom m top file wp ptr) (nz : ∀ f, ptr f ≠ 0)
    {c : Call} {r : Regs} {i pos : Nat} {W : List Range} (p : Run.Shape c pos i r m W)
    (cs : Entry.sp c = top - 3720) (cm : Entry.model c = top - 888) (hi : i < 32) (hp : pos < 512) :
    let ref := FFN.Incoming.reference r m i
    Heads.Layer.Quantizer r ref (ptr .xq) (ptr .xs) pos ∧
    Heads.Layer.Projector r ref pos i file (ptr .xq) (ptr .xs) ∧ FFN.Fields r ref pos i file (ptr .xq) (ptr .xs) := by
  intro ref
  let wt := wp (.descriptor .attentionOut)
  let reg := region top wt ptr
  have hs := p.regs.sp.trans cs
  have hm := (Run.modelAt p.memory p.regs.sp).trans cm
  have stk : Musl.Fmt.Region m (word r 4) 280 := by
    rw [hs]
    exact ⟨g.window.readAt (k := 3720) (by decide) (by decide), g.window.writeAt (by decide) (by decide),
      fun a b _ _ => g.window.injective a b trivial trivial⟩
  have mr : Readable m (Scores.model r m) 264 := hm ▸ g.window.readAt (k := 888) (by decide) (by decide)
  have sep : Apart m (Scores.model r m) 264 (word r 4) 280 := by
    rw [hs,hm]; exact g.window.apartAt (k := 888) (k' := 3720) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rf := FFN.Incoming.refers (layer := i) stk mr sep
  have mm : Scores.model r ref = top - 888 := rf.model.trans hm
  have slot (f : ProvableZdr.Llama2c.RunState.Field) : memLoad m ((top - 888) + BitVec.ofNat 64 (136+f.offset)) 64 = ptr f := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact g.sInst.slot f
  have xb : memLoad ref (Scores.model r ref + 144) 64 = ptr .xb := by
    rw [mm,← hm]; exact (rf.fields 144 64 ⟨by decide,by decide⟩).trans (hm ▸ slot .xb)
  have xb2 : memLoad ref (Scores.model r ref + 152) 64 = ptr .xb2 := by
    rw [mm,← hm]; exact (rf.fields 152 64 ⟨by decide,by decide⟩).trans (hm ▸ slot .xb2)
  have att : Scores.table r ref = ptr .att := by
    unfold Scores.table; rw [mm,← hm]; exact (rf.fields 232 64 ⟨by decide,by decide⟩).trans (hm ▸ slot .att)
  have ob : memLoad m ((top-888) + 88) 64 = wt := by
    have h := g.wObj.table .attentionOut
    change memLoad m (top-888+32+56) 64 = wt at h
    via_slots h
  have wo : memLoad ref (Scores.model r ref + 88) 64 = wt := by
    rw [mm,← hm]; exact (rf.fields 88 64 ⟨by decide,by decide⟩).trans (hm ▸ ob)
  have x : memLoad ref (word r 4+264) 64 = ptr .x := by
    have fld := p.memory.fields 136 64 ⟨by decide,by decide⟩
    exact rf.residual.trans (p.regs.residual.trans (fld.symm.trans (cm ▸ slot .x)))
  have input : memLoad ref (word r 4+112) 64 = top - 712 := by
    rw [rf.ptr,p.regs.sp,p.memory.ptr,cm]; bv_omega
  have ql : Heads.Layer.qLayout r ref (ptr .xq) (ptr .xs) = layout top ptr := by
    unfold Heads.Layer.qLayout layout; rw [xb,input,hs]
  have mx : Heads.Layer.matrix r ref i file (ptr .xq) (ptr .xs) = mat top file wt ptr i := by
    unfold Heads.Layer.matrix mat ProvableZdr.Llama2c.MapWeights.slot
    rw [input,rf.offset,wo,xb2,hs,BitVec.add_comm (QKV.delta i)]; rfl
  let sl := FFN.Incoming.slotWrites r i
  have recorded : KeptBytes m ref sl := Slot.frame (word r 4) m (FFN.Incoming.slots r i)
  have slEq : sl = referenceAreas.map reg := by
    simp only [sl,reg,FFN.Incoming.slotWrites,FFN.Incoming.slots,referenceAreas,List.map_cons,List.map_nil,Slot.range,hs,region]
    stack_addr
  have sr (a : Slice) (ha : fits a) (h : referenceAreas.all (fun b => fits b && separate a b)) :
      Projection.Outside (reg a) sl := slEq ▸ outside g nz a referenceAreas ha h
  have gsQ := Quantize.Frozen.gsAddress.2
  have gsM := Matmul.Frozen.gsAddress
  have qSpace := (space g nz).after recorded (sr (.stack 712 16) (by decide) (by decide))
    (gsQ ▸ sr .group (by decide) (by decide))
  have mSpace := (kernel g nz hi).after recorded (sr (.stack 712 16) (by decide) (by decide))
    (restrictRow (rowWithin g hi) (sr .weight (by decide) (by decide)))
    (gsM ▸ sr .group (by decide) (by decide))
  let heads := Heads.Layer.writesFrom r ref pos 32 0
  let calls := Heads.Layer.callWrites (word r 4)
  let qw := (layout top ptr).writes
  let mw := (mat top file wt ptr i).writes
  have callEq : calls = setupWrites.map reg := by
    simp only [calls,reg,Heads.Layer.callWrites,setupWrites,List.map_cons,List.map_nil,hs,region]; stack_addr
  have qwEq : qw = quantWrites.map reg := by
    simp only [qw,reg,Quantization.Layout.writes,Quantization.Layout.bottom,layout,quantWrites,List.map_cons,List.map_nil,region]; stack_addr
  have tailEq : mw ++ [(ptr .x,16384)] = [.stack 3728 8,.stack 3848 120,.buffer .xb2 16384,.buffer .x 16384].map reg := by
    simp only [mw,mat,Projection.Matrix.writes,Projection.Matrix.bottom,reg,region,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,Weight.rows,Llama2c.releaseConfig]; stack_addr
  have keeps (a : Slice) (ha : fits a) (hd : projectedAreas.all (fun b => fits b && separate a b)) :
      Projection.Outside (reg a) heads ∧ Projection.Outside (reg a) calls ∧
      Projection.Outside (reg a) (Heads.Layer.beforeMatmul r ref pos (ptr .xq) (ptr .xs)) ∧
      Projection.Outside (reg a) (FFN.projectedWrites r ref pos i file (ptr .xq) (ptr .xs)) := by
    have all := outside g nz a projectedAreas ha hd
    have hHead := headsOutside g nz hp hs att xb (reg a) (fun w hw => all w (by simp only [projectedAreas,List.map_append,List.mem_append]; exact Or.inl (Or.inl hw)))
    have hCall : Projection.Outside (reg a) calls := by
      rw [callEq]; intro w hw; apply all w
      simp only [projectedAreas,List.map_append,List.mem_append]; exact Or.inl (Or.inr (Or.inl hw))
    have hBefore : Projection.Outside (reg a) (Heads.Layer.beforeMatmul r ref pos (ptr .xq) (ptr .xs)) := by
      intro w hw
      rcases List.mem_append.mp hw with h|h
      · exact hHead w h
      rcases List.mem_append.mp h with h|h
      · exact hCall w h
      rw [ql] at h
      apply all w
      change w ∈ qw at h; rw [qwEq] at h
      simp only [projectedAreas,List.map_append,List.mem_append]; exact Or.inl (Or.inr (Or.inr h))
    refine ⟨hHead,hCall,hBefore,?_⟩
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact hBefore w h
    rw [mx,x] at h
    change w ∈ mw ++ [(ptr .x,16384)] at h; rw [tailEq] at h
    apply all w; simp only [projectedAreas,List.map_append,List.mem_append]; exact Or.inr h
  have d := keeps (.stack 712 16) (by decide) (by decide)
  have gs := keeps .group (by decide) (by decide)
  have wtSafe := keeps .weight (by decide) (by decide)
  have descr := keeps (.stack 888 264) (by decide) (by decide)
  have dis (a b : Slice) (ha : fits a) (hb : fits b) (hd : separate a b) := (bounds g nz a b ha hb hd).2
  constructor
  · refine ⟨ql ▸ qSpace, ql ▸ d.1, gsQ ▸ gs.1, ql ▸ d.2.1, gsQ ▸ gs.2.1, ?_⟩
    rw [hs,ql]
    via_slots (outside g nz (.stack 3712 4) (.stack 3728 8 :: quantWrites) (by decide) (by decide))
  constructor
  · refine ⟨rf.cache,mx ▸ mSpace,rf.bound.trans (congrArg (BitVec.setWidth 32) p.regs.bound),
      mx ▸ d.2.2.1, mx ▸ restrictRow (rowWithin g hi) wtSafe.2.2.1, gsM ▸ gs.2.2.1,?_,?_,mm ▸ descr.2.2.1,
      mx ▸ recorded.readable (g.sRW .xb2 (nz _)).1,x ▸ recorded.readable (g.sRW .x (nz _)).1,
      x ▸ recorded.writable (g.sRW .x (nz _)).2.1,?_,?_⟩
    · rw [show word r 4 + 208 = top - BitVec.ofNat 64 3512 by rw [hs]; bv_omega]; exact (keeps (.stack 3512 8) (by decide) (by decide)).2.2.1
    · rw [show word r 4 + 192 = top - BitVec.ofNat 64 3528 by rw [hs]; bv_omega]; exact (keeps (.stack 3528 4) (by decide) (by decide)).2.2.1
    · rw [mx,x]; exact g.sDisjS .xb2 .x (by decide) (nz _) (nz _)
    · rw [hs,mx]; exact dis (.stack 3720 196) (.buffer .xb2 16384) (by decide) (by decide) (by decide)
  · refine ⟨?_,mm ▸ descr.2.2.2⟩
    rw [show word r 4 + 56 = top - BitVec.ofNat 64 3664 by rw [hs]; bv_omega]; exact (keeps (.stack 3664 8) (by decide) (by decide)).2.2.2

end FfnProject

/-- Reference quantizer, projector and FFN fields. -/
theorem ffnProject {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    ∀ i < 32, ∀ r m, Run.Shape a.call a.pos i r m a.writable →
      AttentionNorm.LayerWeights r m i → memLoad m (Entry.sp a.call + 44) 32 = BitVec.ofNat 32 i → v.geometryAt m →
      let ref := FFN.Incoming.reference r m i
      Heads.Layer.Quantizer r ref a.arrays.q a.arrays.s a.pos ∧
      Heads.Layer.Projector r ref a.pos i a.arrays.file a.arrays.q a.arrays.s ∧ FFN.Fields r ref a.pos i a.arrays.file a.arrays.q a.arrays.s := by
  intro a i hi r m shape _ _ gm
  let top := mainBase v.entry + 968
  have sel : word v.regs 4 = Alloc.sp (chatCaller v.entry) := v.selected.stack
  have cs : Entry.sp a.call = top - 3720 := by
    change Entry.sp (ForwardSite.call v.site v.regs v.store) = _
    unfold Entry.sp
    rw [ForwardSite.stack, sel, chatCaller_sp_eq]
    dsimp only [top]; bv_omega
  have cm : Entry.model a.call = top - 888 := by
    have arg : Entry.model a.call = memLoad v.store (word v.regs 4 + 24) 64 := by
      change Entry.model (ForwardSite.call v.site v.regs v.store) = _
      cases v.site <;> rfl
    rw [arg,sel,v.memory.transformer,chatTrObj_of_cut v.cut]
    change mainBase v.entry + 80 = (mainBase v.entry + 968) - 888
    bv_omega
  exact FfnProject.body gm (fun f => (owned f).1) shape cs cm hi
    (by change (ForwardSite.position v.site v.regs).toNat < 512; rw [v.selected.position]; exact v.limit)

end ProvableZdr.Llama2c.Parts.Forward

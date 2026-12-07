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

namespace HqNorm

/- A stack slice is indexed by its distance below the top of the chat window. -/
private inductive Slice
  | stack (depth bytes : Nat)
  | buffer (field : ProvableZdr.Llama2c.RunState.Field) (bytes : Nat)
  | group

private def region (top : BitVec 64) (ptr : ProvableZdr.Llama2c.RunState.Pointers) : Slice → Range
  | .stack d n => (top - BitVec.ofNat 64 d, n)
  | .buffer f n => (ptr f, n)
  | .group => (0x417324, 4)

private def fits : Slice → Bool
  | .stack d n => decide (d ≤ 32712 ∧ n ≤ d)
  | .buffer f n => decide ((f = .xb ∨ f = .xq ∨ f = .xs) ∧ n ≤ f.bytes)
  | .group => true

private def separate : Slice → Slice → Bool
  | .stack d n, .stack e k => decide (d + k ≤ e ∨ e + n ≤ d)
  | .buffer f _, .buffer h _ => decide (f ≠ h)
  | .group, .group => false
  | _, _ => true

variable {m : KernelData} {top file : BitVec 64}
  {wp : ProvableZdr.Llama2c.MapWeights.Allocation → BitVec 64} {ptr : ProvableZdr.Llama2c.RunState.Pointers}

private theorem bounds (g : ForwardZoneGeom m top file wp ptr)
    (q : ptr .xq ≠ 0) (s : ptr .xs ≠ 0)
    (a b : Slice) (ha : fits a) (hb : fits b) (dis : separate a b) :
    let x := region top ptr a
    let y := region top ptr b
    y.1.toNat + y.2 ≤ Memory.userLimit ∧ NumDisjoint x y := by
  have nz (f : ProvableZdr.Llama2c.RunState.Field) (h : f = .xb ∨ f = .xq ∨ f = .xs) : ptr f ≠ 0 := by
    rcases h with rfl | rfl | rfl
    · exact g.sChecked .xb rfl
    · exact q
    · exact s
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
      have h : (f = .xb ∨ f = .xq ∨ f = .xs) ∧ n ≤ f.bytes := of_decide_eq_true hb
      exact Nat.le_trans (Nat.add_le_add_left h.2 _) (g.sRW f (nz f h.1)).2.2
    | group => change 0x417324 + 4 ≤ Memory.userLimit; decide
  · cases a <;> cases b <;> simp only [region]
    all_goals simp only [fits, separate, decide_eq_true_eq, Bool.false_eq_true] at ha hb dis
    · rcases ha with ⟨a, an⟩; rcases hb with ⟨b, bn⟩
      unfold NumDisjoint
      dsimp only
      rw [g.window.at_ a, g.window.at_ b]
      have := g.window.low
      omega
    · exact NumDisjoint.within (win ha) (buf hb.2) (g.sDisjWin _ (nz _ hb.1)).symm
    · exact NumDisjoint.within (win ha) ⟨Nat.le_refl _, Nat.le_refl _⟩ gs.symm
    · exact NumDisjoint.within (buf ha.2) (win hb) (g.sDisjWin _ (nz _ ha.1))
    · exact NumDisjoint.within (buf ha.2) (buf hb.2) (g.sDisjS _ _ dis (nz _ ha.1) (nz _ hb.1))
    · exact NumDisjoint.within (buf ha.2) ⟨Nat.le_refl _, Nat.le_refl _⟩ (g.sDisjGs _ (nz _ ha.1))
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (win hb) gs
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (buf hb.2) (g.sDisjGs _ (nz _ hb.1)).symm

private theorem outside (g : ForwardZoneGeom m top file wp ptr)
    (q : ptr .xq ≠ 0) (s : ptr .xs ≠ 0)
    (a : Slice) (ws : List Slice) (ha : fits a)
    (hw : ws.all (fun b => fits b && separate a b)) :
    Projection.Outside (region top ptr a) (ws.map (region top ptr)) := by
  intro w mem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
  obtain ⟨fit, dis⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw b hb)
  exact bounds g q s a b ha fit dis

private def bodyWrites : List Slice :=
  [.stack 3812 12, .stack 3792 4, .buffer .xq 4096, .buffer .xs 256]

private def normWrites : List Slice :=
  [.stack 3688 4, .stack 3696 4, .stack 3704 8, .stack 3712 8, .stack 3656 4,
   .stack 3728 8, .buffer .xb 16384]

private def prepWrites : List Slice :=
  [.stack 3704 8, .stack 3576 8, .stack 3520 8, .stack 3536 8,
   .stack 3464 8, .stack 3560 8, .stack 3528 4, .stack 3524 4]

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
theorem attNormConsts_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Readable m AttentionNorm.epsilon 4 ∧ Readable m AttentionNorm.one 4 :=
  ⟨roAddr_in_bounds ro _ 4 (by decide +kernel), roAddr_in_bounds ro _ 4 (by decide +kernel)⟩
theorem quantizeContBelow_cg :
    (Img.place_quantize.pc Img.Fn.quantize.code 53).toNat < Memory.userLimit := by
  unfold Memory.userLimit; decide +kernel

private def layout (top : BitVec 64) (ptr : ProvableZdr.Llama2c.RunState.Pointers) : Quantization.Layout :=
  ⟨top - 3720, ptr .xb, top - 712, ptr .xq, ptr .xs, 4096⟩

local macro "via_slots " e:term : tactic => `(tactic|
  simpa only [image_code, layout, Quantization.Layout.buffers, Quantization.Layout.bottom, Quantization.Layout.writes,
    Quantize.Buffers.writes, region, bodyWrites, prepWrites, normWrites, setupWrites, quantWrites,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, Nat.reduceDiv, Nat.reduceMul,
    BitVec.reduceOfNat, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    using $e)

private theorem space (g : ForwardZoneGeom m top file wp ptr) (q : ptr .xq ≠ 0) (s : ptr .xs ≠ 0) :
    Quantization.Space Img.image.code Img.place_quantize m (layout top ptr) := by
  have small (d : Nat) (hd : d ≤ 32712) := g.window.at_ hd
  have low := g.window.low
  have gs : Quantize.groupSize Img.place_quantize = 0x417324 := Quantize.Frozen.gsAddress.2
  have slot (f : ProvableZdr.Llama2c.RunState.Field) := g.sInst.slot f
  have apart (a b : Slice) (ha : fits a) (hb : fits b) (hd : separate a b) :=
    (bounds g q s a b ha hb hd).2
  have body (a : Slice) (ha : fits a) (hw : bodyWrites.all (fun b => fits b && separate a b)) :=
    outside g q s a bodyWrites ha hw
  refine ⟨⟨Or.inl rfl, ?_, ?_, ?_, (g.sRW .xb (g.sChecked .xb rfl)).1,
    (g.sRW .xq q).2.1, ?_, g.window.readAt (k := 712) (by decide) (by decide), ?_, ?_,
    gs ▸ g.gs.1, gs ▸ g.gs.2, ?_, ?_, ?_, ?_, g.window.injective, roundfReads_of_rodata g.rodata,
    quantizeContBelow_cg⟩, quantizeConstants_of_rodata g.rodata, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := small 3800 (by decide)
    have h' : 12 ≤ (top - BitVec.ofNat 64 3800).toNat := by omega
    via_slots h'
  · via_slots (g.window.readAt (k := 3812) (n := 28) (by decide) (by decide))
  · via_slots (g.window.writeAt (k := 3812) (n := 28) (by decide) (by decide))
  · apply (g.sRW .xs s).2.1.sub (Nat.le_refl _)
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

private theorem inputs {r : Regs} {c : Call} {pos token : Nat}
    (g : ForwardZoneGeom m top file wp ptr) (q : ptr .xq ≠ 0) (s : ptr .xs ≠ 0)
    (start : Entry.Started c r m pos token) (weights : AttentionNorm.LayerWeights r m 0)
    (sp : Entry.sp c = top - 3720) (tr : Entry.model c = top - 888)
    (x : Entry.x c = ptr .x) (out : word r 3 = ptr .xb) (limit : pos < 512) :
    AttentionNorm.Input r m ∧ AttentionNorm.QuantInput r m pos (ptr .xq) (ptr .xs) := by
  have regSp := start.registers.sp.trans sp
  have regX := start.registers.x.trans x
  have stack (n : Nat) (hn : n ≤ 3720) : Musl.Fmt.Region m (top - 3720) n :=
    ⟨g.window.readAt (k := 3720) (by decide) (by omega),
     g.window.writeAt (k := 3720) (by decide) hn,
     fun a b _ _ => g.window.injective a b trivial trivial⟩
  have loc := start.locals (sp ▸ stack 368 (by decide))
  have model : QKV.model r m = top - 888 := by
    unfold QKV.model
    rw [start.registers.sp]
    exact loc.model.trans tr
  have row : word r 12 + word r 10 = file + 256 := by
    rw [weights.row, model]
    have h := g.wObj.rmsAtt
    change memLoad m (top - 888 + 32 + 16) 64 = file + 256 at h
    rw [show top - 888 + 48 = top - 888 + 32 + 16 by bv_omega, h]
    simp
  have rowFit : Within (file + 256, 16384) (file, Spec.Llama2c.ckptLen) := by
    have a := toNat_add_ofNat g.fileRead.1 (show 256 < Spec.Llama2c.ckptLen by decide)
    unfold Within
    dsimp only
    have sz : 256 + 16384 ≤ Spec.Llama2c.ckptLen := by decide
    rw [show (file + 256).toNat = file.toNat + 256 from a]
    omega
  have xb := g.sChecked .xb rfl
  have xLive := g.sChecked .x rfl
  have low := g.window.low
  have sn : (top - 3720).toNat = top.toNat - 3720 := g.window.at_ (k := 3720) (by decide)
  have desc : memLoad m (word r 4 + 112) 64 = top - 712 := by
    rw [start.registers.sp, loc.input, tr]
    bv_omega
  have lay : AttentionNorm.quantLayout r m (ptr .xq) (ptr .xs) = layout top ptr := by
    unfold AttentionNorm.quantLayout layout
    rw [out, desc, regSp]
  have norm : AttentionNorm.normWrites r = normWrites.map (region top ptr) := by
    simp only [AttentionNorm.normWrites, AttentionNorm.writes, AttentionNorm.savedSlots, regSp, out,
      normWrites, region, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    stack_addr
  have prep : AttentionNorm.preparedWrites r pos = (normWrites ++ prepWrites).map (region top ptr) := by
    simp only [AttentionNorm.preparedWrites, norm, List.map_append, AttentionNorm.prepSlots,
      prepWrites, regSp, List.map_cons, List.map_nil, Slot.range, region]
    stack_addr
  have setup : AttentionNorm.setupWrites (word r 4) = setupWrites.map (region top ptr) := by
    simp only [AttentionNorm.setupWrites, regSp, setupWrites, region, List.map_cons, List.map_nil]
    stack_addr
  have quant : (AttentionNorm.quantLayout r m (ptr .xq) (ptr .xs)).writes = quantWrites.map (region top ptr) := by
    rw [lay]
    simp only [layout, Quantization.Layout.writes, Quantization.Layout.bottom, quantWrites,
      List.map_cons, List.map_nil, region]
    stack_addr
  have keep (off n : Nat) (ws : List Slice) (hoff : off ≤ 3720)
      (fit : fits (.stack (3720-off) n))
      (dis : ws.all (fun b => fits b && separate (.stack (3720-off) n) b)) :
      Projection.Outside (word r 4 + BitVec.ofNat 64 off, n) (ws.map (region top ptr)) := by
    have sub : top - 3720 + BitVec.ofNat 64 off = top - BitVec.ofNat 64 (3720-off) := by
      have eq : BitVec.ofNat 64 (3720-off) + BitVec.ofNat 64 off = 3720 := by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel hoff]; rfl
      bv_omega
    rw [regSp, sub]
    exact outside g q s _ _ fit dis
  constructor
  · refine ⟨⟨regSp ▸ stack 68 (by decide), by rw [regSp]; omega, ?_, ?_, g.window.injective⟩,
      (attNormConsts_of_rodata g.rodata).1, (attNormConsts_of_rodata g.rodata).2,
      regSp ▸ (stack 96 (by decide)).read, start.registers.sp ▸ loc.dim,
      by rw [start.registers.bound]; rfl, regX ▸ (g.sRW .x xLive).1,
      row ▸ g.fileRead.sub rowFit.1 rowFit.2, out ▸ (g.sRW .xb xb).2.1,
      ?_, ?_, ?_⟩
    · rw [regSp]; via_slots (g.window.readAt (k := 3728) (n := 8) (by decide) (by decide))
    · rw [regSp]; via_slots (g.window.writeAt (k := 3728) (n := 8) (by decide) (by decide))
    · rw [row, out]
      exact NumDisjoint.within rowFit ⟨Nat.le_refl _, Nat.le_refl _⟩ (g.sDisjFile .xb xb).symm
    · rw [regX, out]; exact g.sDisjS .x .xb (by decide) xLive xb
    · rw [regSp, out]
      via_slots ((bounds g q s (.stack 3628 4) (.buffer .xb 16384) (by decide) (by decide) (by decide)).2)
  · refine ⟨regSp ▸ stack 276 (by decide), limit, start.registers.position,
      start.registers.sp ▸ loc.position, ?_, start.registers.sp ▸ loc.count, ?_, ?_, ?_,
      lay ▸ space g q s, ?_, ?_, ?_, by rw [start.registers.width]; rfl, ?_⟩
    · rw [prep, setup, quant, ← List.map_append, ← List.map_append]
      exact keep 76 4 _ (by decide) (by decide) (by decide)
    · rw [norm]; exact keep 88 4 _ (by decide) (by decide) (by decide)
    · rw [norm]; exact keep 92 4 _ (by decide) (by decide) (by decide)
    · rw [prep]; exact keep 112 8 _ (by decide) (by decide) (by decide)
    · rw [lay, prep, setup, ← List.map_append]
      exact outside g q s (.stack 712 16) _ (by decide) (by decide)
    · rw [Quantize.Frozen.gsAddress.2, prep, setup, ← List.map_append]
      exact outside g q s .group _ (by decide) (by decide)
    · intro i bits hi
      rw [setup, quant, ← List.map_append]
      apply keep
      all_goals
        simp only [AttentionNorm.fieldOffsets, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
        rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    · have ret : [(word r 4 - 8, 8)] = [Slice.stack 3728 8].map (region top ptr) := by
        rw [regSp]; simp only [List.map_cons, List.map_nil, region]; stack_addr
      rw [ret, quant, ← List.map_append]
      exact keep 8 4 _ (by decide) (by decide) (by decide)

end HqNorm

/-- Layer-zero attention normalization and xq quantization. -/
theorem hqNorm {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (q : v.buffers.q ≠ 0) (sc : v.buffers.s ≠ 0) (null : v.buffers.hq = 0 ∨ v.buffers.hs = 0) :
    let a := v.activation
    ∀ r m, Entry.Started a.call r m a.pos a.token → KeptBytes a.call.mem m (Entry.writes a.call a.pos) →
      AttentionNorm.LayerWeights r m 0 → v.geometryAt m →
      AttentionNorm.Input r m ∧ AttentionNorm.QuantInput r m a.pos a.arrays.q a.arrays.s := by
  dsimp only
  intro r m start _ weights gm
  let base := mainBase v.entry
  let top := base + 968
  let tr := base + 80
  let ptr (f : ProvableZdr.Llama2c.RunState.Field) := memLoad v.store ((tr + 136) + BitVec.ofNat 64 f.offset) 64
  let c := v.activation.call
  have win : Window v.store top 32712 56 := geo.window
  have sp : word v.regs 4 = top - 3352 := v.selected.stack.trans (chatCaller_sp_eq v.entry)
  have model : Entry.model c = tr := by
    change memLoad v.store (word v.regs 4 + 24) 64 = tr
    rw [v.selected.stack]
    exact v.memory.transformer.trans (chatTrObj_of_cut v.cut)
  have trAddr : tr = top - 888 := by dsimp only [tr, top]; bv_omega
  have frameSp : Entry.sp c = top - 3720 := by
    change (ForwardSite.call v.site v.regs v.store).rsp - 360 = _
    rw [ForwardSite.stack, sp]
    bv_omega
  have afterPush (d : Nat) (h : d ≤ 888) (len : 8 ≤ d) :
      memLoad c.mem (top - BitVec.ofNat 64 d) 64 = memLoad v.store (top - BitVec.ofNat 64 d) 64 := by
    change memLoad (memStore v.store (word v.regs 4 - 8) (ForwardSite.pc v.site)) _ 64 = _
    rw [sp, show top - 3352 - 8 = top - BitVec.ofNat 64 3360 by bv_omega]
    exact Musl.Fmt.load_store_apart' _ (win.readAt (k := d) (by omega) (by omega))
      (win.apartAt (k := d) (k' := 3360) (by omega) (by decide) (by omega)
        (by decide) (Or.inr (by omega)))
  have x : Entry.x c = ptr .x := by
    unfold Entry.x
    rw [model]
    change memLoad c.mem (tr + 136) 64 = memLoad v.store (tr + 136 + 0) 64
    rw [show tr + 136 + 0 = tr + 136 by bv_omega, trAddr, show top - 888 + 136 = top - BitVec.ofNat 64 752 by bv_omega]
    exact afterPush 752 (by decide) (by decide)
  have xb : word r 3 = ptr .xb := by
    rw [start.registers.out]
    change memLoad c.mem (Entry.model c + 144) 64 = memLoad v.store (tr + 136 + 8) 64
    rw [model, trAddr, show top - 888 + 136 + 8 = top - 888 + 144 by bv_omega,
      show top - 888 + 144 = top - BitVec.ofNat 64 744 by bv_omega]
    exact afterPush 744 (by decide) (by decide)
  exact HqNorm.inputs gm q sc start weights frameSp (model.trans trAddr) x xb
    (by change (ForwardSite.position v.site v.regs).toNat < 512; rw [v.selected.position]; exact v.limit)

end ProvableZdr.Llama2c.Parts.Forward

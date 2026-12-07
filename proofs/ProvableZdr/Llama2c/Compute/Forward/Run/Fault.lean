import ProvableZdr.Llama2c.Compute.Forward.Quantization.Fault
import ProvableZdr.Llama2c.Compute.Forward.Run.Contract
import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill.Contract

namespace ProvableZdr.Llama2c.Compute.Forward.Run

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection (Outside)

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

/-- Reduced `AttentionNorm.QuantInput` when `q = 0 ∨ s = 0`: drops post-quantize
    survival clauses (`keepPosition`, `keepFields`, `headWidth`, `keepWidth`) and
    uses `Quantization.FaultSpace`. -/
structure QuantFaultInput (v : Regs) (m : KernelData) (pos : Nat) (q s : BitVec 64) : Prop where
  stack : Musl.Fmt.Region m (word v 4) 276
  count : memLoad m (word v 4 + 88) 32 = BitVec.ofNat 32 (pos + 1)
  countApart : Outside (word v 4 + 88, 4) (AttentionNorm.normWrites v)
  dimApart : Outside (word v 4 + 92, 4) (AttentionNorm.normWrites v)
  ptrApart : Outside (word v 4 + 112, 8) (AttentionNorm.preparedWrites v pos)
  space : Quantization.FaultSpace img.code Img.place_quantize m (AttentionNorm.quantLayout v m q s)
  descriptor : Outside ((AttentionNorm.quantLayout v m q s).descriptor, 16)
    (AttentionNorm.preparedWrites v pos ++ AttentionNorm.setupWrites (word v 4))
  group : Outside (Quantize.groupSize Img.place_quantize, 4)
    (AttentionNorm.preparedWrites v pos ++ AttentionNorm.setupWrites (word v 4))
  null : q = 0 ∨ s = 0

private theorem QuantFaultInput.of_held {v w m pos q s} (u : QuantFaultInput v m pos q s)
    (r : AttentionNorm.Held v w) : QuantFaultInput w m pos q s := by
  refine ⟨r.sp.symm ▸ u.stack, r.sp.symm ▸ u.count, ?_, ?_, ?_,
    (r.layout m q s).symm ▸ u.space, ?_, ?_, u.null⟩
  · rw [r.sameNormWrites, r.sp]; exact u.countApart
  · rw [r.sameNormWrites, r.sp]; exact u.dimApart
  · rw [r.samePreparedWrites, r.sp]; exact u.ptrApart
  · rw [r.layout, r.samePreparedWrites, r.sp]; exact u.descriptor
  · rw [r.samePreparedWrites, r.sp]; exact u.group

/-- Layer-0 attention RMSNorm + QKV quantization fault path (`b7 → b27 → quantize` fault). -/
theorem attentionNormQuantFault {v m pos q s} (p : AttentionNorm.Input v m)
    (u : QuantFaultInput v m pos q s) (mx : MxcsrMasked v) :
    ∃ (site : Quantize.NullStore) (n : Nat) (th : Thread KernelData) (W : List Range),
      n ≤ 34433 ∧
      StepsN img n (atBlock 7 (b7 π) v m) th ∧
      KeptBytes m th.cursor.store W ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData),
        (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 ((th.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((th.withStack frames).withStore k) site.indexReg 0 := by
  have rd := (⟨by decide, by decide⟩ : Fits 92 4 96).read p.stack
  obtain ⟨a0, ⟨n0, hn0, scan⟩, live0⟩ :=
    RMSNorm.reduce RMSNorm.Root.lookup .attention (v := v) (m := m) ⟨rd, p.dim⟩ (fun h => by cases h) mx p.x
  have r0 := AttentionNorm.Held.ofLive live0
  have p1 := p.of_held r0
  have u1 := u.of_held r0
  have mx1 := r0.kept.masked mx
  obtain ⟨a, k, ⟨n1, hn1, norm⟩, r, _, f⟩ := AttentionNorm.normalize p1 mx1
  have inj := p1.call.injective
  have read (i bits : Nat) (fit : Fits i (bits / 8) 276) := fit.read u1.stack.read
  have dim : memLoad k (word a 4 + 92) 32 = 4096 := by
    rw [r.sp]
    exact (f.load_disj (a := word a0 4 + 92) (n := 32) inj (read 92 32 ⟨by decide, by decide⟩).1
      u1.dimApart).trans p1.dim
  have count : memLoad k (word a 4 + 88) 32 = BitVec.ofNat 32 (pos + 1) := by
    rw [r.sp]
    exact (f.load_disj (a := word a0 4 + 88) (n := 32) inj (read 88 32 ⟨by decide, by decide⟩).1
      u1.countApart).trans u1.count
  have stk : Musl.Fmt.Region k (word a 4) 264 := by
    rw [r.sp]; simpa using (u1.stack.ofSpace f.space).sub 0 264 (by decide) (by decide)
  obtain ⟨b, ⟨n2, hn2, prep⟩, rb, g⟩ := AttentionNorm.prepare stk dim count
  let t := Slot.record (word a 4) k (AttentionNorm.prepSlots a pos)
  have sp := rb.sp.trans r.sp
  have ranges : (AttentionNorm.prepSlots a pos).map (Slot.range (word a 4)) =
      (AttentionNorm.prepSlots a0 pos).map (Slot.range (word a0 4)) := by
    rw [r.sp]; rfl
  rw [ranges] at g
  have frame : KeptBytes m t (AttentionNorm.preparedWrites a0 pos) := f.trans g
  have ptr : Quantization.Site.qkv.descriptor b t = memLoad m (word a0 4 + 112) 64 := by
    change memLoad t (word b 4 + 112) 64 = _
    rw [sp]
    exact frame.load_disj inj (read 112 64 ⟨by decide, by decide⟩).1 u1.ptrApart
  have dst := rb.out.trans r.kept.1
  have layout : Quantization.Site.qkv.layout b t q s = AttentionNorm.quantLayout a0 m q s := by
    change (⟨word b 4, word b 3, Quantization.Site.qkv.descriptor b t, q, s, 4096⟩ : Quantization.Layout) = _
    rw [sp, dst, ptr]; rfl
  have spill : Quantization.Site.qkv.setupWrites b = AttentionNorm.setupWrites (word a0 4) := by
    change AttentionNorm.setupWrites (word b 4) = _; rw [sp]
  have wr := frame.writable (u1.stack.writeAt 8 4 (by decide) (by decide))
  have ready : Quantization.Setup .qkv b t :=
    ⟨sp.symm ▸ frame.readable u1.stack.read,
     by change (word b 12).setWidth 32 = 4096; rw [rb.dim]; rfl,
     fun _ => sp.symm ▸ wr,
     fun h => by cases h⟩
  obtain ⟨site, n3, th, hn3, faultPath, hFrame, atSite⟩ := Quantization.fault .qkv ready
    (layout.symm ▸ u1.space.after frame
      (fun _ hx => u1.descriptor _ (List.mem_append_left _ hx))
      (fun _ hx => u1.group _ (List.mem_append_left _ hx)))
    (by rw [ptr, spill]; exact fun _ hx => u1.descriptor _ (List.mem_append_right _ hx))
    (by rw [spill]; exact fun _ hx => u1.group _ (List.mem_append_right _ hx))
    (MxcsrMasked.of_saved (rb.controls.trans r.kept.2.2.2.2.2.2) mx1)
    u1.null
  exact ⟨site, ((n0 + n1) + n2) + n3, th, _, by omega,
    ((scan.trans norm).trans prep).trans faultPath, frame.trans hFrame, atSite⟩

/-- Minimal caller-side precondition for `forward` to fault at layer 0's QKV `quantize`
    (`xq.q = 0 ∨ xq.s = 0`). Touches only `Entry` + layer-0 attention RMSNorm + `&s->xq`. -/
structure XqFaultPre (c : Call) (pos token : Nat) (q scales : BitVec 64) : Prop where
  entry : Entry.CopyInput c pos token
  position : pos < 512
  control : Rope.Powf.DefaultControl c.args
  stackApart : Outside (Entry.sp c, 368) (Entry.copyWrites c)
  modelApart : Outside (Entry.model c, 264) (Entry.writes c pos)
  layer0 : ∀ v m, Entry.Started c v m pos token → KeptBytes c.mem m (Entry.writes c pos) →
    AttentionNorm.Input v m ∧ QuantFaultInput v m pos q scales

/-- When `xq.q = 0 ∨ xq.s = 0`, `forward` faults in layer 0's QKV `quantize` within 100,071 steps. -/
theorem forwardXqFault {c pos token q scales} (p : XqFaultPre c pos token q scales) :
    ∃ (site : Quantize.NullStore) (n : Nat) (u : Thread KernelData) (W : List Range),
      n ≤ 100071 ∧
      StepsN img n (atBlock 0 (b0 π) c.args c.mem) u ∧
      KeptBytes c.mem u.cursor.store W ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData),
        (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) site.indexReg 0 := by
  have away : Outside (Entry.model c, 264) (Entry.copyWrites c) := by
    intro z hz
    exact p.modelApart z (by simp only [Entry.writes, List.mem_append]; exact Or.inl (Or.inr hz))
  obtain ⟨v, m, ⟨n0, hn0, entryPath⟩, r, ew⟩ :=
    Entry.run p.entry p.position p.stackApart away p.control
  obtain ⟨normIn, quantIn⟩ := p.layer0 v m r ew
  have mx : MxcsrMasked v :=
    Rope.maskedControl ((congrArg Prod.snd r.registers.controls).trans p.control)
  obtain ⟨site, n1, u, W1, hn1, faultPath, fw, atSite⟩ := attentionNormQuantFault normIn quantIn mx
  exact ⟨site, n0 + n1, u, _, by omega, entryPath.trans faultPath, ew.trans fw, atSite⟩

/-- Descriptor and global-group protection needed for the `FFN.Incoming` prefix up to
    block 138 (`Quantization.Site.down`), without referencing `downMatrix` / `hq` / `hs`. -/
structure DownFaultProtect (v : Regs) (m : KernelData) (layer : Nat) (file q s : BitVec 64)
    (W : List Range) : Prop where
  desc : Outside (memLoad m (word v 4 + 112) 64, 16) W
  hidden : Outside (memLoad m (word v 4 + 224) 64, 16) W
  group : Outside (Matmul.groupSize Img.place_matmul, 4) W
  quantGroup : Outside (Quantize.groupSize Img.place_quantize, 4) W
  projection : Outside ((Heads.Layer.matrix v m layer file q s).weightDesc, 16) W
  pair : ∀ site, Outside ((FFN.mat site v m layer file q s).weightDesc, 16) W

/-- Reduced `FFN.DownInput` when `hq = 0 ∨ hs = 0`: drops post-quantize `saved` and uses
    `Quantization.FaultSpace`. -/
structure DownFaultInput (v : Regs) (m : KernelData) (hq hs : BitVec 64) (W : List Range) : Prop where
  space : Quantization.FaultSpace img.code Img.place_quantize m (FFN.downLayout v m hq hs)
  ptr : Outside (word v 4 + 224, 8) W
  count : Outside (word v 4 + 272, 4) W
  desc : Outside ((FFN.downLayout v m hq hs).descriptor, 16) W
  group : Outside (Quantize.groupSize Img.place_quantize, 4) W
  descCall : Outside ((FFN.downLayout v m hq hs).descriptor, 16) (Heads.Layer.callWrites (word v 4))
  groupCall : Outside (Quantize.groupSize Img.place_quantize, 4) (Heads.Layer.callWrites (word v 4))
  null : hq = 0 ∨ hs = 0

/-- The `hq`/`hs`-free prefix of `FFN.Incoming.Body` plus `DownFaultInput` at block 138. -/
structure DownFaultBody (v : Regs) (m : KernelData) (pos layer : Nat)
    (file q s hq hs : BitVec 64) : Prop where
  quant : Heads.Layer.Quantizer v m q s pos
  projection : Heads.Layer.Projector v m pos layer file q s
  fields : FFN.Fields v m pos layer file q s
  normalization : FFN.ScaleInput v m pos layer file q s
  quantFields : FFN.QuantFields v m pos layer file q s
  matrices : FFN.Matrices v m layer file q s (FFN.hiddenWrites v m pos layer file q s)
  activation : SwiGLU.ProductSpace v m (FFN.mat .gate v m layer file q s) (FFN.mat .up v m layer file q s)
  count : Outside (word v 4 + 248, 8) (FFN.hiddenWrites v m pos layer file q s)
  down : DownFaultInput v m hq hs (FFN.activatedWrites v m pos layer file q s)

/-- Incoming layer-0 FFN layout for the `hq = 0 ∨ hs = 0` fault branch. -/
structure DownFaultLayout (v : Regs) (m : KernelData) (layer pos : Nat)
    (file q s hq hs : BitVec 64) : Prop where
  body : DownFaultBody v (FFN.Incoming.reference v m layer) pos layer file q s hq hs
  protect : DownFaultProtect v (FFN.Incoming.reference v m layer) layer file q s
    (FFN.Incoming.slotWrites v layer ++ AttentionNorm.toHeadWrites v m layer pos file q s)
  keep : ∀ i bits, (i, bits) ∈ FFN.Incoming.stable →
    Outside (word v 4 + BitVec.ofNat 64 i, bits / 8)
      (AttentionNorm.toHeadWrites v m layer pos file q s)
  apart : Apart m (Scores.model v m) 264 (word v 4) 280

private theorem projectorAfter {v a m n pos layer file q s W}
    (r : FFN.Incoming.View v a m n) (f : KeptBytes m n W)
    (p : Heads.Layer.Projector v m pos layer file q s)
    (lock : DownFaultProtect v m layer file q s W) :
    Heads.Layer.Projector a n pos layer file q s := by
  refine ⟨(r.slot 128 64 (by decide)).trans p.cacheLayer, ?_,
    (r.slot 192 32 (by decide)).trans p.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [r.matrix, r.beforeMatmul, r.x]
  all_goals try simp only [r.model, r.sp]
  · exact p.kernel.after f lock.desc lock.projection lock.group
  · exact p.inputDesc
  · exact p.weights
  · exact p.group
  · exact p.layerSlot
  · exact p.boundSlot
  · exact p.descriptor
  · exact f.readable p.projected
  · exact f.readable p.x
  · exact f.writable p.write
  · exact p.separate
  · exact p.stackApart

private theorem matricesAfter {v a m n layer file q s span W}
    (r : FFN.Incoming.View v a m n) (f : KeptBytes m n W)
    (p : FFN.Matrices v m layer file q s span)
    (lock : DownFaultProtect v m layer file q s W) :
    FFN.Matrices a n layer file q s span := by
  refine ⟨(r.slot 272 32 (by decide)).trans p.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    p.group, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [r.ptr, r.mat]
  all_goals try simp only [r.model, r.sp]
  · exact p.modelSlot
  · exact p.offsetSlot
  · exact p.countSlot
  · exact p.model
  · exact p.spillModel
  · exact fun site => (p.forEach site).after f lock.desc (lock.pair site) lock.group
  · exact p.desc
  · exact p.weights
  · exact p.gateInput
  · exact p.gateWeights
  · exact p.gateGroup
  · exact p.upModel
  · exact p.upInput
  · exact p.upWeights
  · exact p.upGroup
  · exact p.stackApart

private theorem DownFaultInput.after {v a m n hq hs span W}
    (p : DownFaultInput v m hq hs span) (r : FFN.Incoming.View v a m n) (f : KeptBytes m n W)
    (hidden : Outside (memLoad m (word v 4 + 224) 64, 16) W)
    (quantGroup : Outside (Quantize.groupSize Img.place_quantize, 4) W) :
    DownFaultInput a n hq hs span := by
  constructor <;> first | simp only [r.downLayout, r.sp] | skip
  · exact p.space.after f hidden quantGroup
  · exact p.ptr
  · exact p.count
  · exact p.desc
  · exact p.group
  · exact p.descCall
  · exact p.groupCall
  · exact p.null

private theorem DownFaultBody.after {v a m n pos layer file q s hq hs W}
    (p : DownFaultBody v m pos layer file q s hq hs) (r : FFN.Incoming.View v a m n)
    (f : KeptBytes m n W) (lock : DownFaultProtect v m layer file q s W) :
    DownFaultBody a n pos layer file q s hq hs := by
  refine ⟨FFN.Incoming.quantizer r f p.quant lock.desc lock.quantGroup,
    projectorAfter r f p.projection lock, FFN.Incoming.fields r p.fields,
    FFN.Incoming.scale r f p.normalization, FFN.Incoming.quantFields r p.quantFields,
    ?_, ?_, ?_, ?_⟩
  · rw [r.hidden]; exact matricesAfter r f p.matrices lock
  · rw [r.mat, r.mat]; exact FFN.Incoming.activation r f p.activation
  · rw [r.sp, r.hidden]; exact p.count
  · rw [r.activated]; exact p.down.after r f lock.hidden lock.quantGroup

/-- From head 0 (`b46`), run attention, FFN norm/quantize/gate/up/SwiGLU (`FFN.activateWithSpill`),
    and fault in `Quantization.Site.down` (`b138 → quantize`) when `hq = 0 ∨ hs = 0`. -/
theorem ffnDownQuantFault {cost : Nat}
    (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale hq hs} (p : FFN.LayerInput v m pos layer file q scale)
    (d : DownFaultInput v m hq hs (FFN.activatedWrites v m pos layer file q scale)) :
    ∃ (site : Quantize.NullStore) (n : Nat) (th : Thread KernelData) (W : List Range),
      n ≤ 32 * Heads.Layer.costPerHead cost pos + 215531924 ∧
      StepsN img n (atBlock 46 (b46 π) v m) th ∧
      KeptBytes m th.cursor.store W ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData),
        (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 ((th.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((th.withStack frames).withStore k) site.indexReg 0 := by
  obtain ⟨a, k, ⟨n0, hn0, act⟩, r, f, _⟩ := FFN.activateWithSpill fill p.heads p.outer p.quant
    p.projection p.fields p.normalization p.quantFields p.matrices p.activation p.count
  let site := Quantization.Site.down
  have read (i len : Nat) (fit : Fits i len 280) := fit.read p.outer.stack
  have ptr : site.descriptor a k = memLoad m (word v 4 + 224) 64 := by
    change memLoad k (word a 4 + 224) 64 = _
    rw [r.sp]
    exact f.load_disj (a := word v 4 + 224) (n := 64) p.projection.kernel.injective
      (read 224 8 ⟨by decide, by decide⟩).1 d.ptr
  have hidden : site.lengthArg a k = 11008 := by
    change memLoad k (word a 4 + 272) 32 = _
    rw [r.sp]
    exact (f.load_disj (a := word v 4 + 272) (n := 32) p.projection.kernel.injective
      (read 272 4 ⟨by decide, by decide⟩).1 d.count).trans p.matrices.count
  have layout : site.layout a k hq hs = FFN.downLayout v m hq hs := by
    change (⟨word a 4, word a 5, site.descriptor a k, hq, hs, 11008⟩ : Quantization.Layout) = _
    rw [r.sp, r.gate, ptr]; rfl
  have spill : site.setupWrites a = Heads.Layer.callWrites (word v 4) := by
    change Heads.Layer.callWrites (word a 4) = _; rw [r.sp]
  have wr := f.writable ((⟨by decide, by decide⟩ : Fits 8 4 168).write p.heads.initial.setup.addr.stack.write)
  have pre : Quantization.Setup site a k :=
    ⟨by rw [r.sp]; simpa using f.readable (read 0 276 ⟨by decide, by decide⟩),
     hidden, fun _ => r.sp.symm ▸ wr,
     fun h => by change Quantization.Site.down = .attentionOut at h; contradiction⟩
  obtain ⟨ns, n1, th, hn1, faultPath, hFrame, atSite⟩ := Quantization.fault site pre
    (layout.symm ▸ d.space.after f d.desc d.group)
    (by rw [ptr, spill]; exact d.descCall)
    (by rw [spill]; exact d.groupCall)
    (MxcsrMasked.of_saved r.controls (Rope.maskedControl p.heads.initial.setup.controls))
    d.null
  exact ⟨ns, n0 + n1, th, _, by omega, act.trans faultPath, f.trans hFrame, atSite⟩

/-- Minimal caller-side precondition for `forward` to fault at layer 0's FFN-down `quantize`
    (`xq` valid, `hq.q = 0 ∨ hq.s = 0`). Reuses `Entry`, `AttentionNorm.toHeads`, `Heads.fromCache`,
    and `FFN.activateWithSpill`; requires no `hq` writability, no layers `1..31`, and no classifier. -/
structure HqFaultPre (c : Call) (pos token : Nat) (file q scales hq hs : BitVec 64) : Prop where
  entry : Entry.CopyInput c pos token
  position : pos < 512
  control : Rope.Powf.DefaultControl c.args
  stackApart : Outside (Entry.sp c, 368) (Entry.copyWrites c)
  modelApart : Outside (Entry.model c, 264) (Entry.writes c pos)
  layer0 : ∀ v m, Entry.Started c v m pos token → KeptBytes c.mem m (Entry.writes c pos) →
    AttentionNorm.LayerWeights v m 0 →
    AttentionNorm.Input v m ∧
    AttentionNorm.QuantInput v m pos q scales ∧
    AttentionNorm.HeadLayout v m 0 pos file q scales ∧
    Heads.Data v m 0 pos file q scales ∧
    DownFaultLayout v m 0 pos file q scales hq hs

/-- When `xq` is valid and `hq.q = 0 ∨ hq.s = 0`, `forward` completes layer-0 attention and
    SwiGLU activation and faults in FFN-down `quantize` (`b138 → quantize`). -/
theorem forwardHqFault {c pos token file q scales hq hs}
    (p : HqFaultPre c pos token file q scales hq hs) :
    ∃ (site : Quantize.NullStore) (n : Nat) (u : Thread KernelData) (W : List Range),
      n ≤ 317427075 + 32 * Heads.Layer.costPerHead 85 pos ∧
      StepsN img n (atBlock 0 (b0 π) c.args c.mem) u ∧
      KeptBytes c.mem u.cursor.store W ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData),
        (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) site.indexReg 0 := by
  have away : Outside (Entry.model c, 264) (Entry.copyWrites c) := by
    intro z hz
    exact p.modelApart z (by simp only [Entry.writes, List.mem_append]; exact Or.inl (Or.inr hz))
  obtain ⟨v, m, ⟨n0, hn0, entryPath⟩, r, ew⟩ :=
    Entry.run p.entry p.position p.stackApart away p.control
  have locs := r.locals (p.entry.config.stack.ofSpace ew.space)
  have modEq : QKV.model v m = Entry.model c := by
    unfold QKV.model; rw [r.registers.sp]; exact locs.model
  have w48 := p.modelApart.field ew p.entry.injective p.entry.config.read (off := 48) (bits := 64)
    ⟨by decide, by decide⟩
  have weights : AttentionNorm.LayerWeights v m 0 := by
    refine ⟨?_, r.registers.index, r.registers.displacement⟩
    rw [modEq]; exact r.registers.weights.trans w48.symm
  obtain ⟨normIn, quantIn, headLay, headData, downLay⟩ := p.layer0 v m r ew weights
  have ctrlV : Rope.Powf.DefaultControl v :=
    (congrArg Prod.snd r.registers.controls).trans p.control
  obtain ⟨a, k, ⟨n1, hn1, toH⟩, hIn, rows, fToH⟩ :=
    AttentionNorm.toHeads normIn quantIn headLay weights ctrlV
  obtain ⟨head, outer, fields⟩ := Heads.fromCache hIn rows quantIn headLay headData fToH ctrlV
  have view := FFN.Incoming.atHead hIn fields fToH headLay downLay.keep downLay.apart
  have body := downLay.body.after view (FFN.Incoming.referenceFrame fToH) downLay.protect
  let layerIn : FFN.LayerInput a k pos 0 file q scales :=
    ⟨head, outer, body.quant, body.projection, body.fields, body.normalization,
      body.quantFields, body.matrices, body.activation, body.count⟩
  obtain ⟨site, n2, u, W2, hn2, faultPath, fDown, atSite⟩ :=
    ffnDownQuantFault WeightedSum.Fill.within layerIn body.down
  exact ⟨site, (n0 + n1) + n2, u, _, by omega,
    (entryPath.trans toH).trans faultPath, (ew.trans fToH).trans fDown, atSite⟩

/-- Unified null-quantization-buffer fault precondition for `forward`: either layer 0's QKV
    quantize faults (`xq.q = 0 ∨ xq.s = 0`), or layer 0's FFN-down quantize faults
    (`xq` valid and `hq.q = 0 ∨ hq.s = 0`). -/
inductive FaultPre (c : Call) (pos token : Nat) : Prop where
  | xq (q scales : BitVec 64) : XqFaultPre c pos token q scales → FaultPre c pos token
  | hq (file q scales hq hs : BitVec 64) : HqFaultPre c pos token file q scales hq hs → FaultPre c pos token

/-- Unified `forward` fault theorem: under either null-buffer branch (`FaultPre`), execution
    from `forward` block 0 reaches a certified `quantize` null-store fault (`0x401950` or
    `0x401987`) well within `forward`'s normal step budget, modifying only memory backing. -/
theorem forwardFault {c pos token} (p : FaultPre c pos token) :
    ∃ (site : Quantize.NullStore) (n : Nat) (u : Thread KernelData) (W : List Range),
      n ≤ 317427075 + 32 * Heads.Layer.costPerHead 85 pos ∧
      StepsN img n (atBlock 0 (b0 π) c.args c.mem) u ∧
      KeptBytes c.mem u.cursor.store W ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData),
        (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) site.indexReg 0 := by
  cases p with
  | xq q scales h =>
    obtain ⟨site, n, u, W, hn, path, kept, atSite⟩ := forwardXqFault h
    exact ⟨site, n, u, W, by omega, path, kept, atSite⟩
  | hq file q scales hq hs h =>
    exact forwardHqFault h

end ProvableZdr.Llama2c.Compute.Forward.Run

import ProvableZdr.Llama2c.Compute.Quantize.Fault
import ProvableZdr.Llama2c.Compute.Forward.Quantization.Sites

namespace ProvableZdr.Llama2c.Compute.Forward.Quantization

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection (Outside)

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private noncomputable abbrev π := Img.place_forward

private theorem forwardLookup : Img.image.func "forward" = some (ir π) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn, π⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

private theorem quantizeLookup :
    Img.image.func "quantize" = some (Img.Fn.quantize.ir Img.place_quantize) :=
  Image.ofList_func (code := Img.code) Img.namesNodup
    (e := ⟨Img.Fn.quantize.fn, Img.place_quantize⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "quantize")) rfl

/-- Reduced `Space` for a `quantize` call site in `forward` when `l.q = 0 ∨ l.scales = 0`.
    Omits `q` writability / disjointness and conditions `scales` writability / disjointness
    and `roundf` reads on `l.scales ≠ 0`. -/
structure FaultSpace (cm : CodeMap) (π : Placement) (m : KernelData) (l : Layout) : Prop where
  body : Quantize.FaultMemoryPre cm π m l.buffers
  constants : Quantize.Constants π m
  low : 92 ≤ l.sp.toNat
  stackR : Readable m l.bottom 92
  stackW : Writable cm m l.bottom 92
  descriptorApart : NumDisjoint (l.descriptor, 16) (l.bottom, 84)
  groupApart : NumDisjoint (Quantize.groupSize π, 4) (l.bottom, 84)
  scalesApart : l.scales ≠ 0 → NumDisjoint (l.bottom, 92) (l.scales, 4)

private theorem faultOffsets {cm π m l} (s : FaultSpace cm π m l) :
    (l.sp - 8).toNat = l.sp.toNat - 8 ∧ l.bottom.toNat = l.sp.toNat - 92 := by
  have low := s.low
  have ret := rsp_sub_toNat (a := l.sp) (by omega : 8 ≤ l.sp.toNat)
  change (l.sp - 8).toNat = l.sp.toNat - 8 at ret
  have base := rsp_sub_toNat (a := l.sp - 8) (by omega : 84 ≤ (l.sp - 8).toNat)
  change l.bottom.toNat = (l.sp - 8).toNat - 84 at base
  exact ⟨ret, by omega⟩

theorem FaultSpace.push {cm π m l} (s : FaultSpace cm π m l) : Writable cm m (l.sp - 8) 8 := by
  obtain ⟨ret, base⟩ := faultOffsets s
  have low := s.low
  apply s.stackW.sub <;> omega

/-- Preserve `FaultSpace` across an earlier compute phase that preserves the
    descriptor words and `GS`. -/
theorem FaultSpace.after {cm π m k l writes} (s : FaultSpace cm π m l)
    (frame : KeptBytes m k writes) (desc : Outside (l.descriptor, 16) writes)
    (gs : Outside (Quantize.groupSize π, 4) writes) : FaultSpace cm π k l := by
  have pre := s.body
  have memPre : Quantize.FaultMemoryPre cm π k l.buffers := by
    refine ⟨pre.dimension, pre.stackLo, frame.readable pre.stackRead, frame.writable pre.stackWrite,
      frame.readable pre.input, fun hne => frame.writable (pre.scales hne),
      frame.readable pre.descriptor, ?_, ?_, frame.readable pre.gsRead, ?_,
      pre.descScales, pre.scaleStack, pre.injective.of_space frame.space,
      fun hne =>
        let ro := pre.rounding hne
        ⟨frame.readable ro.at0, frame.readable ro.at1, frame.readable ro.at2, frame.readable ro.at3,
          ro.align3, frame.readable ro.at4, frame.readable ro.at5, frame.readable ro.at6, ro.align6⟩,
      pre.continuation⟩
    · have field := desc.field frame pre.injective pre.descriptor (bits := 64) (off := 0) ⟨by decide, by decide⟩
      have ptr : memLoad k l.descriptor 64 = memLoad m l.descriptor 64 := by simpa using field
      exact ptr.trans pre.qPtr
    · exact (desc.field frame pre.injective pre.descriptor (bits := 64) (off := 8) ⟨by decide, by decide⟩).trans
        pre.scalesPtr
    · exact (frame.load_disj (a := Quantize.groupSize π) (n := 32) pre.injective pre.gsRead.1 gs).trans pre.gs
  exact ⟨memPre, ⟨frame.readable s.constants.mask, s.constants.aligned, frame.readable s.constants.divisor⟩,
    s.low, frame.readable s.stackR, frame.writable s.stackW, s.descriptorApart, s.groupApart, s.scalesApart⟩

/-- Construct `Quantize.FaultPre` in the pushed call memory. -/
theorem FaultSpace.prepare {cm π m k l a writes} (s : FaultSpace cm π m l) (args : Arguments a l)
    (frame : KeptBytes m k writes) (desc : Outside (l.descriptor, 16) writes)
    (gs : Outside (Quantize.groupSize π, 4) writes) (mx : MxcsrMasked a)
    (null : l.q = 0 ∨ l.scales = 0) :
    Quantize.FaultPre cm π (l.activation a k) := by
  let c := l.activation a k
  have sp : c.call.rsp = l.sp - 8 := args.sp
  have base : c.slot 84 = l.bottom := congrArg (· - (84 : BitVec 64)) sp
  have buffers : c.buffers = l.buffers := by
    simp only [Quantize.Activation.buffers, Layout.buffers, Quantize.Activation.slot, c,
      Layout.activation, Call.rsp, args.sp, args.input, args.descriptor]
    rfl
  obtain ⟨retNat, baseNat⟩ := faultOffsets s
  have low := s.low
  have width : Writable cm m l.bottom 84 := by apply s.stackW.sub <;> omega
  have next := s.after frame desc gs
  change Quantize.FaultPre cm π c
  refine ⟨buffers ▸ next.body, next.constants, args.size, mx, by rw [sp]; omega,
    base ▸ frame.readable s.stackR, base ▸ frame.writable width, ?_, base ▸ s.groupApart,
    fun hne => base ▸ s.scalesApart hne, null⟩
  rw [buffers, base]
  exact s.descriptorApart

private theorem enterFault (s : Site) {v m q scales} (h : Setup s v m)
    (push : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ a, (atBlock s.label s.body v m).blockStep Img.image = .ofOption
      (Thread.enterFn Img.image "quantize" a (memStore (s.caller v m) (word v 4 - 8) s.pc)
        [.call "forward" (s.label + 1) (some ⟨64, s.pc⟩)]) ∧
      Arguments a (s.layout v m q scales) ∧ Live s v a m := by
  have rd (off len : Nat) (pos : 0 < len) (ending : off + len ≤ 276) := (⟨pos, ending⟩ : Fits off len 276).read h.stack
  have desc : Readable m (Value.get 64 v[4] + 112) 8 := rd 112 8 (by decide) (by decide)
  have descDown : Readable m (Value.get 64 v[4] + 224) 8 := rd 224 8 (by decide) (by decide)
  have dim : Readable m (Value.get 64 v[4] + 92) 4 := rd 92 4 (by decide) (by decide)
  have hidden : Readable m (Value.get 64 v[4] + 272) 4 := rd 272 4 (by decide) (by decide)
  have push' : Writable Img.image.code (s.caller v m) (Value.get 64 v[4] - 8) 8 :=
    (s.spillFrame v m).writable push
  have size : ((s.lengthArg v m).setWidth 64).setWidth 32 = BitVec.ofNat 32 s.length := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    exact h.size
  cases s
  all_goals
    try (have wr := h.spill (by decide); simp only [word] at wr)
    try (have input := h.attention rfl; simp only [word] at input)
    simp only [Site.caller, word] at push'
    simp only [Site.label, Site.body, Site.pc, Site.caller, word, atBlock]
    rw [Thread.blockStep_enter forwardLookup]
    first | rw [b27_eval] | rw [b99_eval] | rw [b130_eval] | rw [b138_eval] | rw [b206_eval]
    first
    | simp only [desc, wr, input, push', ↓reduceIte, Thread.transfer_call_fn]
    | simp only [desc, wr, descDown, hidden, push', ↓reduceIte, Thread.transfer_call_fn]
    | simp only [desc, dim, push', ↓reduceIte, Thread.transfer_call_fn]
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, size⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- At any `quantize` call site in `forward`, when `q = 0 ∨ scales = 0`, execution enters
    `quantize` and reaches its certified null-store fault (b6 `0x401950` or b8 `0x401987`)
    within 543 steps. -/
theorem fault (s : Site) {v m q scales} (h : Setup s v m)
    (p : FaultSpace Img.image.code Img.place_quantize m (s.layout v m q scales))
    (descriptor : Outside (s.descriptor v m, 16) (s.setupWrites v))
    (group : Outside (Quantize.groupSize Img.place_quantize, 4) (s.setupWrites v))
    (mx : MxcsrMasked v) (null : q = 0 ∨ scales = 0) :
    ∃ (site : Quantize.NullStore) (n : Nat) (u : Thread KernelData),
      n ≤ 543 ∧
      StepsN Img.image n (atBlock s.label s.body v m) u ∧
      KeptBytes m u.cursor.store
        (s.setupWrites v ++ (if scales = 0 then [((s.layout v m q scales).bottom, 84)]
                             else [((s.layout v m q scales).bottom, 84), (scales, 4)])) ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData),
        (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) site.indexReg 0 := by
  let l := s.layout v m q scales
  let k := memStore (s.caller v m) (word v 4 - 8) s.pc
  let retFrame : Frame KernelData := .call "forward" (s.label + 1) (some ⟨64, s.pc⟩)
  obtain ⟨a, stepCall, args, live⟩ := enterFault s h p.push
  have spill := s.spillFrame v m
  have pushFrame : KeptBytes (s.caller v m) k [(word v 4 - 8, 8)] := KeptBytes.store ..
  have frame := spill.trans pushFrame
  have enterQ : Thread.enterFn Img.image "quantize" a k [retFrame] =
      some ((Quantize.atBlock 0 (Img.Fn.quantize.b0 Img.place_quantize) a k).withStack [retFrame]) := by
    rw [Thread.enterFn_of_func quantizeLookup, Thread.enter_of_func quantizeLookup]
    rfl
  rw [enterQ] at stepCall
  change (atBlock s.label s.body v m).blockStep Img.image =
    .next ((Quantize.atBlock 0 (Img.Fn.quantize.b0 Img.place_quantize) a k).withStack [retFrame]) at stepCall
  have hCount : max 1 (counts s.label).length ≤ 15 := by cases s <;> decide
  obtain ⟨m0, hm0, path0⟩ := StepsLe.blockAt forwardLookup stepCall hCount
  let c := l.activation a k
  have ready : Quantize.FaultPre Img.image.code Img.place_quantize c :=
    p.prepare args frame descriptor group (MxcsrMasked.of_saved live.controls mx) null
  obtain ⟨site, n1, u, hn1, pathQ, keptQ, _, atSite⟩ := Quantize.faultWithStore ready
  have slotEq : c.slot 84 = l.bottom := congrArg (· - (84 : BitVec 64)) args.sp
  rw [slotEq] at keptQ
  refine ⟨site, m0 + n1, u.withStack (u.stack ++ [retFrame]), by omega,
    path0.trans (pathQ.append [retFrame]), frame.trans keptQ, ?_⟩
  intro frames k' hole
  exact atSite frames k' hole

end ProvableZdr.Llama2c.Compute.Forward.Quantization

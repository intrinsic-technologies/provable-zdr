import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.ChatLoop.ForwardFault
import ProvableZdr.Llama2c.ChatLoop.Slot
import ProvableZdr.Llama2c.RunState.Layout

namespace ProvableZdr.Llama2c.Parts.Forward

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c ProvableZdr.Llama2c.ChatLoop

/-- Concrete `Compute.Forward.Run.Arrays` read from `Transformer` at `mainBase entry + 80`: checkpoint mmap base (`modelBase` at `+272`) and the four `RunState` quantization buffers `xq.q`/`xq.s`/`hq.q`/`hq.s`, matching `TransformerCompute` and `QuantBuffersNonNull`. -/
def positionArrays (entry : KernelState) (k : KernelData) : Compute.Forward.Run.Arrays :=
  let base := mainBase entry
  let stateBase := base + 80 + 136
  { file := Llama2c.Main.Cleanup.modelBase k base
    q := memLoad k (stateBase + BitVec.ofNat 64 ProvableZdr.Llama2c.RunState.Field.xq.offset) 64
    s := memLoad k (stateBase + BitVec.ofNat 64 ProvableZdr.Llama2c.RunState.Field.xs.offset) 64
    hq := memLoad k (stateBase + BitVec.ofNat 64 ProvableZdr.Llama2c.RunState.Field.hq.offset) 64
    hs := memLoad k (stateBase + BitVec.ofNat 64 ProvableZdr.Llama2c.RunState.Field.hs.offset) 64 }

theorem arrays_nonNull (entry : KernelState) (k : KernelData) :
    QuantBuffersNonNull k (mainBase entry + 80) ↔
      (positionArrays entry k).q ≠ 0 ∧ (positionArrays entry k).s ≠ 0 ∧
      (positionArrays entry k).hq ≠ 0 ∧ (positionArrays entry k).hs ≠ 0 := by
  simp only [QuantBuffersNonNull, positionArrays, BitVec.add_assoc] <;> rfl

/-- Coarse write footprint for `forward` covering its 488-byte stack frame and callee scratch `[word regs 4 - 496, word regs 4 - 8)` (`Entry.sp - 128 .. Entry.sp + 360`) plus all 16 `RunState` heap buffers from `ProvableZdr.Llama2c.RunState.Field.all`, so every forward write is `Contained`, every heap write lies in `H.allocs` for `Loop.WriteLayout`, and stack/stdio/tokenizer/weights/persistent ranges stay disjoint. -/
def positionWrites (entry : KernelState) (regs : Regs) (k : KernelData) : List Range :=
  let stateBase := mainBase entry + 80 + 136
  (word regs 4 - 496, 488) ::
    ProvableZdr.Llama2c.RunState.Field.all.map fun f =>
      (memLoad k (stateBase + BitVec.ofNat 64 f.offset) 64, f.bytes)

open Spec Composition Concrete CallLegs Mallocng Musl.Stdio

/-- Run-state words and allocation sizes at a single selected forward call. -/
def RunBuffersOwned (entry : KernelState) (k : KernelData) (H : HeapState) : Prop :=
  ∀ f : ProvableZdr.Llama2c.RunState.Field,
    let ptr := memLoad k ((mainBase entry + 80 + 136) + BitVec.ofNat 64 f.offset) 64
    ptr ≠ 0 ∧ (ptr, f.bytes) ∈ H.allocs

/-- The normal and null paths use the same visit and the same selected heap. -/
structure PositionVisit (l : Launch) where
  ds : List Decision
  initialHeap : HeapState
  cut : CutState l .chat ds initialHeap
  here : Here Concrete.carry l .chat (atPrefix l ds)
  tokens : BitVec 64
  site : Compute.Greedy.Site
  pos : Nat
  fresh : Bool
  regs : Regs
  store : KernelData
  heap : HeapState
  phase : ChatInputPhase
  epoch : KernelData
  user : List UInt8
  selected : Loop.Selected ⟨chatCaller (atPrefix l ds), tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩
    site pos fresh regs store
  memory : Loop.PipeMemoryAt l ⟨chatCaller (atPrefix l ds), tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩
    store heap phase epoch user
  facts : ChatVisitHeap l (atPrefix l ds) store heap
  persistent : ChatPersistent l (atPrefix l ds) store
  limit : pos < 512

open Llama2c.Calls

/-- Geometry shared by the entry, layer, and classifier statements. -/
structure ForwardZoneGeom (m : KernelData) (top : BitVec 64) (file : BitVec 64)
    (wptr : ProvableZdr.Llama2c.MapWeights.Allocation → BitVec 64) (sptr : ProvableZdr.Llama2c.RunState.Pointers) : Prop where
  window : Llama2c.Calls.Window m top 32712 56
  stackBase : 0x419000 ≤ top.toNat - 32712
  rodata : RodataAtLaunch m
  gs : Readable m 0x417324 4 ∧ memLoad m 0x417324 32 = 64
  config : Readable m (top - 888) 28 ∧
    ∀ off value, (off, value) ∈ ([(0, 4096), (4, 11008), (8, 32), (12, 32),
      (16, 32), (20, 32000), (24, 4096)] : List (Nat × Nat)) →
      memLoad m ((top - 888) + BitVec.ofNat 64 off) 32 = BitVec.ofNat 32 value
  wObj : ProvableZdr.Llama2c.MapWeights.Object m ((top - 888) + 32) file
    (wptr .embedding) (fun f => wptr (.descriptor f))
  sInst : ProvableZdr.Llama2c.RunState.Installed m ((top - 888) + 136) sptr
  sChecked : ProvableZdr.Llama2c.RunState.Checked sptr
  fileRead : Readable m file Spec.Llama2c.ckptLen
  fileDisjWin : NumDisjoint (file, Spec.Llama2c.ckptLen) (windowRange top 32712 56)
  fileDisjRo : NumDisjoint (file, Spec.Llama2c.ckptLen) (0x413000, 0x2de8)
  fileDisjGs : NumDisjoint (file, Spec.Llama2c.ckptLen) (0x417324, 4)
  wRW : ∀ a, Readable m (wptr a) a.bytes ∧ Writable Img.image.code m (wptr a) a.bytes ∧
    (wptr a).toNat + a.bytes ≤ Memory.userLimit
  sRW : ∀ f, sptr f ≠ 0 → Readable m (sptr f) f.bytes ∧ Writable Img.image.code m (sptr f) f.bytes ∧
    (sptr f).toNat + f.bytes ≤ Memory.userLimit
  wDisjWin : ∀ a, NumDisjoint (wptr a, a.bytes) (windowRange top 32712 56)
  wDisjRo : ∀ a, NumDisjoint (wptr a, a.bytes) (0x413000, 0x2de8)
  wDisjGs : ∀ a, NumDisjoint (wptr a, a.bytes) (0x417324, 4)
  wDisjFile : ∀ a, NumDisjoint (wptr a, a.bytes) (file, Spec.Llama2c.ckptLen)
  sDisjWin : ∀ f, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (windowRange top 32712 56)
  sDisjRo : ∀ f, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (0x413000, 0x2de8)
  sDisjGs : ∀ f, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (0x417324, 4)
  sDisjFile : ∀ f, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (file, Spec.Llama2c.ckptLen)
  sDisjS : ∀ f g, f ≠ g → sptr f ≠ 0 → sptr g ≠ 0 →
    NumDisjoint (sptr f, f.bytes) (sptr g, g.bytes)
  sDisjW : ∀ f a, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (wptr a, a.bytes)
  wDisjW : ∀ a b, a ≠ b → NumDisjoint (wptr a, a.bytes) (wptr b, b.bytes)

namespace PositionVisit
variable {l : Launch} (v : PositionVisit l)
noncomputable abbrev entry := atPrefix l v.ds
noncomputable abbrev buffers := positionArrays v.entry v.store
noncomputable abbrev activation := ForwardSite.activation v.site v.regs v.store v.buffers
  (positionWrites v.entry v.regs v.store)
/-- The reference pointers are read once, before the hardware call pushes its return PC. -/
noncomputable def geometryAt (m : KernelData) : Prop :=
  let tr := mainBase v.entry + 80
  let weight := fun (a : ProvableZdr.Llama2c.MapWeights.Allocation) =>
    let off := match a with
      | .embedding => 8
      | .descriptor f => ProvableZdr.Llama2c.MapWeights.member f
    memLoad v.store ((tr + 32) + BitVec.ofNat 64 off) 64
  let state := fun (f : ProvableZdr.Llama2c.RunState.Field) =>
    memLoad v.store ((tr + 136) + BitVec.ofNat 64 f.offset) 64
  ForwardZoneGeom m (mainBase v.entry + 968) v.buffers.file weight state

end PositionVisit

end ProvableZdr.Llama2c.Parts.Forward

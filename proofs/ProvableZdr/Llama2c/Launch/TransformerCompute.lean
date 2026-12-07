import ProvableZdr.Llama2c.MapWeights.Layout
import ProvableZdr.Llama2c.RunState.Layout
import ProvableZdr.Llama2c.Main.Cleanup.Resources

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c Musl.Stdio ProvableZdr.Llama2c.Main.Cleanup
open Mallocng hiding Field

/-- Default MXCSR control bits (bits 6–15 match `0x1f80`, all 6 SIMD exceptions masked,
    round-to-nearest-even, FTZ/DAZ clear). Required by `Compute.Forward.Run.Pre` and implies
    `Llama2c.MxcsrMasked` (`extractLsb' 7 6 = 63`). -/
def MxcsrDefault (s : KernelState) : Prop :=
  Prelude.Execution.CallingConvention.mxcsrControlBits
      ((argsOf (Machine.ThreadContext.capture s))[39].get 32) =
    Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80

theorem MxcsrDefault.of_savedControls {s t : KernelState} {o : Regs}
    (saved : Llama2c.savedControls o = Llama2c.savedControls (argsOf (Machine.ThreadContext.capture s)))
    (eq39 : (argsOf (Machine.ThreadContext.capture t))[39] = o[39])
    (old : MxcsrDefault s) : MxcsrDefault t := by
  unfold MxcsrDefault at old ⊢
  rw [eq39]
  exact (congrArg Prod.snd saved).trans old

theorem MxcsrDefault.of_reg39 {s t : KernelState}
    (eq39 : (argsOf (Machine.ThreadContext.capture t))[39] =
      (argsOf (Machine.ThreadContext.capture s))[39])
    (old : MxcsrDefault s) : MxcsrDefault t := by
  unfold MxcsrDefault at old ⊢
  rw [eq39]
  exact old

theorem MxcsrDefault.of_external {s : KernelState} {m : KernelData}
    (old : MxcsrDefault s) : MxcsrDefault {s with external := m} := old

theorem mxcsrMasked_of_default {v : Regs}
    (h : Prelude.Execution.CallingConvention.mxcsrControlBits (v[39].get 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80) :
    Llama2c.MxcsrMasked v := by
  have masks (x : BitVec 32) :
      (Prelude.Execution.CallingConvention.mxcsrControlBits x).extractLsb' 1 6 =
        x.extractLsb' 7 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Prelude.Execution.CallingConvention.mxcsrControlBits, hi,
      show 1 + i < 10 by omega, show 6 + (1 + i) = 7 + i by omega]
  unfold Llama2c.MxcsrMasked
  rw [← masks, h]
  decide

theorem MxcsrDefault.masked {s : KernelState} (h : MxcsrDefault s) :
    Llama2c.MxcsrMasked (argsOf (Machine.ThreadContext.capture s)) :=
  mxcsrMasked_of_default h

/-- The seven parsed 32-bit config words at `addr`, parameterized over `KernelData`
    so it can be carried across both cut states and chat-interior memory predicates. -/
def ConfigWordsAt (m : KernelData) (addr : BitVec 64) : Prop :=
  Readable m addr 28 ∧
  ∀ off value, (off, value) ∈ ([(0,4096), (4,11008), (8,32), (12,32),
    (16,32), (20,32000), (24,4096)] : List (Nat × Nat)) →
    memLoad m (addr + BitVec.ofNat 64 off) 32 = BitVec.ofNat 32 value

/-- The global `GS = 64` word at `0x417324` read by `quantize` and `matmul`. -/
def GsGlobal (m : KernelData) : Prop :=
  Readable m 0x417324 4 ∧ memLoad m 0x417324 32 = 64

theorem GsGlobal.of_bytesKept {m n : KernelData} {R : List Llama2c.Range}
    (old : GsGlobal m) (kept : BytesKept m n R) (mem : ((0x417324 : BitVec 64), 4) ∈ R)
    (rd : Readable n 0x417324 4) : GsGlobal n := by
  refine ⟨rd, ?_⟩
  have eq := FileHeap.fieldKept kept mem (off := 0) (bits := 32) (by decide)
  simpa [Musl.Stdio.field] using eq.trans old.2

theorem GsGlobal.afterKeptBytes {m n : KernelData} {W : List Llama2c.Range}
    (old : GsGlobal m) (inj : AllInjective m) (fr : KeptBytes m n W)
    (apart : ∀ r ∈ W, r.1.toNat + r.2 ≤ Memory.userLimit ∧ Llama2c.NumDisjoint (0x417324, 4) r) :
    GsGlobal n := by
  refine ⟨fr.readable old.1, ?_⟩
  exact (fr.load_disj (a := 0x417324) (n := 32) inj (by decide) apart).trans old.2

theorem GsGlobal.afterHeap {c : HeapCall} {o H' depth request}
    (old : GsGlobal c.call.mem) (inv : HeapInv c.E c.call.mem c.H)
    (post : HeapPost c o H' depth request)
    (dataSeg : ((0x416fa0 : BitVec 64), 0x1220) ∈ c.E.foreign)
    (tp : c.tp = 0x418078)
    (stackLow : 0x419000 ≤ (scratchBase c depth).toNat) : GsGlobal o.store := by
  have foreign : FileHeap.Foreign c.E 0x417324 4 :=
    ⟨(0x416fa0, 0x1220), dataSeg, by decide, by decide⟩
  refine ⟨FileHeap.foreignReadable inv post foreign old.1, ?_⟩
  have hGsNat : (0x417324 : BitVec 64).toNat = 0x417324 := by decide
  have eq : memLoad o.store 0x417324 32 = memLoad c.call.mem 0x417324 32 := by
    apply memLoad_congr
    intro i hi
    have hi4 : i < 4 := by omega
    have addr : ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x417324 + i := by
      have h := toNat_add_ofNat (a := (0x417324 : BitVec 64)) (n := 4) (by decide) hi4
      rwa [hGsNat] at h
    have off : OffHeap c.H H' ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat := by
      rw [addr, ← hGsNat]
      exact FileHeap.offHeap inv post foreign i hi4
    apply post.frame.bytes _ (by rw [addr]; unfold Memory.userLimit; omega) off
    intro w hw
    simp only [ownWrites, scratch, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · change ¬ (0x417400 ≤ ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat ∧ _)
      rw [addr]; omega
    · change ¬ ((errnoAddr c.tp).toNat ≤ ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat ∧ _)
      rw [tp]
      change ¬ (0x4180ac ≤ ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat ∧ _)
      rw [addr]; omega
    · change ¬ ((scratchBase c depth).toNat ≤ ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat ∧ _)
      rw [addr]; omega
  exact eq.trans old.2

/-- Compute-level weight layout facts available from `.weightsBack` through `.state`:
    `GS = 64` at `0x417324`, plus the full `ProvableZdr.Llama2c.MapWeights.Object` and exact-size
    heap records for the embedding and all nine descriptor tables. -/
structure WeightsCompute (H : HeapState) (m : KernelData) (base : BitVec 64) : Prop where
  gs : GsGlobal m
  weights : ∃ ptr : ProvableZdr.Llama2c.MapWeights.Allocation → BitVec 64,
    (∀ a, ptr a ≠ 0 ∧ (ptr a, a.bytes) ∈ H.allocs) ∧
    ProvableZdr.Llama2c.MapWeights.Object m (base + 80 + 32) (modelBase m base)
      (ptr .embedding) (fun f => ptr (.descriptor f))

/-- Full transformer compute layout available from `.transformerBack` through `.chat`
    and across `ChatPersistent`: `GS = 64`, the 7 config words, `MapWeights.Object`, and
    the 16 `RunState` pointers (`Installed` + `Checked` + exact-size heap records). -/
structure TransformerCompute (H : HeapState) (m : KernelData) (base : BitVec 64) : Prop
    extends WeightsCompute H m base where
  config : ConfigWordsAt m (base + 80)
  state : ∃ ptr : ProvableZdr.Llama2c.RunState.Pointers,
    ProvableZdr.Llama2c.RunState.Installed m (base + 80 + 136) ptr ∧
    ProvableZdr.Llama2c.RunState.Checked ptr ∧
    (∀ f : ProvableZdr.Llama2c.RunState.Field, ptr f = 0 ∨ (ptr f, f.bytes) ∈ H.allocs)

theorem WeightsCompute.afterFrame {H J m n base}
    (old : WeightsCompute H m base)
    (gsKept : GsGlobal n)
    (survive : ∀ r ∈ H.allocs, r ∈ J.allocs)
    (bytes : BytesKept m n H.allocs)
    (readWeights : Readable n (base + 80 + 32) 104)
    (mapEq : modelBase n base = modelBase m base)
    (weightWord : ∀ off : Nat, off + 8 ≤ 104 →
      memLoad n ((base + 80 + 32) + BitVec.ofNat 64 off) 64 =
        memLoad m ((base + 80 + 32) + BitVec.ofNat 64 off) 64) :
    WeightsCompute J n base := by
  obtain ⟨ptr, allocs, obj⟩ := old.weights
  refine ⟨gsKept, ptr, fun a => ⟨(allocs a).1, survive _ (allocs a).2⟩, ?_⟩
  rw [mapEq]
  refine ⟨readWeights,
    (weightWord 8 (by decide)).trans obj.tokens,
    (weightWord 16 (by decide)).trans obj.rmsAtt,
    (weightWord 24 (by decide)).trans obj.rmsFfn,
    (weightWord 88 (by decide)).trans obj.rmsFinal,
    fun f => (weightWord (ProvableZdr.Llama2c.MapWeights.member f) (by cases f <;> decide)).trans (obj.table f),
    fun f => ?_⟩
  have own := (allocs (.descriptor f)).2
  have desc := obj.entries f
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have eq := FileHeap.fieldKept bytes own (off := 16 * i) (bits := 64)
      (by change 16 * i + 8 ≤ 16 * f.layers; omega)
    exact eq.trans (desc.quant i hi)
  · have eq := FileHeap.fieldKept bytes own (off := 16 * i + 8) (bits := 64)
      (by change 16 * i + 8 + 8 ≤ 16 * f.layers; omega)
    change memLoad n (ptr (.descriptor f) + BitVec.ofNat 64 (16 * i + 8)) 64 =
      memLoad m (ptr (.descriptor f) + BitVec.ofNat 64 (16 * i + 8)) 64 at eq
    have addr : ProvableZdr.Llama2c.MapWeights.slot (ptr (.descriptor f)) i + 8 =
        ptr (.descriptor f) + BitVec.ofNat 64 (16 * i + 8) := by
      unfold ProvableZdr.Llama2c.MapWeights.slot
      rw [BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact eq.trans (addr ▸ desc.scale i hi)

/-- Transport `TransformerCompute` across any frame that preserves `GS = 64`,
    surviving heap allocations and their bytes, readability of the 264-byte
    transformer prefix `[base + 80, base + 344)`, and all main-frame bytes in
    `[base + 80, base + 976)`. Matches `tokenObjectsAfterFrame` for `build_tokenizer`
    and `samplerObjectsAfter` for `malloc`. -/
theorem TransformerCompute.afterTokenizerFrame {H J m n base}
    (old : TransformerCompute H m base)
    (gsKept : GsGlobal n)
    (survive : ∀ r ∈ H.allocs, r ∈ J.allocs)
    (bytes : BytesKept m n H.allocs)
    (read : Readable n (base + 80) 264)
    (saved : ∀ k bits : Nat, 80 ≤ k → k + bits / 8 ≤ 976 →
      memLoad n (base + BitVec.ofNat 64 k) bits = memLoad m (base + BitVec.ofNat 64 k) bits) :
    TransformerCompute J n base := by
  have subLoad (off bits : Nat) (fit : 80 + off + bits / 8 ≤ 976) :
      memLoad n ((base + 80) + BitVec.ofNat 64 off) bits =
        memLoad m ((base + 80) + BitVec.ofNat 64 off) bits := by
    have addr : (base + 80) + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact saved (80 + off) bits (by omega) fit
  have readWeights : Readable n (base + 80 + 32) 104 := by
    have addr := toNat_add_ofNat read.1 (by decide : 32 < 264)
    change (base + 80 + 32).toNat = (base + 80).toNat + 32 at addr
    exact read.sub (by rw [addr]; omega) (by rw [addr]; omega)
  have readState : Readable n (base + 80 + 136) 128 := by
    have addr := toNat_add_ofNat read.1 (by decide : 136 < 264)
    change (base + 80 + 136).toNat = (base + 80).toNat + 136 at addr
    exact read.sub (by rw [addr]; omega) (by rw [addr]; omega)
  have readConfig : Readable n (base + 80) 28 := read.sub (Nat.le_refl _) (by omega)
  have wc := old.toWeightsCompute.afterFrame gsKept survive bytes readWeights
    (subLoad 272 64 (by decide))
    (fun off fit => by
      have addr : (base + 80 + 32) + BitVec.ofNat 64 off = (base + 80) + BitVec.ofNat 64 (32 + off) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [addr]
      exact subLoad (32 + off) 64 (by omega))
  obtain ⟨sptr, inst, checked, sallocs⟩ := old.state
  refine ⟨wc, ⟨readConfig, fun off val mem => ?_⟩, sptr, ⟨readState, fun f => ?_⟩, checked, fun f => ?_⟩
  · have fit : off + 4 ≤ 28 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with h | h | h | h | h | h | h <;> omega
    exact (subLoad off 32 (by omega)).trans (old.config.2 off val mem)
  · have addr : (base + 80 + 136) + BitVec.ofNat 64 f.offset =
        (base + 80) + BitVec.ofNat 64 (136 + f.offset) := by
      rw [BitVec.ofNat_add]; bv_omega
    have fit : 80 + (136 + f.offset) + 64 / 8 ≤ 976 := by
      cases f <;> decide
    rw [addr]
    exact (subLoad (136 + f.offset) 64 fit).trans (addr ▸ inst.slot f)
  · rcases sallocs f with z | owned
    · exact .inl z
    · exact .inr (survive _ owned)

private theorem memByte_of_space_backing {m n : KernelData}
    (sp : n.currentSpace? = m.currentSpace?) (bk : n.backing = m.backing) (x : BitVec 64) :
    memByte n x = memByte m x := by
  have view : Memory.space n = Memory.space m := by simp [Memory.space, sp]
  unfold memByte
  simp only [Memory.physicalRead_eq, Memory.readByte_eq, view, bk]

private theorem memLoad_of_space_backing {m n : KernelData}
    (sp : n.currentSpace? = m.currentSpace?) (bk : n.backing = m.backing)
    (a : BitVec 64) (bits : Nat) :
    memLoad n a bits = memLoad m a bits :=
  memLoad_congr (fun _ _ => memByte_of_space_backing sp bk _)

theorem WeightsCompute.of_space_backing {H m n base}
    (old : WeightsCompute H m base)
    (sp : n.currentSpace? = m.currentSpace?) (bk : n.backing = m.backing) :
    WeightsCompute H n base := by
  have view : Memory.space n = Memory.space m := by simp [Memory.space, sp]
  have rdOf {a len} (h : Readable m a len) : Readable n a len :=
    ⟨h.1, Accessible.of_space' view h.2⟩
  have loadEq (a : BitVec 64) (bits : Nat) := memLoad_of_space_backing sp bk a bits
  have gs' : GsGlobal n := ⟨rdOf old.gs.1, (loadEq _ _).trans old.gs.2⟩
  obtain ⟨ptr, allocs, obj⟩ := old.weights
  have mapEq : modelBase n base = modelBase m base := loadEq _ _
  refine ⟨gs', ptr, allocs, ?_⟩
  rw [mapEq]
  exact ⟨rdOf obj.read,
    (loadEq _ _).trans obj.tokens,
    (loadEq _ _).trans obj.rmsAtt,
    (loadEq _ _).trans obj.rmsFfn,
    (loadEq _ _).trans obj.rmsFinal,
    fun f => (loadEq _ _).trans (obj.table f),
    fun f => ⟨fun i hi => (loadEq _ _).trans ((obj.entries f).quant i hi),
      fun i hi => (loadEq _ _).trans ((obj.entries f).scale i hi)⟩⟩

theorem TransformerCompute.of_space_backing {H m n base}
    (old : TransformerCompute H m base)
    (sp : n.currentSpace? = m.currentSpace?) (bk : n.backing = m.backing) :
    TransformerCompute H n base := by
  have view : Memory.space n = Memory.space m := by simp [Memory.space, sp]
  have rdOf {a len} (h : Readable m a len) : Readable n a len :=
    ⟨h.1, Accessible.of_space' view h.2⟩
  have loadEq (a : BitVec 64) (bits : Nat) := memLoad_of_space_backing sp bk a bits
  obtain ⟨sptr, inst, checked, sallocs⟩ := old.state
  exact ⟨old.toWeightsCompute.of_space_backing sp bk,
    ⟨rdOf old.config.1, fun off val mem => (loadEq _ _).trans (old.config.2 off val mem)⟩,
    sptr, ⟨rdOf inst.readable, fun f => (loadEq _ _).trans (inst.slot f)⟩, checked, sallocs⟩

theorem TransformerCompute.of_timers {H m n base}
    (hist : TimersExpired m n) (old : TransformerCompute H m base) :
    TransformerCompute H n base :=
  old.of_space_backing hist.memory.1 hist.memory.2.1

theorem WeightsCompute.of_timers {H m n base}
    (hist : TimersExpired m n) (old : WeightsCompute H m base) :
    WeightsCompute H n base :=
  old.of_space_backing hist.memory.1 hist.memory.2.1

end ProvableZdr.Llama2c.Composition.Concrete

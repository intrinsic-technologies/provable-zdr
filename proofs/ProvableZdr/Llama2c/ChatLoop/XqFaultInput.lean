import ProvableZdr.Llama2c.ChatLoop.ForwardFault
import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.MapWeights.Layout
import ProvableZdr.Llama2c.RunState.Layout
import ProvableZdr.Llama2c.Compute.Forward.Entry.Fields
import ProvableZdr.Llama2c.Compute.Quantize.Frozen
import ProvableZdr.Mallocng.Calloc.LiveBytes

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Mallocng Musl.Stdio Llama2c.Calls
open Compute.Forward
open Compute.Forward.Projection (Outside)
open Main.Cleanup (transformerField modelBase)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-- Lightweight chat-side mirror of `Composition.Concrete.TransformerCompute`,
    kept local to this module.
    Every field matches `TransformerCompute` verbatim so downstream wiring is a 1-line projection. -/
structure ChatTransformerCompute (H : HeapState) (m : KernelData) (base : BitVec 64) : Prop where
  gs : Readable m 0x417324 4 ∧ memLoad m 0x417324 32 = 64
  weights : ∃ ptr : ProvableZdr.Llama2c.MapWeights.Allocation → BitVec 64,
    (∀ a, ptr a ≠ 0 ∧ (ptr a, a.bytes) ∈ H.allocs) ∧
    ProvableZdr.Llama2c.MapWeights.Object m (base + 80 + 32) (modelBase m base)
      (ptr .embedding) (fun f => ptr (.descriptor f))
  config : Readable m (base + 80) 28 ∧
    ∀ off value, (off, value) ∈ ([(0, 4096), (4, 11008), (8, 32), (12, 32),
      (16, 32), (20, 32000), (24, 4096)] : List (Nat × Nat)) →
      memLoad m ((base + 80) + BitVec.ofNat 64 off) 32 = BitVec.ofNat 32 value
  state : ∃ ptr : ProvableZdr.Llama2c.RunState.Pointers,
    ProvableZdr.Llama2c.RunState.Installed m (base + 80 + 136) ptr ∧
    ProvableZdr.Llama2c.RunState.Checked ptr ∧
    (∀ f : ProvableZdr.Llama2c.RunState.Field, ptr f = 0 ∨ (ptr f, f.bytes) ∈ H.allocs)

/-! ### Rodata constants for layer-0 attention RMSNorm and `quantize` -/

private abbrev RodataAccess (m : KernelData) : Prop :=
  ∀ (a : BitVec 64) (n : Nat), 0x413000 ≤ a.toNat → a.toNat + n ≤ 0x415de8 → Readable m a n

private theorem attentionNormEpsilon_ro {m : KernelData} (ro : RodataAccess m) :
    Readable m AttentionNorm.epsilon 4 :=
  ro _ 4 (by decide +kernel) (by decide +kernel)

private theorem attentionNormOne_ro {m : KernelData} (ro : RodataAccess m) :
    Readable m AttentionNorm.one 4 :=
  ro _ 4 (by decide +kernel) (by decide +kernel)

private theorem quantizeConstants_ro {m : KernelData} (ro : RodataAccess m) :
    Compute.Quantize.Constants Img.place_quantize m :=
  ⟨ro _ 16 (by decide +kernel) (by decide +kernel),
   by decide +kernel,
   ro _ 4 (by decide +kernel) (by decide +kernel)⟩

private theorem roundfReads_ro {m : KernelData} (ro : RodataAccess m) :
    Musl.Libm.Roundf.Reads (Musl.Libm.placement Img.place_quantize.sym "roundf") m :=
  ⟨ro _ 4 (by decide +kernel) (by decide +kernel),
   ro _ 4 (by decide +kernel) (by decide +kernel),
   ro _ 4 (by decide +kernel) (by decide +kernel),
   ro _ 16 (by decide +kernel) (by decide +kernel),
   by decide +kernel,
   ro _ 4 (by decide +kernel) (by decide +kernel),
   ro _ 4 (by decide +kernel) (by decide +kernel),
   ro _ 16 (by decide +kernel) (by decide +kernel),
   by decide +kernel⟩

/-! ### Heap & stack geometry helpers -/

private theorem allocRW {l m H p n} (inv : HeapInv (heapEnv l) m H)
    (own : (p, n) ∈ H.allocs) :
    Readable m p n ∧ Writable Img.code m p n := by
  obtain ⟨r, hr, ⟨o, ho⟩, lo, hi⟩ := inv.1.allocsGroup (p, n) own
  have isrw : r.kind.isRW = true := by rw [ho]; rfl
  obtain ⟨rd, wr⟩ := inv.2.1.rw r hr isrw
  exact ⟨rd.sub lo hi, wr.sub lo hi⟩

private theorem pairwise_symm_mem {α : Type} {R : α → α → Prop} {xs : List α}
    (pw : xs.Pairwise R) (symm : ∀ a b, R a b → R b a)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) : R a b := by
  induction pw with
  | nil => cases ha
  | @cons hd tl hhd _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hhd b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact symm _ _ (hhd a ha')
      · exact ih ha' hb'

private theorem allocDisjoint {l m H p1 n1 p2 n2} (inv : HeapInv (heapEnv l) m H)
    (h1 : (p1, n1) ∈ H.allocs) (h2 : (p2, n2) ∈ H.allocs) (hne : p1 ≠ p2) :
    NumDisjoint (p1, n1) (p2, n2) :=
  pairwise_symm_mem (Mallocng.Calloc.allocs_disjoint inv) (fun _ _ h => h.symm) h1 h2
    (fun h => hne (congrArg Prod.fst h))

private theorem allocApartForeign {l m H p n} (inv : HeapInv (heapEnv l) m H)
    (own : (p, n) ∈ H.allocs) {fx w : Range} (hfx : fx ∈ (heapEnv l).foreign) (hw : Within w fx) :
    NumDisjoint (p, n) w := by
  obtain ⟨r, hr, _, lo, hi⟩ := inv.1.allocsGroup (p, n) own
  exact NumDisjoint.within ⟨lo, hi⟩ hw (inv.1.regionsForeign r hr fx hfx)

private theorem allocApartCkpt {l entry m H p n} (hs : MainHeapState l entry m H)
    (own : (p, n) ∈ H.allocs) {w : Range}
    (hw : Within w (modelBase m (mainBase entry), 7160352768)) :
    NumDisjoint (p, n) w := by
  obtain ⟨r, hr, _, lo, hi⟩ := hs.inv.1.allocsGroup (p, n) own
  exact (NumDisjoint.within hw ⟨lo, hi⟩ (hs.mapping.2.2.2.2.1 r hr)).symm

private theorem stackWithinForeign {l entry m} (p : ChatPersistent l entry m)
    {w : Range} (lo : (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat)
    (hi : w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat + 56) :
    ∃ fx ∈ (heapEnv l).foreign, Within w fx := by
  obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
  rw [p.window.base] at fxLo fxHi
  exact ⟨fx, hfx, by unfold Within; omega⟩

private theorem trAddr_eq (x : BitVec 64) : x + 80 = (x + 968) - BitVec.ofNat 64 888 := by bv_omega

private theorem sub_add_eq (top : BitVec 64) (d off : Nat) (h : off ≤ d) :
    (top - BitVec.ofNat 64 d) + BitVec.ofNat 64 off = top - BitVec.ofNat 64 (d - off) := by
  have : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - off) + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [this]; bv_omega

private theorem sub_sub_eq (top : BitVec 64) (d1 d2 : Nat) :
    (top - BitVec.ofNat 64 d1) - BitVec.ofNat 64 d2 = top - BitVec.ofNat 64 (d1 + d2) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem gsWithinData : Within ((0x417324 : BitVec 64), 4) (0x416fa0, 0x1220) := by
  unfold Within; decide

/-- Construct `ForwardSite.XqFaultInput` directly from chat loop state, `ChatPersistent`,
    `MainHeapState`, and `ChatTransformerCompute` whenever `s->xq.q = 0 ∨ s->xq.s = 0`. -/
theorem xqFaultInput {l : Launch} {entry : KernelState} {tokens : BitVec 64}
    {s : Compute.Greedy.Site} {pos : Nat} {fresh : Bool} {regs : Regs} {k : KernelData}
    {H H0 : HeapState} {phase : ChatInputPhase} {epoch : KernelData} {user : List UInt8}
    (selected : Loop.Selected ⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩
      s pos fresh regs k)
    (mem : Loop.PipeMemoryAt l ⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩
      k H phase epoch user)
    (p : ChatPersistent l entry k)
    (hs : MainHeapState l entry k H0)
    (tc : ChatTransformerCompute H0 k (mainBase entry))
    (trArg : word (chatCaller entry).args 7 = mainBase entry + 80)
    (mxcsr : Rope.Powf.DefaultControl (chatCaller entry).args)
    (hPos : pos < 512)
    (hNull : memLoad k (mainBase entry + 80 + 176) 64 = 0 ∨
      memLoad k (mainBase entry + 80 + 184) 64 = 0) :
    ForwardSite.XqFaultInput s regs k
      (memLoad k (mainBase entry + 80 + 176) 64)
      (memLoad k (mainBase entry + 80 + 184) 64) := by
  let top := mainBase entry + 968
  let tr := mainBase entry + 80
  let q := memLoad k (tr + 176) 64
  let sc := memLoad k (tr + 184) 64
  let c := ForwardSite.call s regs k
  have hWinLow : 32712 ≤ top.toNat := p.window.low
  have hWinHi : top.toNat + 56 ≤ Memory.userLimit := p.window.high
  have hSb : 0x419000 ≤ top.toNat - 32712 := p.layout.stackBase
  have hTopAt : ∀ d, d ≤ 32712 → (top - BitVec.ofNat 64 d).toNat = top.toNat - d :=
    fun d hd => p.window.at_ hd
  have hGsNat : (0x417324 : BitVec 64).toNat = 0x417324 := by decide
  have hRegSp : word regs 4 = top - BitVec.ofNat 64 3352 :=
    selected.stack.trans (chatCaller_sp_eq entry)
  have hModelRead : Readable k (word regs 4 + 24) 8 := by
    rw [hRegSp, show (24 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
      sub_add_eq top 3352 24 (by decide)]
    exact p.window.readAt (k := 3328) (n := 8) (by decide) (by decide)
  have hPushW : Writable Img.code k (word regs 4 - 8) 8 := by
    rw [hRegSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3352 8]
    exact p.window.writeAt (k := 3360) (n := 8) (by decide) (by decide)
  have hTrEq : Entry.model c = tr := by
    change word (ForwardSite.args s regs k) 7 = tr
    change memLoad k (word regs 4 + 24) 64 = tr
    rw [selected.stack]
    exact mem.transformer.trans trArg
  have hTrSub : tr = top - BitVec.ofNat 64 888 := trAddr_eq (mainBase entry)
  have hTrNat : tr.toNat = top.toNat - 888 := by
    rw [hTrSub]; exact p.window.at_ (k := 888) (by decide)
  have hCRsp : c.rsp = top - BitVec.ofNat 64 3360 := by
    rw [ForwardSite.stack, hRegSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      sub_sub_eq top 3352 8]
  have hCSp : Entry.sp c = top - BitVec.ofNat 64 3720 := by
    unfold Entry.sp; rw [hCRsp, show (360 : BitVec 64) = BitVec.ofNat 64 360 from rfl,
      sub_sub_eq top 3360 360]
  have hCSpNat : (Entry.sp c).toNat = top.toNat - 3720 := by
    rw [hCSp]; exact p.window.at_ (k := 3720) (by decide)
  have hSpSub8Nat : (Entry.sp c - 8).toNat = top.toNat - 3728 := by
    rw [hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3720 8]
    exact p.window.at_ (k := 3728) (by decide)
  have hPushFrame : KeptBytes k c.mem [(word regs 4 - 8, 8)] := KeptBytes.store ..
  have hPushAddr : word regs 4 - 8 = top - BitVec.ofNat 64 3360 := by
    rw [hRegSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3352 8]
  have hPushNat : (word regs 4 - 8).toNat = top.toNat - 3360 := by
    rw [hPushAddr]; exact p.window.at_ (k := 3360) (by decide)
  have hWinC : Window c.mem top 32712 56 :=
    ⟨hWinLow, hWinHi, hPushFrame.readable p.window.read, hPushFrame.writable p.window.write,
     p.window.injective.of_space hPushFrame.space⟩
  have hStackDisjPush : ∀ d len, d ≤ 32712 → len ≤ d → (d ≤ 3352 ∨ 3360 + len ≤ d) →
      Apart k (top - BitVec.ofNat 64 d) len (word regs 4 - 8) 8 := by
    intro d len hd hlen hsep
    apply p.window.injective.apart (p.window.readAt hd (by omega)).1 hPushW.1
    unfold NumDisjoint; dsimp only
    rw [hTopAt d hd, hPushNat]
    rcases hsep with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hLoadTrC : ∀ off bits, off + bits / 8 ≤ 264 →
      memLoad c.mem (tr + BitVec.ofNat 64 off) bits = memLoad k (tr + BitVec.ofNat 64 off) bits := by
    intro off bits hfit
    have hEq : tr + BitVec.ofNat 64 off = top - BitVec.ofNat 64 (888 - off) := by
      rw [hTrSub, sub_add_eq top 888 off (by omega)]
    rw [hEq]
    apply hPushFrame.load (p.window.readAt (k := 888 - off) (n := bits / 8) (by omega) (by omega)).1
    intro w hw
    rcases List.mem_singleton.mp hw with rfl
    exact hStackDisjPush (888 - off) (bits / 8) (by omega) (by omega) (Or.inl (by omega))
  -- Unpack weights and RunState pointers from `tc`
  obtain ⟨wPtr, hwAllocs, hwObj⟩ := tc.weights
  obtain ⟨sPtr, hsInst, hsChecked, hsAllocs⟩ := tc.state
  have hEmbOwn : (wPtr .embedding, 524288000) ∈ H0.allocs := (hwAllocs .embedding).2
  have hEmbField : transformerField k tr 1 = wPtr .embedding := by
    have h1 : tr + BitVec.ofNat 64 40 = tr + 32 + 8 := by bv_omega
    change memLoad k (tr + BitVec.ofNat 64 40) 64 = _
    rw [h1]; exact hwObj.tokens
  have hXNe0 : sPtr .x ≠ 0 := hsChecked .x rfl
  have hXbNe0 : sPtr .xb ≠ 0 := hsChecked .xb rfl
  have hXOwn : (sPtr .x, 16384) ∈ H0.allocs := (hsAllocs .x).resolve_left hXNe0
  have hXbOwn : (sPtr .xb, 16384) ∈ H0.allocs := (hsAllocs .xb).resolve_left hXbNe0
  have hXField : transformerField k tr 10 = sPtr .x := by
    have h1 : tr + BitVec.ofNat 64 136 = tr + 136 + BitVec.ofNat 64 (ProvableZdr.Llama2c.RunState.Field.x.offset) := by
      change tr + 136 = tr + 136 + 0; bv_omega
    change memLoad k (tr + BitVec.ofNat 64 136) 64 = _
    rw [h1]; exact hsInst.slot .x
  have hXbField : transformerField k tr 11 = sPtr .xb := by
    have h1 : tr + BitVec.ofNat 64 144 = tr + 136 + BitVec.ofNat 64 (ProvableZdr.Llama2c.RunState.Field.xb.offset) := by
      change tr + 144 = tr + 136 + 8; bv_omega
    change memLoad k (tr + BitVec.ofNat 64 144) 64 = _
    rw [h1]; exact hsInst.slot .xb
  have hXsEq : sc = sPtr .xs := by
    have h1 : tr + 184 = tr + 136 + BitVec.ofNat 64 (ProvableZdr.Llama2c.RunState.Field.xs.offset) := by
      change tr + 184 = tr + 136 + 48; bv_omega
    change memLoad k (tr + 184) 64 = _
    rw [h1]; exact hsInst.slot .xs
  have hXsOwn : sc ≠ 0 → (sc, 16384) ∈ H0.allocs := by
    intro hne; rw [hXsEq] at hne ⊢; exact (hsAllocs .xs).resolve_left hne
  have hXEqC : Entry.x c = sPtr .x := by
    unfold Entry.x; rw [hTrEq]
    have h1 : tr + 136 = tr + BitVec.ofNat 64 136 := by bv_omega
    rw [h1, hLoadTrC 136 64 (by decide)]
    exact hXField
  have hXbEqC : memLoad c.mem (Entry.model c + 144) 64 = sPtr .xb := by
    rw [hTrEq]
    have h1 : tr + 144 = tr + BitVec.ofNat 64 144 := by bv_omega
    rw [h1, hLoadTrC 144 64 (by decide)]
    exact hXbField
  have hRmsAttEqC : memLoad c.mem (Entry.model c + 48) 64 = modelBase k (mainBase entry) + 256 := by
    rw [hTrEq]
    have h1 : tr + 48 = tr + BitVec.ofNat 64 48 := by bv_omega
    rw [h1, hLoadTrC 48 64 (by decide)]
    have h2 : tr + BitVec.ofNat 64 48 = tr + 32 + 16 := by bv_omega
    rw [h2]; exact hwObj.rmsAtt
  have hRowEqC : Entry.row c (ForwardSite.token s regs).toNat =
      wPtr .embedding + BitVec.ofNat 64 (16384 * (ForwardSite.token s regs).toNat) := by
    unfold Entry.row; rw [hTrEq]
    have h1 : tr + 40 = tr + BitVec.ofNat 64 40 := by bv_omega
    have hEmbLoad : memLoad k (tr + BitVec.ofNat 64 40) 64 = wPtr .embedding := hEmbField
    rw [h1, hLoadTrC 40 64 (by decide), hEmbLoad]
  -- RW & disjointness facts on heap allocations
  obtain ⟨hEmbR, _⟩ := allocRW hs.inv hEmbOwn
  obtain ⟨hXR, hXW⟩ := allocRW hs.inv hXOwn
  obtain ⟨hXbR, hXbW⟩ := allocRW hs.inv hXbOwn
  have hXNeEmb : sPtr .x ≠ wPtr .embedding := by
    rw [← hXField, ← hEmbField]
    exact hs.distinct 10 (by decide) 1 (by decide) (by rw [hXField]; exact hXNe0)
  have hXbNeX : sPtr .xb ≠ sPtr .x := by
    rw [← hXbField, ← hXField]
    exact hs.distinct 11 (by decide) 10 (by decide) (by rw [hXbField]; exact hXbNe0)
  have hRowWithinEmb : Within (Entry.row c (ForwardSite.token s regs).toNat, 16384)
      (wPtr .embedding, 524288000) := by
    rw [hRowEqC]
    have hTok := selected.token
    have hOff := toNat_add_ofNat hEmbR.1 (i := 16384 * (ForwardSite.token s regs).toNat) (by omega)
    unfold Within; dsimp only; rw [hOff]; exact ⟨by omega, by omega⟩
  have hRowReadC : Readable c.mem (Entry.row c (ForwardSite.token s regs).toNat) 16384 :=
    hPushFrame.readable (hEmbR.sub hRowWithinEmb.1 hRowWithinEmb.2)
  have hStackRangeDisjAlloc : ∀ {a len}, (a, len) ∈ H0.allocs →
      ∀ {w : Range}, top.toNat - 32712 ≤ w.1.toNat → w.1.toNat + w.2 ≤ top.toNat + 56 →
        NumDisjoint (a, len) w := by
    intro a len hOwn w hLo hHi
    obtain ⟨fx, hfx, hSub⟩ := stackWithinForeign p hLo hHi
    exact allocApartForeign hs.inv hOwn hfx hSub
  have hPosEq : (ForwardSite.position s regs).toNat = pos := selected.position
  -- Entry.Config c
  have hCfg : Entry.Config c := by
    have hCfgLoad (off val : Nat) (hmem : (off, val) ∈ ([(0, 4096), (4, 11008), (8, 32),
        (12, 32), (16, 32), (20, 32000), (24, 4096)] : List (Nat × Nat))) (hfit : off + 4 ≤ 264) :
        memLoad c.mem (tr + BitVec.ofNat 64 off) 32 = BitVec.ofNat 32 val :=
      (hLoadTrC off 32 (by omega)).trans (tc.config.2 off val hmem)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hCSp]
      exact ⟨hWinC.readAt (k := 3720) (n := 368) (by decide) (by decide),
             hWinC.writeAt (k := 3720) (n := 368) (by decide) (by decide),
             fun x y _ _ => hWinC.injective x y trivial trivial⟩
    · rw [hTrEq, hTrSub]
      exact hWinC.readAt (k := 888) (n := 264) (by decide) (by decide)
    · apply hWinC.injective.apart
        (by rw [hTrEq, hTrSub]; exact (hWinC.readAt (k := 888) (n := 264) (by decide) (by decide)).1)
        (by rw [hCSp]; exact (hWinC.readAt (k := 3720) (n := 368) (by decide) (by decide)).1)
      rw [hTrEq]; unfold NumDisjoint; dsimp only; rw [hTrNat, hCSpNat]; exact Or.inr (by omega)
    · rw [hTrEq]
      have h0 : tr = tr + BitVec.ofNat 64 0 := by bv_omega
      rw [h0]; exact hCfgLoad 0 4096 (by decide) (by decide)
    · rw [hTrEq]; exact hCfgLoad 12 32 (by decide) (by decide)
    · rw [hTrEq]; exact hCfgLoad 16 32 (by decide) (by decide)
    · rw [hTrEq]; exact hCfgLoad 4 11008 (by decide) (by decide)
    · rw [hTrEq]; exact hCfgLoad 8 32 (by decide) (by decide)
  -- Helper: any stack range `Entry.sp c + off` (or `Entry.sp c - 8`) inside `[top - 3728, top - 3352]`
  have hInEntryStack : ∀ (w : Range),
      w ∈ ((Entry.entrySaves c ++ Entry.localSaves c (ForwardSite.position s regs).toNat) ++
          [(Entry.sp c - 8, 8)]) →
      top.toNat - 3728 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3352 := by
    intro w hw
    simp only [Entry.entrySaves, Entry.entrySlots, Entry.pushes, Entry.localSaves,
      Entry.dimSlots, Entry.dimsBeforeHidden, Entry.embedSlots,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | (dsimp only [Slot.range]
         rw [hCSp, sub_add_eq top 3720 _ (by decide), hTopAt _ (by decide)]
         exact ⟨by omega, by omega⟩)
      | (dsimp only
         rw [hSpSub8Nat]
         exact ⟨by omega, by omega⟩)
  have hLocalStack : ∀ (w : Range),
      w ∈ Entry.localSaves c (ForwardSite.position s regs).toNat →
      top.toNat - 3720 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3444 := by
    intro w hw
    simp only [Entry.localSaves, Entry.dimSlots, Entry.dimsBeforeHidden, Entry.embedSlots,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [Slot.range]
      rw [hCSp, sub_add_eq top 3720 _ (by decide), hTopAt _ (by decide)]
      exact ⟨by omega, by omega⟩
  have hInitStack : ∀ (w : Range),
      w ∈ (Entry.initSlots c (ForwardSite.position s regs).toNat).map (Slot.range (Entry.sp c)) →
      top.toNat - 3720 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3440 := by
    intro w hw
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hw
    have fit := Entry.initRoom sl hsl
    have pos_ := fit.positive; have end_ := fit.ending
    have ha := toNat_add_ofNat (a := Entry.sp c) (n := 368) (i := sl.off)
      (by rw [hCSpNat]; omega) (by omega)
    rw [hCSpNat] at ha
    dsimp only [Slot.range]; rw [ha]; exact ⟨by omega, by omega⟩
  -- Entry.CopyInput c
  have hCopy : Entry.CopyInput c (ForwardSite.position s regs).toNat (ForwardSite.token s regs).toNat := by
    refine ⟨hCfg, ?_, ?_, ?_, selected.token, hWinC.injective, ?_,
      hRowReadC, by rw [hXEqC]; exact hPushFrame.writable hXW, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [hCRsp]; exact hWinC.readAt (k := 3360) (n := 8) (by decide) (by decide)
      · rw [ForwardSite.returnWord hPushW]; cases s <;> decide +kernel
    · change ((ForwardSite.token s regs).setWidth 64).setWidth 32 = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.ofNat_toNat]
    · change ((ForwardSite.position s regs).setWidth 64).setWidth 32 = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.ofNat_toNat]
    · rw [ForwardSite.df]; exact selected.df
    · rw [hXEqC]
      exact NumDisjoint.within hRowWithinEmb ⟨Nat.le_refl _, Nat.le_refl _⟩
        (allocDisjoint hs.inv hEmbOwn hXOwn hXNeEmb.symm)
    · rw [hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3720 8]
      exact hWinC.readAt (k := 3728) (n := 8) (by decide) (by decide)
    · rw [hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3720 8]
      exact hWinC.writeAt (k := 3728) (n := 8) (by decide) (by decide)
    · rw [hXEqC]
      exact (hStackRangeDisjAlloc hXOwn
        (by dsimp only; rw [hSpSub8Nat]; omega) (by dsimp only; rw [hSpSub8Nat]; omega)).symm
    · intro w hw
      obtain ⟨wLo, wHi⟩ := hInEntryStack w hw
      exact ⟨by omega,
        NumDisjoint.within hRowWithinEmb ⟨Nat.le_refl _, Nat.le_refl _⟩
          (hStackRangeDisjAlloc hEmbOwn (by omega) (by omega))⟩
    · intro w hw
      have h312 : (Entry.sp c + 312).toNat = top.toNat - 3408 := by
        rw [hCSp, show (312 : BitVec 64) = BitVec.ofNat 64 312 from rfl,
          sub_add_eq top 3720 312 (by decide)]
        exact p.window.at_ (k := 3408) (by decide)
      simp only [List.mem_append, Entry.copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hLoc | rfl | rfl
      · obtain ⟨wLo, wHi⟩ := hLocalStack w hLoc
        exact ⟨by omega, Or.inr (by dsimp only; rw [h312]; omega)⟩
      · exact ⟨by dsimp only; rw [hSpSub8Nat]; omega, Or.inr (by dsimp only; rw [hSpSub8Nat, h312]; omega)⟩
      · rw [hXEqC]
        exact ⟨hXR.1, (hStackRangeDisjAlloc hXOwn
          (by dsimp only; rw [h312]; omega) (by dsimp only; rw [h312]; omega)).symm⟩
  -- Control & stack/model disjointness
  have hCtrlC : Rope.Powf.DefaultControl c.args := by
    unfold Rope.Powf.DefaultControl
    have hSaved : savedControls c.args = savedControls (chatCaller entry).args :=
      ForwardSite.controls.trans selected.controls
    exact (congrArg Prod.snd hSaved).trans mxcsr
  have hStackApart : Outside (Entry.sp c, 368) (Entry.copyWrites c) := by
    intro w hw
    simp only [Entry.copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by dsimp only; rw [hSpSub8Nat]; omega, Or.inr (by dsimp only; rw [hSpSub8Nat, hCSpNat]; omega)⟩
    · rw [hXEqC]
      exact ⟨hXR.1, (hStackRangeDisjAlloc hXOwn
        (by dsimp only; rw [hCSpNat]; omega) (by dsimp only; rw [hCSpNat]; omega)).symm⟩
  have hModelApart : Outside (Entry.model c, 264) (Entry.writes c (ForwardSite.position s regs).toNat) := by
    intro w hw
    rw [hTrEq]
    simp only [Entry.writes, Entry.copyWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((hE | hL) | (rfl | rfl)) | hI
    · obtain ⟨wLo, wHi⟩ := hInEntryStack w (List.mem_append_left _ (List.mem_append_left _ hE))
      exact ⟨by omega, Or.inr (by dsimp only; rw [hTrNat]; omega)⟩
    · obtain ⟨wLo, wHi⟩ := hInEntryStack w (List.mem_append_left _ (List.mem_append_right _ hL))
      exact ⟨by omega, Or.inr (by dsimp only; rw [hTrNat]; omega)⟩
    · exact ⟨by dsimp only; rw [hSpSub8Nat]; omega, Or.inr (by dsimp only; rw [hSpSub8Nat, hTrNat]; omega)⟩
    · rw [hXEqC]
      exact ⟨hXR.1, (hStackRangeDisjAlloc hXOwn
        (by dsimp only; rw [hTrNat]; omega) (by dsimp only; rw [hTrNat]; omega)).symm⟩
    · obtain ⟨wLo, wHi⟩ := hInitStack w hI
      exact ⟨by omega, Or.inr (by dsimp only; rw [hTrNat]; omega)⟩
  -- Assemble ForwardSite.XqFaultInput
  refine ⟨hModelRead, hPushW, hCopy, by rw [hPosEq]; exact hPos, hCtrlC, hStackApart, hModelApart, ?_⟩
  intro v m r ew
  have hSpM : Memory.space m = Memory.space k := ew.space.trans hPushFrame.space
  have hRoM : RodataAccess m :=
    fun a n lo hi => ew.readable (hPushFrame.readable (p.rodata.access a n lo hi))
  have hWinM : Window m top 32712 56 :=
    ⟨hWinLow, hWinHi, ew.readable hWinC.read, ew.writable hWinC.write, p.window.injective.of_space hSpM⟩
  have hVSp : word v 4 = Entry.sp c := r.registers.sp
  have hVOut : word v 3 = sPtr .xb := r.registers.out.trans hXbEqC
  have hVX : word v 14 = sPtr .x := r.registers.x.trans hXEqC
  have hVWeights : word v 12 + word v 10 = modelBase k (mainBase entry) + 256 := by
    rw [r.registers.weights, hRmsAttEqC, r.registers.displacement]; bv_omega
  have locs := r.locals (hCfg.stack.ofSpace ew.space)
  --AttentionNorm.Input v m
  have hNormIn : AttentionNorm.Input v m := by
    have hRmsWithin : Within (modelBase k (mainBase entry) + 256, 16384)
        (modelBase k (mainBase entry), 7160352768) := by
      have ha : (modelBase k (mainBase entry) + 256).toNat = (modelBase k (mainBase entry)).toNat + 256 :=
        toNat_add_ofNat (a := modelBase k (mainBase entry)) (n := 7160352768) (i := 256)
          hs.mapping.2.2.1 (by decide : 256 < 7160352768)
      unfold Within; dsimp only; rw [ha]; exact ⟨by omega, by omega⟩
    refine ⟨?_, attentionNormEpsilon_ro hRoM, attentionNormOne_ro hRoM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, hWinM.injective⟩
      · rw [hVSp, hCSp]
        exact ⟨hWinM.readAt (k := 3720) (n := 68) (by decide) (by decide),
               hWinM.writeAt (k := 3720) (n := 68) (by decide) (by decide),
               fun x y _ _ => hWinM.injective x y trivial trivial⟩
      · rw [hVSp, hCSpNat]; omega
      · rw [hVSp, hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3720 8]
        exact hWinM.readAt (k := 3728) (n := 8) (by decide) (by decide)
      · rw [hVSp, hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3720 8]
        exact hWinM.writeAt (k := 3728) (n := 8) (by decide) (by decide)
    · rw [hVSp, hCSp]; exact hWinM.readAt (k := 3720) (n := 96) (by decide) (by decide)
    · rw [hVSp]; exact locs.dim
    · rw [r.registers.bound]; decide
    · rw [hVX]; exact ew.readable (hPushFrame.readable hXR)
    · rw [hVWeights]
      exact ew.readable (hPushFrame.readable (hs.mapping.2.2.2.2.2.sub hRmsWithin.1 hRmsWithin.2))
    · rw [hVOut]; exact ew.writable (hPushFrame.writable hXbW)
    · rw [hVWeights, hVOut]
      exact (allocApartCkpt hs hXbOwn hRmsWithin).symm
    · rw [hVX, hVOut]
      exact (allocDisjoint hs.inv hXbOwn hXOwn hXbNeX).symm
    · rw [hVSp, hVOut]
      have h92 : (Entry.sp c + 92).toNat = top.toNat - 3628 := by
        rw [hCSp, show (92 : BitVec 64) = BitVec.ofNat 64 92 from rfl,
          sub_add_eq top 3720 92 (by decide)]
        exact p.window.at_ (k := 3628) (by decide)
      exact (hStackRangeDisjAlloc hXbOwn
        (by dsimp only; rw [h92]; omega) (by dsimp only; rw [h92]; omega)).symm
  --Run.QuantFaultInput v m pos' q sc
  have hQuantIn : Run.QuantFaultInput v m (ForwardSite.position s regs).toNat q sc := by
    have hDescEq : memLoad m (word v 4 + 112) 64 = tr + 176 := by
      rw [hVSp, locs.input, hTrEq]
    have hDescSub : tr + 176 = top - BitVec.ofNat 64 712 := by
      rw [hTrSub, show (176 : BitVec 64) = BitVec.ofNat 64 176 from rfl,
        sub_add_eq top 888 176 (by decide)]
    have hDescNat : (tr + 176).toNat = top.toNat - 712 := by
      rw [hDescSub]; exact p.window.at_ (k := 712) (by decide)
    have hGsAddr : Compute.Quantize.groupSize Img.place_quantize = 0x417324 :=
      Compute.Quantize.Frozen.gsAddress.2
    have hGsApartEntry : Outside (0x417324, 4) (Entry.writes c (ForwardSite.position s regs).toNat) := by
      intro w hw
      simp only [Entry.writes, Entry.copyWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with ((hE | hL) | (rfl | rfl)) | hI
      · obtain ⟨wLo, wHi⟩ := hInEntryStack w (List.mem_append_left _ (List.mem_append_left _ hE))
        exact ⟨by omega, Or.inl (by dsimp only; rw [hGsNat]; omega)⟩
      · obtain ⟨wLo, wHi⟩ := hInEntryStack w (List.mem_append_left _ (List.mem_append_right _ hL))
        exact ⟨by omega, Or.inl (by dsimp only; rw [hGsNat]; omega)⟩
      · exact ⟨by dsimp only; rw [hSpSub8Nat]; omega, Or.inl (by dsimp only; rw [hGsNat, hSpSub8Nat]; omega)⟩
      · rw [hXEqC]
        exact ⟨hXR.1, (allocApartForeign hs.inv hXOwn p.layout.dataSeg gsWithinData).symm⟩
      · obtain ⟨wLo, wHi⟩ := hInitStack w hI
        exact ⟨by omega, Or.inl (by dsimp only; rw [hGsNat]; omega)⟩
    have hGsValM : memLoad m 0x417324 32 = 64 := by
      have h1 : memLoad c.mem 0x417324 32 = memLoad k 0x417324 32 := by
        apply KeptBytes.load_disj p.window.injective hPushFrame tc.gs.1.1
        intro w hw; rcases List.mem_singleton.mp hw with rfl
        exact ⟨hPushW.1, Or.inl (by dsimp only; rw [hGsNat, hPushNat]; omega)⟩
      have h2 : memLoad m 0x417324 32 = memLoad c.mem 0x417324 32 :=
        KeptBytes.load_disj hWinC.injective ew tc.gs.1.1 hGsApartEntry
      exact h2.trans (h1.trans tc.gs.2)
    have hDescKeptM : ∀ off bits, off + bits / 8 ≤ 16 →
        memLoad m ((tr + 176) + BitVec.ofNat 64 off) bits = memLoad k ((tr + 176) + BitVec.ofNat 64 off) bits := by
      intro off bits hfit
      have hAddr : (tr + 176) + BitVec.ofNat 64 off = tr + BitVec.ofNat 64 (176 + off) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [hAddr]
      have hSub : Within (tr + BitVec.ofNat 64 (176 + off), bits / 8) (tr, 264) := by
        have ha := toNat_add_ofNat (a := tr) (n := 264) (i := 176 + off)
          (by rw [hTrNat]; omega) (by omega)
        unfold Within; dsimp only; rw [ha]; exact ⟨by omega, by omega⟩
      have hOut : Outside (tr + BitVec.ofNat 64 (176 + off), bits / 8)
          (Entry.writes c (ForwardSite.position s regs).toNat) := fun w hw => by
        obtain ⟨wlim, hdisj⟩ := hModelApart w hw
        rw [hTrEq] at hdisj
        exact ⟨wlim, NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ hdisj⟩
      exact (KeptBytes.load_disj hWinC.injective ew
        (by rw [hTrSub, sub_add_eq top 888 (176 + off) (by omega)]; exact (hWinC.readAt (by omega) (by omega)).1)
        hOut).trans (hLoadTrC (176 + off) bits (by omega))
    -- Helper: classify every range in `AttentionNorm.normWrites v`
    have hNormRange : ∀ w ∈ AttentionNorm.normWrites v,
        (top.toNat - 3728 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3652) ∨ w = (sPtr .xb, 16384) := by
      intro w hw
      simp only [AttentionNorm.normWrites, AttentionNorm.writes, AttentionNorm.savedSlots,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; dsimp only; rw [hVSp, hCSp, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          sub_add_eq top 3720 32 (by decide), hTopAt _ (by decide)]; exact ⟨by omega, by omega⟩
      · left; dsimp only; rw [hVSp, hCSp, show (24 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          sub_add_eq top 3720 24 (by decide), hTopAt _ (by decide)]; exact ⟨by omega, by omega⟩
      · left; dsimp only; rw [hVSp, hCSp, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          sub_add_eq top 3720 16 (by decide), hTopAt _ (by decide)]; exact ⟨by omega, by omega⟩
      · left; dsimp only; rw [hVSp, hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          sub_add_eq top 3720 8 (by decide), hTopAt _ (by decide)]; exact ⟨by omega, by omega⟩
      · left; dsimp only; rw [hVSp, hCSp, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
          sub_add_eq top 3720 64 (by decide), hTopAt _ (by decide)]; exact ⟨by omega, by omega⟩
      · left; dsimp only; rw [hVSp, hSpSub8Nat]; exact ⟨by omega, by omega⟩
      · right; rw [hVOut]
    have hPrepRange : ∀ w ∈ (AttentionNorm.prepSlots v (ForwardSite.position s regs).toNat).map
        (Slot.range (word v 4)),
        (top.toNat - 3704 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3696) ∨
        (top.toNat - 3576 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3456) := by
      intro w hw
      simp only [AttentionNorm.prepSlots, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; dsimp only [Slot.range]
        rw [hVSp, hCSp, sub_add_eq top 3720 16 (by decide), hTopAt _ (by decide)]
        exact ⟨by omega, by omega⟩
      all_goals
        right; dsimp only [Slot.range]
        rw [hVSp, hCSp, sub_add_eq top 3720 _ (by decide), hTopAt _ (by decide)]
        exact ⟨by omega, by omega⟩
    have hSetupRange : ∀ w ∈ AttentionNorm.setupWrites (word v 4),
        top.toNat - 3728 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3708 := by
      intro w hw
      simp only [AttentionNorm.setupWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · dsimp only; rw [hVSp, hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          sub_add_eq top 3720 8 (by decide), hTopAt _ (by decide)]; exact ⟨by omega, by omega⟩
      · dsimp only; rw [hVSp, hSpSub8Nat]; exact ⟨by omega, by omega⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hNull⟩
    · rw [hVSp, hCSp]
      exact ⟨hWinM.readAt (k := 3720) (n := 276) (by decide) (by decide),
             hWinM.writeAt (k := 3720) (n := 276) (by decide) (by decide),
             fun x y _ _ => hWinM.injective x y trivial trivial⟩
    · rw [hVSp]; exact locs.count
    · intro w hw
      have h88 : (word v 4 + 88).toNat = top.toNat - 3632 := by
        rw [hVSp, hCSp, show (88 : BitVec 64) = BitVec.ofNat 64 88 from rfl,
          sub_add_eq top 3720 88 (by decide), p.window.at_ (by decide)]
      rcases hNormRange w hw with ⟨lo, hi⟩ | rfl
      · exact ⟨by omega, Or.inr (by dsimp only; rw [h88]; omega)⟩
      · exact ⟨hXbR.1, (hStackRangeDisjAlloc hXbOwn
          (by dsimp only; rw [h88]; omega) (by dsimp only; rw [h88]; omega)).symm⟩
    · intro w hw
      have h92 : (word v 4 + 92).toNat = top.toNat - 3628 := by
        rw [hVSp, hCSp, show (92 : BitVec 64) = BitVec.ofNat 64 92 from rfl,
          sub_add_eq top 3720 92 (by decide), p.window.at_ (by decide)]
      rcases hNormRange w hw with ⟨lo, hi⟩ | rfl
      · exact ⟨by omega, Or.inr (by dsimp only; rw [h92]; omega)⟩
      · exact ⟨hXbR.1, (hStackRangeDisjAlloc hXbOwn
          (by dsimp only; rw [h92]; omega) (by dsimp only; rw [h92]; omega)).symm⟩
    · intro w hw
      have h112 : (word v 4 + 112).toNat = top.toNat - 3608 := by
        rw [hVSp, hCSp, show (112 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
          sub_add_eq top 3720 112 (by decide), p.window.at_ (by decide)]
      simp only [AttentionNorm.preparedWrites, List.mem_append] at hw
      rcases hw with hN | hP
      · rcases hNormRange w hN with ⟨lo, hi⟩ | rfl
        · exact ⟨by omega, Or.inr (by dsimp only; rw [h112]; omega)⟩
        · exact ⟨hXbR.1, (hStackRangeDisjAlloc hXbOwn
            (by dsimp only; rw [h112]; omega) (by dsimp only; rw [h112]; omega)).symm⟩
      · rcases hPrepRange w hP with ⟨lo, hi⟩ | ⟨lo, hi⟩
        · exact ⟨by omega, Or.inr (by dsimp only; rw [h112]; omega)⟩
        · exact ⟨by omega, Or.inl (by dsimp only; rw [h112]; omega)⟩
    · -- Quantization.FaultSpace
      have hLay : AttentionNorm.quantLayout v m q sc = ⟨Entry.sp c, sPtr .xb, tr + 176, q, sc, 4096⟩ := by
        unfold AttentionNorm.quantLayout; rw [hDescEq, hVSp, hVOut]
      rw [hLay]
      have hBot : (⟨Entry.sp c, sPtr .xb, tr + 176, q, sc, 4096⟩ : Quantization.Layout).bottom =
          top - BitVec.ofNat 64 3812 := by
        unfold Quantization.Layout.bottom; dsimp only
        rw [hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          show (84 : BitVec 64) = BitVec.ofNat 64 84 from rfl, sub_sub_eq, sub_sub_eq]
      have hBotNat : (top - BitVec.ofNat 64 3812).toNat = top.toNat - 3812 :=
        p.window.at_ (k := 3812) (by decide)
      have hBufSp : (⟨Entry.sp c, sPtr .xb, tr + 176, q, sc, 4096⟩ : Quantization.Layout).buffers.sp =
          top - BitVec.ofNat 64 3800 := by
        unfold Quantization.Layout.buffers; dsimp only
        rw [hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          show (72 : BitVec 64) = BitVec.ofNat 64 72 from rfl, sub_sub_eq, sub_sub_eq]
      have hBufSpSub12 : (top - BitVec.ofNat 64 3800) - 12 = top - BitVec.ofNat 64 3812 := by
        rw [show (12 : BitVec 64) = BitVec.ofNat 64 12 from rfl, sub_sub_eq]
      refine ⟨?_, quantizeConstants_ro hRoM, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hWinM.injective, fun _ => roundfReads_ro hRoM, by decide +kernel⟩
        · rw [hBufSp, hTopAt 3800 (by decide)]; omega
        · rw [hBufSp, hBufSpSub12]; exact hWinM.readAt (k := 3812) (n := 28) (by decide) (by decide)
        · rw [hBufSp, hBufSpSub12]; exact hWinM.writeAt (k := 3812) (n := 28) (by decide) (by decide)
        · exact ew.readable (hPushFrame.readable hXbR)
        · intro hne
          dsimp only [Quantization.Layout.buffers] at hne ⊢
          obtain ⟨_, hScW⟩ := allocRW hs.inv (hXsOwn hne)
          exact (ew.writable (hPushFrame.writable hScW)).sub (Nat.le_refl _) (by omega)
        · dsimp only [Quantization.Layout.buffers]; rw [hDescSub]
          exact hWinM.readAt (k := 712) (n := 16) (by decide) (by decide)
        · dsimp only [Quantization.Layout.buffers]
          change memLoad m (tr + 176) 64 = memLoad k (tr + 176) 64
          rw [show tr + 176 = (tr + 176) + BitVec.ofNat 64 0 by bv_omega]
          exact hDescKeptM 0 64 (by decide)
        · dsimp only [Quantization.Layout.buffers]
          change memLoad m ((tr + 176) + BitVec.ofNat 64 8) 64 = memLoad k (tr + 184) 64
          rw [show tr + 184 = (tr + 176) + BitVec.ofNat 64 8 by bv_omega]
          exact hDescKeptM 8 64 (by decide)
        · rw [hGsAddr]; exact ew.readable (hPushFrame.readable tc.gs.1)
        · rw [hGsAddr]; exact hGsValM
        · intro hne; dsimp only [Quantization.Layout.buffers]
          have hSub : Within (sc, 4) (sc, 16384) := ⟨Nat.le_refl _, by dsimp only; omega⟩
          exact (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩
            (hStackRangeDisjAlloc (hXsOwn hne)
              (by dsimp only; rw [hDescNat]; omega) (by dsimp only; rw [hDescNat]; omega))).symm
        · intro hne
          rw [hBufSp, hBufSpSub12]; dsimp only [Quantization.Layout.buffers]
          have hSub : Within (sc, 4) (sc, 16384) := ⟨Nat.le_refl _, by dsimp only; omega⟩
          exact (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩
            (hStackRangeDisjAlloc (hXsOwn hne)
              (by dsimp only; rw [hBotNat]; omega) (by dsimp only; rw [hBotNat]; omega))).symm
      · dsimp only; rw [hCSpNat]; omega
      · rw [hBot]; exact hWinM.readAt (k := 3812) (n := 92) (by decide) (by decide)
      · rw [hBot]; exact hWinM.writeAt (k := 3812) (n := 92) (by decide) (by decide)
      · rw [hBot]; exact Or.inr (by dsimp only; rw [hBotNat, hDescNat]; omega)
      · rw [hBot, hGsAddr]; exact Or.inl (by dsimp only; rw [hGsNat, hBotNat]; omega)
      · intro hne; rw [hBot]
        have hSub : Within (sc, 4) (sc, 16384) := ⟨Nat.le_refl _, by dsimp only; omega⟩
        exact (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩
          (hStackRangeDisjAlloc (hXsOwn hne)
            (by dsimp only; rw [hBotNat]; omega) (by dsimp only; rw [hBotNat]; omega))).symm
    · intro w hw
      change w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (memLoad m (word v 4 + 112) 64, 16) w
      rw [hDescEq]
      simp only [AttentionNorm.preparedWrites, List.mem_append] at hw
      rcases hw with (hN | hP) | hS
      · rcases hNormRange w hN with ⟨lo, hi⟩ | rfl
        · exact ⟨by omega, Or.inr (by dsimp only; rw [hDescNat]; omega)⟩
        · exact ⟨hXbR.1, (hStackRangeDisjAlloc hXbOwn
            (by dsimp only; rw [hDescNat]; omega) (by dsimp only; rw [hDescNat]; omega)).symm⟩
      · rcases hPrepRange w hP with ⟨lo, hi⟩ | ⟨lo, hi⟩
        · exact ⟨by omega, Or.inr (by dsimp only; rw [hDescNat]; omega)⟩
        · exact ⟨by omega, Or.inr (by dsimp only; rw [hDescNat]; omega)⟩
      · obtain ⟨lo, hi⟩ := hSetupRange w hS
        exact ⟨by omega, Or.inr (by dsimp only; rw [hDescNat]; omega)⟩
    · intro w hw
      change w.1.toNat + w.2 ≤ Memory.userLimit ∧
        NumDisjoint (Compute.Quantize.groupSize Img.place_quantize, 4) w
      rw [hGsAddr]
      simp only [AttentionNorm.preparedWrites, List.mem_append] at hw
      rcases hw with (hN | hP) | hS
      · rcases hNormRange w hN with ⟨lo, hi⟩ | rfl
        · exact ⟨by omega, Or.inl (by dsimp only; rw [hGsNat]; omega)⟩
        · exact ⟨hXbR.1, (allocApartForeign hs.inv hXbOwn p.layout.dataSeg gsWithinData).symm⟩
      · rcases hPrepRange w hP with ⟨lo, hi⟩ | ⟨lo, hi⟩
        · exact ⟨by omega, Or.inl (by dsimp only; rw [hGsNat]; omega)⟩
        · exact ⟨by omega, Or.inl (by dsimp only; rw [hGsNat]; omega)⟩
      · obtain ⟨lo, hi⟩ := hSetupRange w hS
        exact ⟨by omega, Or.inl (by dsimp only; rw [hGsNat]; omega)⟩
  exact ⟨hNormIn, hQuantIn⟩

/-- End-to-end `CallsSegment` closure on the `xq`-null branch (`s->xq.q = 0 ∨ s->xq.s = 0`),
    matching `PositionStep.ChatPositionQuantNullFault` (`extra := 0`, `Loop.modelBudget`). -/
theorem xqFaultSegment {l : Launch} {entry : KernelState} {Hinit : HeapState}
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    {tokens : BitVec 64} {s : Compute.Greedy.Site} {pos : Nat} {fresh : Bool}
    {acc : List α} {regs : Regs} {k : KernelData} {H H0 : HeapState}
    {phase : ChatInputPhase} {epoch : KernelData} {user : List UInt8}
    (selected : Loop.Selected ⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩
      s pos fresh regs k)
    (mem : Loop.PipeMemoryAt l ⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩
      k H phase epoch user)
    (p : ChatPersistent l entry k)
    (hs : MainHeapState l entry k H0)
    (tc : ChatTransformerCompute H0 k (mainBase entry))
    (trArg : word (chatCaller entry).args 7 = mainBase entry + 80)
    (mxcsr : Rope.Powf.DefaultControl (chatCaller entry).args)
    (hole : (Memory.space k).mappingAt? 0 = none)
    (low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space k))
    (process : Llama2c.BuildTokenizer.FaultProcess k l.tid)
    (logged : Public.Logged obs base acc)
    (hPos : pos < 512)
    (hNull : memLoad k (mainBase entry + 80 + 176) 64 = 0 ∨
      memLoad k (mainBase entry + 80 + 184) 64 = 0) :
    let a := chatActivation l entry Hinit (ChatPersistent l entry) chatExit (ChatFault l)
    CallsSegment L l.tid obs
      (CallsEnd Img.image Public.outcomes a st l.tid obs base · · K)
      Loop.modelBudget acc ((ForwardSite.block s regs k).withStack st) := by
  exact ForwardSite.faultSegment
    (a := chatActivation l entry Hinit (ChatPersistent l entry) chatExit (ChatFault l))
    (.xq _ _ (xqFaultInput selected mem p hs tc trArg mxcsr hPos hNull))
    hole low process mem.task logged
    (fun _ _ cert hDisj hHist => ChatFault.ofQuantize (K := K) rfl cert hDisj hHist)

end ProvableZdr.Llama2c.ChatLoop

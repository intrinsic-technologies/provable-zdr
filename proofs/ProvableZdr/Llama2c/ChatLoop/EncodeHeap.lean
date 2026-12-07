import ProvableZdr.Llama2c.ChatLoop.ChatPersistent
import ProvableZdr.Llama2c.Calls.HeapStatics
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre
import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.BuildTokenizer.EncodePipeContract
import ProvableZdr.Llama2c.BuildTokenizer.RecordApart
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords

/-! Heap admission and invariant transport across `encode`'s `malloc(512000)`,
    `malloc(57)`, tail `free(scratch)`, and pure stack/heap write phases. -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Mallocng Musl.Stdio Llama2c.Calls
open Main.Cleanup (transformerField)

/-! ### Bitvector & memory helpers -/

theorem bv_sub_sub_enc (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem bv_sub_add_enc (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [eq]; bv_omega

private theorem trOff_bounds {i : Nat} (hi : i < 26) :
    let off := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
    80 + off + 8 ≤ 384 := by
  dsimp only
  by_cases h1 : i < 2
  · simp [h1]; omega
  · by_cases h2 : i < 9
    · simp [h1, h2]; omega
    · by_cases h3 : i = 9
      · simp [h3]
      · simp [h1, h2, h3]; omega

private theorem mainBase_sub_968_enc (entry : KernelState) :
    mainBase entry = (mainBase entry + 968) - BitVec.ofNat 64 968 := by
  generalize mainBase entry = x; bv_omega

private theorem mainBase_add_384_enc (entry : KernelState) :
    mainBase entry + 384 = (mainBase entry + 968) - BitVec.ofNat 64 584 := by
  generalize mainBase entry = x; bv_omega

private theorem chatSp_add_92_enc (entry : KernelState) :
    Alloc.sp (chatCaller entry) + 92 = (mainBase entry + 968) - BitVec.ofNat 64 3260 := by
  rw [chatCaller_sp_eq]; generalize mainBase entry + 968 = x; bv_omega

private theorem numDisjoint_sub_enc {a b c : Range} (disj : NumDisjoint a b)
    (lo : b.1.toNat ≤ c.1.toNat) (hi : c.1.toNat + c.2 ≤ b.1.toNat + b.2) :
    NumDisjoint a c := by
  rcases disj with h | h
  · exact Or.inl (Nat.le_trans h lo)
  · exact Or.inr (Nat.le_trans hi h)

private theorem writable_congr_code_enc {c1 c2 m p n} (h : c1 = c2) :
    Writable c1 m p n → Writable c2 m p n := by
  subst h; exact id

theorem alloc_ne_zero_enc {E m H p n} (inv : HeapInv E m H) (h : (p, n) ∈ H.allocs) :
    p ≠ 0 := by
  obtain ⟨r, hr, _, hLo, _⟩ := inv.1.allocsGroup (p, n) h
  have hAbove := inv.1.regionsAboveZero r hr
  intro hZ; subst hZ
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  have hPg : BackingStore.pageSize = 4096 := rfl
  dsimp only at hLo
  omega

theorem pointerKeys_enc {E m J} (inv : HeapInv E m J) :
    J.allocs.Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold HeapState.allocs
  apply List.pairwise_filterMap.mpr
  have keys : J.slots.Pairwise (fun a b => (a.owner, a.idx) ≠ (b.owner, b.idx)) :=
    List.pairwise_map.mp inv.1.slotKeys
  apply keys.imp_of_mem
  intro a b ha hb different x hx y hy
  cases oa : a.occ with
  | group _ => simp [oa] at hx
  | user n =>
    cases ob : b.occ with
    | group _ => simp [ob] at hy
    | user k =>
      simp [oa] at hx; simp [ob] at hy
      subst x; subst y
      exact fun eqn => different (Mallocng.Calloc.same_key_of_ptr inv ha hb eqn)

theorem memLoad_of_bytesKept_sub_enc {m m' : KernelData} {A : List Range}
    (hKept : BytesKept m m' A) {base a : Ptr} {len off bits : Nat}
    (hMem : (base, len) ∈ A) (hAddr : a = base + BitVec.ofNat 64 off)
    (hFit : off + bits / 8 ≤ len) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr; intro i hi
  have eqA : a + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (off + i) := by
    rw [hAddr, BitVec.ofNat_add]; bv_omega
  rw [eqA]
  exact hKept (base, len) hMem (off + i) (by omega)

/-! ### Keep-range lists for `encode`'s `malloc`s and tail `free` -/

/-- Kept ranges across `encode`'s `malloc(512000)` and `malloc(57)`:
    the checkpoint mapping, the entire active stack `[rsp_enc, top + 56)`
    (covering `encode`'s saved registers/spills, `chat`'s frame, `user`,
    `rendered`, `Epilogue.Saved`, and `main`'s frame), static stdio, and
    shutdown/TID cells. -/
def encodeMallocKeep (entry : KernelState) : List Range :=
  chatCheckpoint entry :: ((mainBase entry + 968) - BitVec.ofNat 64 3448, 3504) ::
    FileHeap.staticRanges ++ chatExitRanges

/-- Kept ranges across `encode`'s tail `free(scratch)`:
    the checkpoint mapping, `[Alloc.sp, top + 56)` (covering `sp+92` for
    `*n_tokens`, all chat slots, `user`, `rendered`, `Epilogue.Saved`, and
    `main`'s frame), static stdio, and shutdown/TID cells. -/
def encodeFreeKeep (entry : KernelState) : List Range :=
  chatCheckpoint entry :: ((mainBase entry + 968) - BitVec.ofNat 64 3352, 3408) ::
    FileHeap.staticRanges ++ chatExitRanges

theorem encodeFreeKeep_count_covered (entry : KernelState) :
    FileHeap.Covered (encodeFreeKeep entry) (Alloc.sp (chatCaller entry) + 92) 4 := by
  refine ⟨(mainBase entry + 968) - BitVec.ofNat 64 3352, 3408, 92,
    by simp [encodeFreeKeep], ?_, by decide⟩
  rw [chatCaller_sp_eq]; rfl

/-! ### Additional physical invariants carried across `encode` -/

/-- Exact extra invariants beyond `ChatPersistent l entry m` required by
    `encode`'s verified contract (`Llama2c.BuildTokenizer.Encode.Ready`) and
    preserved across every `encode` invocation. -/
structure ChatEncodeExtras (l : Launch) (entry : KernelState) (m : KernelData)
    (H : HeapState) (need : Nat) : Prop where
  mainHeap : MainHeapState l entry m H
  maxTokenLen : memLoad m (mainBase entry + 368 + 28) 32 = 27
  sortedValid : ∀ (t : Llama2c.BuildTokenizer.Tables) (sorted : BitVec 64),
    memLoad m (mainBase entry + 368) 64 = t.vocab →
    memLoad m (mainBase entry + 384) 64 = sorted →
    sorted ≠ 0 →
    ∃ src, Llama2c.BuildTokenizer.Encode.Sorted m sorted src ∧
      ∀ i < 32000, memLoad m (SortTree.cell sorted i) 64 = t.ptr m (src i)
  hole : (Memory.space m).mappingAt? 0 = none
  low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space m)
  process : Llama2c.BuildTokenizer.FaultProcess m l.tid
  dataRoom : Mallocng.DataRoom m H need

/-- Extract the 6 MXCSR exception-mask bits (`extractLsb' 7 6`) from
    `savedControls` equality (`mxcsrControlBits` captures bits `6..15`). -/
theorem mxcsrMasks_of_controls {v w : Regs}
    (hEq : savedControls v = savedControls w)
    (hMask : (w[39].get 32).extractLsb' 7 6 = 63) :
    (v[39].get 32).extractLsb' 7 6 = 63 := by
  have hCtrl : Prelude.Execution.CallingConvention.mxcsrControlBits (v[39].get 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits (w[39].get 32) :=
    congrArg Prod.snd hEq
  unfold Prelude.Execution.CallingConvention.mxcsrControlBits at hCtrl
  rw [← hMask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hBit := congrArg (fun x : BitVec 10 => x.getLsbD (1 + i)) hCtrl
  simp only [BitVec.getLsbD_extractLsb', show 1 + i < 10 by omega, hi, decide_true, Bool.true_and] at hBit ⊢
  rw [show 6 + (1 + i) = 7 + i by omega] at hBit
  exact hBit

/-! ### Static `.rodata` witnesses for `encode` -/

theorem rodataCString_enc {m : KernelData} (ro : RodataAtLaunch m)
    (ptr : Ptr) (bs : List UInt8) (n : Nat) (hLen : bs.length + 1 = n)
    (hNoZero : (0 : UInt8) ∉ bs)
    (hLo : 0x413000 ≤ ptr.toNat)
    (hHi : ptr.toNat + n ≤ 0x415de8)
    (hBytes : ∀ i : Fin n, romByte (ptr.toNat + i.val) = (bs ++ [0]).getD i.val 0) :
    CString m ptr bs := by
  refine ⟨hNoZero, ro.access ptr (bs.length + 1) hLo (hLen ▸ hHi), ?_⟩
  intro i hi
  have hi' : i < n := by simp at hi; omega
  have addr : (ptr + BitVec.ofNat 64 i).toNat = ptr.toNat + i :=
    toNat_add_ofNat (Nat.le_trans hHi (by decide)) hi'
  have byte := ro.byte (ptr + BitVec.ofNat 64 i) (by omega) (by omega)
  rw [addr, hBytes ⟨i, hi'⟩, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at byte
  simpa [memLoad] using congrArg UInt8.toBitVec byte

private theorem dummySpaceBytes : ∀ i : Fin 2,
    romByte ((0x4130c5 : BitVec 64).toNat + i.val) = (([32] ++ [0]) : List UInt8).getD i.val 0 := by
  decide +kernel

private theorem pairFormatBytes : ∀ i : Fin 5,
    romByte ((0x41309b : BitVec 64).toNat + i.val) =
      (Musl.Stdio.Formats.StringFormat.pair.template ++ [0]).getD i.val 0 := by
  decide +kernel

theorem dummySpaceCString {m : KernelData} (ro : RodataAtLaunch m) :
    CString m 0x4130c5 [32] :=
  rodataCString_enc ro 0x4130c5 [32] 2 (by decide) (by decide) (by decide) (by decide) dummySpaceBytes

theorem pairFormatCString {m : KernelData} (ro : RodataAtLaunch m) :
    CString m 0x41309b Musl.Stdio.Formats.StringFormat.pair.template :=
  rodataCString_enc ro 0x41309b Musl.Stdio.Formats.StringFormat.pair.template 5
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) pairFormatBytes

theorem initialScoreReadable {m : KernelData} (ro : RodataAtLaunch m) :
    Readable m 0x41374c 4 :=
  ro.access 0x41374c 4 (by decide) (by decide)

/-! ### `HeapPre` builders for `encode` -/

private theorem staticRanges_off_and_readable_enc {l entry H m}
    (p : ChatPersistent l entry m) (inv : HeapInv (heapEnv l) m H)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    {k : Range} (hk : k ∈ FileHeap.staticRanges) :
    ((∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧ NumDisjoint k (errnoAddr 0x418078, 4)) ∧
    Readable m k.1 (max 1 k.2) := by
  have hMeta : Within (keepRange k) (0x416fa0, 0x1220) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧ NumDisjoint k (errnoAddr 0x418078, 4) := by
    simp only [FileHeap.staticRanges, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by unfold Within keepRange; decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩
  have hOff : (∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧ NumDisjoint k (errnoAddr 0x418078, 4) :=
    ⟨fun r hr => NumDisjoint.within hMeta.1 ⟨Nat.le_refl _, Nat.le_refl _⟩
      (inv.1.regionsForeign r hr _ p.layout.dataSeg).symm, hMeta.2⟩
  refine ⟨hOff, ?_⟩
  simp only [FileHeap.staticRanges, List.mem_cons, List.not_mem_nil, or_false] at hk
  have samePage {a b : Nat} (h : a / BackingStore.pageSize = b / BackingStore.pageSize) :
      (Memory.space m).mappingAt? a = (Memory.space m).mappingAt? b := by
    unfold AddressSpace.mappingAt?; rw [h]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stdio.staticIn.readable
  · exact stdio.staticOut.readable
  · exact stdio.staticErr.readable
  · have hHead := stdio.listHead.1
    refine ⟨by decide, fun i hi => ?_⟩
    have hSame : (0x4177c0 : Nat) / BackingStore.pageSize = ((0x4177c8 : BitVec 64).toNat + i) / BackingStore.pageSize := by
      change 0x4177c0 / 4096 = (0x4177c8 + i) / 4096; omega
    have h0 := hHead.2 0 (by decide)
    rw [show (0x4177c0 : BitVec 64).toNat + 0 = 0x4177c0 by decide] at h0
    rwa [← samePage hSame]
  · have hBuf := stdio.staticIn.bufRead
    refine ⟨by decide, fun i hi => ?_⟩
    by_cases h8 : i < 8
    · have hSame : (0x4177e8 : Nat) / BackingStore.pageSize = ((0x4177e0 : BitVec 64).toNat + i) / BackingStore.pageSize := by
        change 0x4177e8 / 4096 = (0x4177e0 + i) / 4096; omega
      have h0 := hBuf.2 0 (by decide)
      rw [show (FileKind.stdin.buffer stdin).toNat + 0 = 0x4177e8 by unfold FileKind.buffer; decide] at h0
      rwa [← samePage hSame]
    · have hEq : (0x4177e0 : BitVec 64).toNat + i = (FileKind.stdin.buffer stdin).toNat + (i - 8) := by
        unfold FileKind.buffer; change 0x4177e0 + i = 0x4177e8 + (i - 8); omega
      rw [hEq]; exact hBuf.2 (i - 8) (by change i - 8 < 1024; omega)
  · have hBuf := stdio.staticOut.bufRead
    refine ⟨by decide, fun i hi => ?_⟩
    by_cases h8 : i < 8
    · have hSame : (0x417c08 : Nat) / BackingStore.pageSize = ((0x417c00 : BitVec 64).toNat + i) / BackingStore.pageSize := by
        change 0x417c08 / 4096 = (0x417c00 + i) / 4096; omega
      have h0 := hBuf.2 0 (by decide)
      rw [show (FileKind.stdout.buffer stdout).toNat + 0 = 0x417c08 by unfold FileKind.buffer; decide] at h0
      rwa [← samePage hSame]
    · have hEq : (0x417c00 : BitVec 64).toNat + i = (FileKind.stdout.buffer stdout).toNat + (i - 8) := by
        unfold FileKind.buffer; change 0x417c00 + i = 0x417c08 + (i - 8); omega
      rw [hEq]; exact hBuf.2 (i - 8) (by change i - 8 < 1024; omega)
  · have r0 := (stdio.references (0x416fc0, stderr) (by simp)).1
    have r1 := (stdio.references (0x416fc8, stdin) (by simp)).1
    have r2 := (stdio.references (0x416fd0, stdout) (by simp)).1
    refine ⟨by decide, fun i hi => ?_⟩
    by_cases h1 : i < 8
    · exact r0.2 i h1
    · by_cases h2 : i < 16
      · have hEq : (0x416fc0 : BitVec 64).toNat + i = (0x416fc8 : BitVec 64).toNat + (i - 8) := by
          change 0x416fc0 + i = 0x416fc8 + (i - 8); omega
        rw [hEq]; exact r1.2 (i - 8) (by omega)
      · have hEq : (0x416fc0 : BitVec 64).toNat + i = (0x416fd0 : BitVec 64).toNat + (i - 16) := by
          change 0x416fc0 + i = 0x416fd0 + (i - 16); omega
        rw [hEq]; exact r2.2 (i - 16) (by omega)
  · exact (stdio.references (0x417008, stderr) (by simp)).1
  · exact (stdio.references (0x417108, stdin) (by simp)).1
  · exact (stdio.references (0x417208, stdout) (by simp)).1
  · exact stdio.noThreads.1
  · exact stdio.needLocks.1
  · exact stdio.listLock.1
  · exact stdio.listHead.1

/-- Generic `HeapPre` builder for any allocator call inside `encode` whose RSP is
    `(mainBase entry + 968) - rspOff`, scratch depth is `depth`, and stack keep
    band is `((mainBase entry + 968) - keepOff, keepLen)` strictly above `d.rsp`. -/
theorem encodeHeapPre_gen {l entry H m} {d : Call} {rspOff keepOff keepLen depth : Nat}
    {request : Option Nat}
    (p : ChatPersistent l entry m)
    (hs : MainHeapState l entry m H)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (hm : d.mem = m)
    (hSp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 rspOff)
    (hRspDepth : rspOff + depth ≤ 32712)
    (hKeepOff : keepOff ≤ rspOff)
    (hKeepLen : 1 ≤ keepLen ∧ keepLen ≤ keepOff + 56)
    (hRet : d.Returnable)
    (hFs : word d.args 53 = 0x418078)
    (hDf : d.args[22].get 1 = 0)
    (hAlign : d.rsp.toNat % 16 = 8)
    (hRoom : ∀ n, request = some n → n ≤ 9223372036854771710 → DataRoom m H (Budget.need n)) :
    let keep := chatCheckpoint entry ::
      ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) ::
      FileHeap.staticRanges ++ chatExitRanges
    HeapPre ⟨d, heapEnv l, H, 0x418078, keep⟩ d.args d.mem depth request := by
  intro keep
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hBaseWin := p.window.base
  obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
  rw [hBaseWin] at fxLo fxHi
  have hWinOff : OffHeapRange H (windowRange (mainBase entry + 968) 32712 56) := by
    have hLowW : (windowRange (mainBase entry + 968) 32712 56).1.toNat +
        (windowRange (mainBase entry + 968) 32712 56).2 ≤ Memory.userLimit := by
      dsimp only [windowRange]; rw [hBaseWin]; omega
    refine ⟨hLowW, fun r hr => ?_, ?_, fun f hf => ?_⟩
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
        (by unfold Within windowRange; dsimp only; rw [hBaseWin]; exact ⟨fxLo, fxHi⟩)
        (hs.inv.1.regionsForeign r hr fx hfx)
    · exact .inl (by dsimp only [windowRange]; rw [hBaseWin]
                     have : ctxAddr.toNat + ctxSize ≤ 0x419000 := by decide
                     omega)
    · have hFHi : f.range.1.toNat + f.range.2 ≤ 0x419000 := by
        have hAll : ∀ g ∈ rodataFields ++ globalFields, g.range.1.toNat + g.range.2 ≤ 0x419000 := by decide +kernel
        exact hAll f hf
      exact .inl (by dsimp only [windowRange]; rw [hBaseWin]; omega)
  have hDataOff (w : Range) (hw : Within w (0x416fa0, 0x1220))
      (hwCtx : NumDisjoint (ctxAddr, ctxSize) w)
      (hwStat : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range w) :
      OffHeapRange H w :=
    ⟨Nat.le_trans hw.2 (by decide),
     fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw (hs.inv.1.regionsForeign r hr _ p.layout.dataSeg),
     hwCtx, hwStat⟩
  have hTpOff : OffHeapRange H (0x418078, 8) :=
    hDataOff _ (by unfold Within; decide) (by unfold NumDisjoint; decide)
      (by intro f hf
          have hAll : ∀ g ∈ rodataFields ++ globalFields,
              g.range.1.toNat + g.range.2 ≤ (0x418078 : Ptr).toNat ∨ (0x418078 : Ptr).toNat + 8 ≤ g.range.1.toNat := by
            decide +kernel
          exact hAll f hf)
  have hErrOff : OffHeapRange H (errnoAddr 0x418078, 4) :=
    hDataOff _ (by unfold Within; decide) (by unfold NumDisjoint; decide)
      (by intro f hf
          have hAll : ∀ g ∈ rodataFields ++ globalFields,
              g.range.1.toNat + g.range.2 ≤ (errnoAddr 0x418078).toNat ∨ (errnoAddr 0x418078).toNat + 4 ≤ g.range.1.toNat := by
            decide +kernel
          exact hAll f hf)
  have hStackBand : InWindow (mainBase entry + 968) 32712 56
      ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) :=
    ⟨keepOff, by omega, hKeepLen.2, rfl⟩
  have hMap := hs.mapping
  have hCkEq : chatCheckpoint entry = (memLoad m (mainBase entry + 80 + 272) 64, 7160352768) := by
    rw [hMap.1]; rfl
  have hCkData : NumDisjoint (chatCheckpoint entry) (0x416fa0, 0x1220) := by
    rw [hCkEq]; exact hMap.2.2.2.1 _ p.layout.dataSeg
  have hHere : HeapHere (heapEnv l) H 0x418078 keep m (mainBase entry + 968) 32712 56 := by
    refine {
      window := p.window
      inv := hs.inv
      sys := p.sys
      errno := p.errno
      tpOut := ⟨by decide, .inl (Nat.le_trans (by decide : (0x418078 : Ptr).toNat + 8 ≤ 0x419000) hSb)⟩
      stackOff := hWinOff
      tpOff := hTpOff
      errnoOff := hErrOff
      auxv := fun hZ => (hs.initDone_ne_zero hZ).elim
      keepOff := fun k hk => by
        dsimp only [keep] at hk
        rcases List.mem_cons.mp hk with rfl | h1
        · have hKr : keepRange (chatCheckpoint entry) = chatCheckpoint entry := rfl
          rw [hKr]
          exact ⟨fun r hr => by rw [hCkEq]; exact hMap.2.2.2.2.1 r hr,
            numDisjoint_sub_enc hCkData (by decide) (by decide),
            numDisjoint_sub_enc hCkData (by decide) (by decide)⟩
        · rcases List.mem_cons.mp h1 with rfl | h2
          · have hKr : keepRange ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) =
                ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) := by
              unfold keepRange; simp [Nat.max_eq_right hKeepLen.1]
            have hOff := HeapHere.offWindow hWinOff p.window hStackBand
            rw [hKr]
            have hSub := HeapHere.within p.window hStackBand
            unfold Within at hSub; simp only [hBaseWin] at hSub
            have hEO := p.layout.errnoOut
            exact ⟨fun r hr => (hOff.regions r hr).symm, hOff.ctx.symm,
              by rcases hEO.2 with lo | hi <;> unfold NumDisjoint <;> dsimp only <;> omega⟩
          · rcases List.mem_append.mp h2 with hStatic | hExit
            · exact (staticRanges_off_and_readable_enc p hs.inv stdio hStatic).1
            · exact chatExitRanges_off hs.inv p.layout.dataSeg hExit
      keepMapped := fun k hk => by
        dsimp only [keep] at hk
        rcases List.mem_cons.mp hk with rfl | h1
        · rw [hCkEq]; exact hMap.2.2.2.2.2
        · rcases List.mem_cons.mp h1 with rfl | h2
          · have hMax : max 1 keepLen = keepLen := Nat.max_eq_right hKeepLen.1
            rw [hMax]; exact p.window.readAt (by omega) hKeepLen.2
          · rcases List.mem_append.mp h2 with hStatic | hExit
            · exact (staticRanges_off_and_readable_enc p hs.inv stdio hStatic).2
            · exact chatExitRanges_readable p.exitReads hExit
    }
  apply hHere.pre p.layout.codeEq hm hSp hRspDepth (by decide) hRet hFs hDf hAlign p.layout.errnoOut hRoom
  intro x hx
  have hScrNat : ((mainBase entry + 968) - BitVec.ofNat 64 (rspOff + depth)).toNat =
      (mainBase entry + 968).toNat - (rspOff + depth) := p.window.at_ hRspDepth
  dsimp only [keep] at hx
  rcases List.mem_cons.mp hx with rfl | h1
  · have hScrIn : Within ((mainBase entry + 968) - BitVec.ofNat 64 (rspOff + depth), depth) fx := by
      unfold Within; dsimp only; rw [hScrNat]; omega
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hScrIn (by rw [hCkEq]; exact hMap.2.2.2.1 fx hfx)
  · rcases List.mem_cons.mp h1 with rfl | h2
    · have hBandNat : ((mainBase entry + 968) - BitVec.ofNat 64 keepOff).toNat =
          (mainBase entry + 968).toNat - keepOff := p.window.at_ (by omega)
      exact .inr (by dsimp only; omega)
    · have hSubData : Within x (0x416fa0, 0x1220) := by
        rcases List.mem_append.mp h2 with hStatic | hExit
        · simp only [FileHeap.staticRanges, List.mem_cons, List.not_mem_nil, or_false] at hStatic
          rcases hStatic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (unfold Within; decide)
        · simp only [chatExitRanges, List.mem_cons, List.not_mem_nil, or_false] at hExit
          rcases hExit with rfl | rfl | rfl | rfl | rfl <;> (unfold Within; decide)
      have hDataHi : (0x416fa0 : Ptr).toNat + 0x1220 ≤ 0x419000 := by decide
      have hXHi : x.1.toNat + x.2 ≤ 0x419000 := Nat.le_trans hSubData.2 hDataHi
      exact .inl (by dsimp only; omega)

/-! ### Unified `HeapPost` transport across `malloc(512000)`, `malloc(57)`, and `free(scratch)` -/

private theorem pipeFrameAfterHeap_enc {l c o H' depth request}
    (old : PipeFrame l { l.initial with external := c.call.mem })
    (post : HeapPost c o H' depth request) :
    PipeFrame l { l.initial with external := o.store } := by
  obtain ⟨t, task, ph, k, hcur, hfound, hExp, hEq, _, _⟩ := post.frame.kernel
  have sameAfterPh : PipeFrame l { l.initial with external := c.call.mem.setTask t { task with phase := ph } } := by
    have descEq (fd : DescriptorNumber) :
        LinuxUserPrelude.descriptorFile? { l.initial with external := c.call.mem.setTask t { task with phase := ph } } l.tid fd =
        LinuxUserPrelude.descriptorFile? { l.initial with external := c.call.mem } l.tid fd := by
      unfold LinuxUserPrelude.descriptorFile?
      by_cases h : l.tid = t
      · subst h; simp only [task?_setTask, hfound, ↓reduceIte]; rfl
      · simp only [task?_setTask, Ne.symm h, ↓reduceIte]; rfl
    have idEq (fd : DescriptorNumber) :
        descriptionId? { l.initial with external := c.call.mem.setTask t { task with phase := ph } } l.tid fd =
        descriptionId? { l.initial with external := c.call.mem } l.tid fd := by
      unfold descriptionId?
      by_cases h : l.tid = t
      · subst h; simp only [task?_setTask, hfound, ↓reduceIte]; rfl
      · simp only [task?_setTask, Ne.symm h, ↓reduceIte]; rfl
    exact ⟨(descEq 0).trans old.stdin, (descEq 1).trans old.stdout, (descEq 2).trans old.stderr,
      fun fd h => (idEq fd).trans (old.identities fd h), old.source, old.closed, old.sink, old.reader⟩
  have afterExp : ∀ {a b : KernelData}, TimersExpired a b →
      PipeFrame l { l.initial with external := a } → PipeFrame l { l.initial with external := b } := by
    intro a b time
    induction time with
    | refl => exact fun h => h
    | expire tm found kind _ _ ih => exact fun h => ih (Main.BuildTokenizerSampler.pipeFrameAfterExpiry _ tm h found kind)
  have atK := afterExp hExp sameAfterPh
  have hTasks : o.store.tasks = k.tasks := by have := congrArg KernelData.tasks hEq; exact this
  have hFts : o.store.fileTables = k.fileTables := by have := congrArg KernelData.fileTables hEq; exact this
  have hOf : o.store.openFiles = k.openFiles := by have := congrArg KernelData.openFiles hEq; exact this
  have hPipes : o.store.pipes = k.pipes := by have := congrArg KernelData.pipes hEq; exact this
  have descK (fd : DescriptorNumber) :
      LinuxUserPrelude.descriptorFile? { l.initial with external := o.store } l.tid fd =
      LinuxUserPrelude.descriptorFile? { l.initial with external := k } l.tid fd := by
    simp only [LinuxUserPrelude.descriptorFile?, KernelData.task?, KernelData.fileTable?, hTasks, hFts, hOf]
  have idK (fd : DescriptorNumber) :
      descriptionId? { l.initial with external := o.store } l.tid fd =
      descriptionId? { l.initial with external := k } l.tid fd := by
    simp only [descriptionId?, KernelData.task?, KernelData.fileTable?, hTasks, hFts]
  exact ⟨(descK 0).trans atK.stdin, (descK 1).trans atK.stdout, (descK 2).trans atK.stderr,
    fun fd h => (idK fd).trans (atK.identities fd h),
    by simpa only [KernelData.pipe?, hPipes] using atK.source,
    by simpa only [KernelData.pipeHasWriter, hOf] using atK.closed,
    by simpa only [KernelData.pipe?, hPipes] using atK.sink,
    by simpa only [KernelData.pipeHasReader, KernelData.pipe?, hOf, hPipes] using atK.reader⟩

private theorem fileRepAfterHeap_enc {c o H' p kind depth request rsp}
    (oldInv : HeapInv c.E c.call.mem c.H) (post : HeapPost c o H' depth request)
    (layout : Llama2c.ReadCheckpoint.StdioLayout c.E c.tp rsp 32712 56)
    (rep : FileRep c.call.mem p kind)
    (hFile : (p, Musl.Stdio.fileBytes) ∈ c.keep)
    (hFileData : Within (p, Musl.Stdio.fileBytes) (0x416fa0, 0x1220))
    (hBufData : Within (kind.buffer p, kind.capacity) (0x416fa0, 0x1220)) :
    FileRep o.store p kind := by
  have fFor : FileHeap.Foreign c.E p Musl.Stdio.fileBytes :=
    ⟨_, layout.dataSeg, hFileData.1, hFileData.2⟩
  have bFor : FileHeap.Foreign c.E (kind.buffer p) kind.capacity :=
    ⟨_, layout.dataSeg, hBufData.1, hBufData.2⟩
  exact rep.words
    (FileHeap.foreignReadable oldInv post fFor rep.readable)
    (writable_congr_code_enc layout.codeEq
      (FileHeap.foreignWritable oldInv post fFor (writable_congr_code_enc layout.codeEq.symm rep.writable) layout.instructions))
    (FileHeap.foreignReadable oldInv post bFor rep.bufRead)
    (writable_congr_code_enc layout.codeEq
      (FileHeap.foreignWritable oldInv post bFor (writable_congr_code_enc layout.codeEq.symm rep.bufWrite) layout.instructions))
    (fun off bits member => FileHeap.fieldKept post.keep hFile (repWordsFit _ member).2)

private theorem currentProcessAfterHeap_enc {m m' : KernelData} (k : KernelKept m m') :
    m'.currentProcess? = m.currentProcess? := by
  obtain ⟨t, task, ph, mid, hcur, hfound, hExp, hEq, _, _⟩ := k
  have hRest := timers_rest hExp
  have hCurM : mid.current = m.current := by
    have := congrArg KernelData.current hRest
    simpa [KernelData.setTask] using this
  have hTasksM : mid.tasks = (m.setTask t { task with phase := ph }).tasks := by
    have := congrArg KernelData.tasks hRest; exact this
  have hProcM : mid.processes = m.processes := by
    have := congrArg KernelData.processes hRest; exact this
  have hCur' : m'.current = m.current :=
    (show m'.current = mid.current by have := congrArg KernelData.current hEq; exact this).trans hCurM
  have hTasks' : m'.tasks = (m.setTask t { task with phase := ph }).tasks :=
    (show m'.tasks = mid.tasks by have := congrArg KernelData.tasks hEq; exact this).trans hTasksM
  have hProc' : m'.processes = m.processes :=
    (show m'.processes = mid.processes by have := congrArg KernelData.processes hEq; exact this).trans hProcM
  have hCurTask : m'.currentTask? = some { task with phase := ph } := by
    unfold KernelData.currentTask?
    rw [hCur', hcur]
    change m'.task? t = _
    unfold KernelData.task?
    rw [hTasks']
    change (m.setTask t { task with phase := ph }).task? t = _
    rw [task?_setTask, ite_eq_left rfl]
  have hCurTaskM : m.currentTask? = some task := by
    simp only [KernelData.currentTask?, hcur]; exact hfound
  simp only [KernelData.currentProcess?, hCurTask, hCurTaskM, KernelData.process?, hProc']
  rfl

private theorem currentFileTableAfterHeap_enc {m m' : KernelData} (k : KernelKept m m') :
    m'.currentFileTable? = m.currentFileTable? := by
  obtain ⟨t, task, ph, mid, hcur, hfound, hExp, hEq, _, _⟩ := k
  have hRest := timers_rest hExp
  have hCurM : mid.current = m.current := by
    have := congrArg KernelData.current hRest
    simpa [KernelData.setTask] using this
  have hTasksM : mid.tasks = (m.setTask t { task with phase := ph }).tasks := by
    have := congrArg KernelData.tasks hRest; exact this
  have hFtM : mid.fileTables = m.fileTables := by
    have := congrArg KernelData.fileTables hRest; exact this
  have hCur' : m'.current = m.current :=
    (show m'.current = mid.current by have := congrArg KernelData.current hEq; exact this).trans hCurM
  have hTasks' : m'.tasks = (m.setTask t { task with phase := ph }).tasks :=
    (show m'.tasks = mid.tasks by have := congrArg KernelData.tasks hEq; exact this).trans hTasksM
  have hFt' : m'.fileTables = m.fileTables :=
    (show m'.fileTables = mid.fileTables by have := congrArg KernelData.fileTables hEq; exact this).trans hFtM
  have hCurTask : m'.currentTask? = some { task with phase := ph } := by
    unfold KernelData.currentTask?
    rw [hCur', hcur]
    change m'.task? t = _
    unfold KernelData.task?
    rw [hTasks']
    change (m.setTask t { task with phase := ph }).task? t = _
    rw [task?_setTask, ite_eq_left rfl]
  have hCurTaskM : m.currentTask? = some task := by
    simp only [KernelData.currentTask?, hcur]; exact hfound
  simp only [KernelData.currentFileTable?, hCurTask, hCurTaskM, KernelData.fileTable?, hFt']
  rfl

private theorem tableQuiet_of_kept_enc {m k : KernelData} {W : List Range}
    (fr : KeptBytes m k W) (q : ProvableZdr.Llama2c.MapWeights.TableQuiet m) :
    ProvableZdr.Llama2c.MapWeights.TableQuiet k := by
  obtain ⟨_, hEq⟩ := fr.eq
  intro tab htab fd ent hent
  have hFt : k.currentFileTable? = m.currentFileTable? := by rw [hEq]; rfl
  have hArm : armedTimers k = armedTimers m := by rw [hEq]; rfl
  rw [hArm]
  exact q tab (hFt.symm.trans htab) fd ent hent

theorem lowPagesAfterHeap_enc {c o H' depth request}
    (old : HeapWF c.E c.H) (post : HeapPost c o H' depth request)
    (header : ((0x400000 : BitVec 64), 0x190) ∈ c.E.foreign)
    (h : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space c.call.mem)) :
    Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space o.store) := by
  have away : OffHeap c.H H' 0x400000 := by
    intro r hr ⟨lo, hi⟩
    have separate := (List.mem_append.mp hr).elim (fun mem => old.regionsForeign r mem _ header)
      (fun mem => post.inv.1.regionsForeign r mem _ header)
    change r.base.toNat + r.len ≤ 0x400000 ∨ 0x400000 + 0x190 ≤ r.base.toNat at separate
    omega
  refine ⟨fun nil => h.header ((post.frame.mappings _ away).symm.trans nil), ?_⟩
  intro page lo mp hit
  cases g : mp.growsDown with
  | false => rfl
  | true =>
    have hitAt : (Memory.space o.store).mappingAt? (page * 4096) = some mp := by
      simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using hit
    obtain ⟨was, before, grew⟩ := post.growsDown hitAt g
    have at_ : (Memory.space c.call.mem).mapping? page = some was := by
      simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using before
    have hns := h.nonStack page lo was at_
    rw [grew] at hns; exact absurd hns (by decide)

theorem sortedAfterHeap_enc {m m' : KernelData} {t : Llama2c.BuildTokenizer.Tables}
    {E : HeapEnv} {H' : HeapState} {A : List Range} {sorted : BitVec 64} {src : Nat → Nat}
    (inv' : HeapInv E m' H')
    (hSortedMem : (sorted, 512000) ∈ H'.allocs ∧ (sorted, 512000) ∈ A)
    (hVocabMem : (t.vocab, 256000) ∈ A)
    (hPieceMem : ∀ j < 32000,
      (t.ptr m j, (Calls.Tokenizer.piece j).length + 1) ∈ H'.allocs ∧
      (t.ptr m j, (Calls.Tokenizer.piece j).length + 1) ∈ A)
    (hKept : BytesKept m m' A)
    (hSorted : Llama2c.BuildTokenizer.Encode.Sorted m sorted src)
    (hPtrs : ∀ i < 32000, memLoad m (SortTree.cell sorted i) 64 = t.ptr m (src i)) :
    Llama2c.BuildTokenizer.Encode.Sorted m' sorted src ∧
      ∀ i < 32000, memLoad m' (SortTree.cell sorted i) 64 = t.ptr m' (src i) := by
  have hRdSorted : Readable m' sorted 512000 := (FileHeap.allocationAccess inv' hSortedMem.1).1
  have hCellPtr (i : Nat) (hi : i < 32000) :
      memLoad m' (SortTree.cell sorted i) 64 = memLoad m (SortTree.cell sorted i) 64 := by
    unfold SortTree.cell
    exact memLoad_of_bytesKept_sub_enc hKept hSortedMem.2 rfl (by omega)
  have hCellId (i : Nat) (hi : i < 32000) :
      memLoad m' (SortTree.cell sorted i + 8) 32 = memLoad m (SortTree.cell sorted i + 8) 32 := by
    have hAddr : SortTree.cell sorted i + 8 = sorted + BitVec.ofNat 64 (16 * i + 8) := by
      unfold SortTree.cell; rw [BitVec.ofNat_add]; bv_omega
    exact memLoad_of_bytesKept_sub_enc hKept hSortedMem.2 hAddr (by omega)
  have hVocabPtr (j : Nat) (hj : j < 32000) : t.ptr m' j = t.ptr m j := by
    unfold Llama2c.BuildTokenizer.Tables.ptr
    exact memLoad_of_bytesKept_sub_enc hKept hVocabMem rfl (by omega)
  refine ⟨⟨hRdSorted, ?_, fun i hi => (hCellId i hi).trans (hSorted.id i hi),
    hSorted.inside, hSorted.covers, hSorted.order⟩, ?_⟩
  · intro i hi
    have hInside := hSorted.inside i hi
    have hAt : (SortTree.cell sorted i).toNat = sorted.toNat + 16 * i :=
      toNat_add_ofNat hRdSorted.1 (by omega : 16 * i < 512000)
    have hRdCell : Readable m' (SortTree.cell sorted i) 8 :=
      hRdSorted.sub (by omega) (by omega)
    have hOldOp := hSorted.entry i hi
    have hOldStr := hOldOp.2
    have hEqP : memLoad m' (SortTree.cell sorted i) 64 = t.ptr m (src i) :=
      (hCellPtr i hi).trans (hPtrs i hi)
    refine ⟨hRdCell, ?_⟩
    rw [hEqP]
    have hPm := hPieceMem (src i) hInside
    have hRdP : Readable m' (t.ptr m (src i)) ((Calls.Tokenizer.piece (src i)).length + 1) :=
      (FileHeap.allocationAccess inv' hPm.1).1
    refine ⟨hOldStr.1, hRdP, ?_⟩
    intro b hb
    have hBLt : b < (Calls.Tokenizer.piece (src i)).length + 1 := by simpa using hb
    have hByte : memLoad m' (t.ptr m (src i) + BitVec.ofNat 64 b) 8 =
        memLoad m (t.ptr m (src i) + BitVec.ofNat 64 b) 8 :=
      memLoad_of_bytesKept_sub_enc hKept hPm.2 rfl (by omega)
    rw [hByte, ← hPtrs i hi]
    exact hOldStr.2.2 b hb
  · intro i hi
    rw [hVocabPtr (src i) (hSorted.inside i hi)]
    exact (hCellPtr i hi).trans (hPtrs i hi)

/-- An allocation pointer `skip` is disjoint from every non-null heap object
    tracked by `MainHeapState`. (Trivially satisfied for `skip = 0`, and
    satisfied for the freshly-allocated 57-byte scratch buffer before `free`.) -/
def MainHeapApartFrom (entry : KernelState) (m : KernelData) (t : Llama2c.BuildTokenizer.Tables)
    (sorted skip : BitVec 64) : Prop :=
  (∀ i < 26, transformerField m (mainBase entry + 80) i ≠ 0 →
    transformerField m (mainBase entry + 80) i ≠ skip) ∧
  t.vocab ≠ skip ∧ t.scores ≠ skip ∧ (sorted ≠ 0 → sorted ≠ skip) ∧
  (∀ j < 32000, t.ptr m j ≠ skip) ∧
  (memLoad m (Alloc.sp (chatCaller entry) + 8) 64 ≠ 0 →
    memLoad m (Alloc.sp (chatCaller entry) + 8) 64 ≠ skip) ∧
  (memLoad m (mainBase entry + 56) 64 ≠ 0 →
    memLoad m (mainBase entry + 56) 64 ≠ skip)

/-- Transport `ChatPersistent`, `MainHeapState`, `PipeStdioInv`, `ChatInputAt`,
    `pipeSpent`, `CallsTaskEntry`, and `ChatEncodeExtras` across any `HeapPost`
    (`malloc(512000)`, `malloc(57)`, or tail `free(scratch)`). -/
theorem encodeAfterHeapPost
    {l entry H m H' pipePhase} {keepOff keepLen depth need need' : Nat}
    {request : Option Nat} {d : Call} {hc : HeapCall} {o : CFG.Output Value KernelData Reg.count}
    {A : List Range} {skip : BitVec 64}
    (p : ChatPersistent l entry m)
    (ex : ChatEncodeExtras l entry m H need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : ChatInputAt l { l.initial with external := m } pipePhase)
    (task : CallsTaskEntry m l.tid)
    (hHc : hc = ⟨d, heapEnv l, H, 0x418078, chatCheckpoint entry ::
      ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) ::
      FileHeap.staticRanges ++ chatExitRanges⟩)
    (hMem : d.mem = m)
    (hKeepBounds : 3352 ≤ keepOff ∧ keepOff ≤ 3448 ∧ keepLen = keepOff + 56)
    (hScrFloor : 0x419000 ≤ (scratchBase hc depth).toNat)
    (post : HeapPost hc o H' depth request)
    (hKeptA : BytesKept m o.store A)
    (hSurvive : ∀ a ∈ H.allocs, a.1 ≠ skip → a ∈ H'.allocs ∧ a ∈ A)
    (hSkip : skip = 0 ∨ ∀ t sorted,
      memLoad m (mainBase entry + 368) 64 = t.vocab →
      memLoad m (mainBase entry + 376) 64 = t.scores →
      memLoad m (mainBase entry + 384) 64 = sorted →
      MainHeapApartFrom entry m t sorted skip)
    (hNeed : need' + (match request with | none => 0 | some n => Budget.need n) ≤ need) :
    ChatPersistent l entry o.store ∧
      PipeStdioInv l (FileHeap.owns H') [] { l.initial with external := o.store } ∧
      ChatInputAt l { l.initial with external := o.store } pipePhase ∧
      Loop.pipeSpent l o.store = Loop.pipeSpent l m ∧
      CallsTaskEntry o.store l.tid ∧
      ChatEncodeExtras l entry o.store H' need' := by
  subst hHc
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hBaseWin := p.window.base
  have hInv : HeapInv (heapEnv l) m H := ex.mainHeap.inv
  have hKeepM : BytesKept m o.store (chatCheckpoint entry ::
      ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) ::
      FileHeap.staticRanges ++ chatExitRanges) := hMem ▸ post.keep
  have memCk : chatCheckpoint entry ∈ (chatCheckpoint entry ::
      ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) ::
      FileHeap.staticRanges ++ chatExitRanges) := by simp
  have memBand : ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) ∈ (chatCheckpoint entry ::
      ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) ::
      FileHeap.staticRanges ++ chatExitRanges) := by simp
  have memStatic : ∀ r ∈ FileHeap.staticRanges, r ∈ (chatCheckpoint entry ::
      ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) ::
      FileHeap.staticRanges ++ chatExitRanges) := fun r hr =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
  have memExit : ∀ r ∈ chatExitRanges, r ∈ (chatCheckpoint entry ::
      ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) ::
      FileHeap.staticRanges ++ chatExitRanges) := fun r hr =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
  -- Stack band loads (`[top - keepOff, top + 56)`)
  have bandLoad {off bits : Nat} (hFit : off + bits / 8 ≤ keepLen) :
      memLoad o.store ((mainBase entry + 968) - BitVec.ofNat 64 keepOff + BitVec.ofNat 64 off) bits =
      memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 keepOff + BitVec.ofNat 64 off) bits :=
    memLoad_of_bytesKept_sub_enc hKeepM memBand rfl hFit
  have topSubLoad {k bits : Nat} (hk : k ≤ keepOff) (hFit : (keepOff - k) + bits / 8 ≤ keepLen) :
      memLoad o.store ((mainBase entry + 968) - BitVec.ofNat 64 k) bits =
      memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 k) bits := by
    have hEq : (mainBase entry + 968) - BitVec.ofNat 64 k =
        (mainBase entry + 968) - BitVec.ofNat 64 keepOff + BitVec.ofNat 64 (keepOff - k) := by
      rw [bv_sub_add_enc _ keepOff (keepOff - k) (by omega), Nat.sub_sub_self hk]
    rw [hEq]; exact bandLoad hFit
  have mainLoad {off bits : Nat} (hFit : off + bits / 8 ≤ 976) :
      memLoad o.store (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    have hEq : mainBase entry + BitVec.ofNat 64 off =
        (mainBase entry + 968) - BitVec.ofNat 64 keepOff + BitVec.ofNat 64 (keepOff - 968 + off) := by
      have h1 : (mainBase entry + 968) - BitVec.ofNat 64 keepOff + BitVec.ofNat 64 (keepOff - 968) = mainBase entry := by
        rw [bv_sub_add_enc _ keepOff (keepOff - 968) (by omega), Nat.sub_sub_self (by omega)]
        bv_omega
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, h1]
    rw [hEq]; exact bandLoad (by omega)
  -- Window and noFile in `o.store`
  have hWinO : Llama2c.Calls.Window o.store (mainBase entry + 968) 32712 56 := by
    have stackFor : FileHeap.Foreign (heapEnv l) ((mainBase entry + 968) - BitVec.ofNat 64 32712) (32712 + 56) :=
      p.layout.stackForeign
    have stackForBelow : FileHeap.Foreign (heapEnv l) ((mainBase entry + 968) - BitVec.ofNat 64 32712) 32712 := by
      obtain ⟨r, hr, l1, l2⟩ := stackFor; exact ⟨r, hr, l1, by omega⟩
    refine ⟨hLow, hHi,
      FileHeap.foreignReadable (hMem ▸ hInv) post stackFor (hMem ▸ p.window.read),
      writable_congr_code_enc p.layout.codeEq
        (FileHeap.foreignWritable (hMem ▸ hInv) post stackForBelow
          (writable_congr_code_enc p.layout.codeEq.symm (hMem ▸ p.window.write)) p.layout.instructions),
      post.inj⟩
  have hNoFileO : NoFilePages (Memory.space o.store) 0x4177e8 1024 := by
    intro page hlo hhi mp hmp
    have pIn : 0x416fa0 ≤ page * BackingStore.pageSize ∧
        page * BackingStore.pageSize + 1 ≤ 0x416fa0 + 0x1220 := by
      simp only [BackingStore.pageSize] at *; omega
    have hOff : OffHeap H H' (page * BackingStore.pageSize) := by
      have pEq : (BitVec.ofNat 64 (page * BackingStore.pageSize)).toNat = page * BackingStore.pageSize :=
        Nat.mod_eq_of_lt (by omega)
      have ho : OffHeap H H' ((BitVec.ofNat 64 (page * BackingStore.pageSize)).toNat + 0) :=
        FileHeap.offHeap (hMem ▸ hInv) post
          (p := BitVec.ofNat 64 (page * BackingStore.pageSize)) (n := 1)
          ⟨(0x416fa0, 0x1220), p.layout.dataSeg, by rw [pEq]; exact pIn.1, by rw [pEq]; exact pIn.2⟩ 0 (by decide)
      simpa only [pEq, Nat.add_zero] using ho
    have hMap : (Memory.space o.store).mappingAt? (page * BackingStore.pageSize) =
        (Memory.space m).mappingAt? (page * BackingStore.pageSize) := hMem ▸ post.frame.mappings _ hOff
    have hEqPage : (Memory.space o.store).mapping? page = (Memory.space m).mapping? page := by
      have h1 : (Memory.space o.store).mappingAt? (page * BackingStore.pageSize) =
          (Memory.space o.store).mapping? page := by
        simp [AddressSpace.mappingAt?, Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)]
      have h2 : (Memory.space m).mappingAt? (page * BackingStore.pageSize) =
          (Memory.space m).mapping? page := by
        simp [AddressSpace.mappingAt?, Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)]
      rw [← h1, hMap, h2]
    exact p.noFile page hlo hhi mp (hEqPage ▸ hmp)
  -- Kernel fields: pipes, tasks, current, modelFd, timers
  obtain ⟨tK, taskK, phK, midK, hcurK, hfoundK, hExpK, hEqK, _, _⟩ := post.frame.kernel
  have hRestK := timers_rest hExpK
  have hPipesO : o.store.pipes = m.pipes := (post.frame.pipes).trans (by rw [hMem])
  have hCurO : o.store.current = some l.tid := by
    have h1 : o.store.current = midK.current := by have := congrArg KernelData.current hEqK; exact this
    have h2 : midK.current = m.current := by have := congrArg KernelData.current hRestK; rw [hMem] at this; exact this
    exact (h1.trans h2).trans task.current
  have hTasksO : o.store.tasks = (m.setTask tK { taskK with phase := phK }).tasks := by
    have h1 : o.store.tasks = midK.tasks := by have := congrArg KernelData.tasks hEqK; exact this
    have h2 : midK.tasks = (m.setTask tK { taskK with phase := phK }).tasks := by
      have := congrArg KernelData.tasks hRestK; rw [hMem] at this; exact this
    exact h1.trans h2
  have hTaskO : CallsTaskEntry o.store l.tid := by
    refine ⟨hCurO, ?_⟩
    intro t' tk' htk'
    have hEqT : tK = l.tid := Option.some.inj ((hMem ▸ hcurK).symm.trans task.current)
    subst hEqT
    by_cases he : t' = l.tid
    · exact he
    · exfalso
      have hOld : m.task? t' = some tk' := by
        change o.store.tasks.get? t' = some tk' at htk'
        rw [hTasksO] at htk'
        change (m.setTask l.tid { taskK with phase := phK }).task? t' = some tk' at htk'
        rwa [task?_setTask, ite_eq_right (Ne.symm he)] at htk'
      exact he (task.alone t' tk' hOld)
  have hModelFdO : DescriptorIs o.store 3 (.file l.ports.model) :=
    FileHeap.descriptors post.frame 3 (.inl ⟨_, rfl⟩) (hMem ▸ p.modelFd)
  -- Static FILEs, PipeFrame, ChatInputAt, pipeSpent
  have hInRepO : FileRep o.store stdin .stdin :=
    fileRepAfterHeap_enc (hMem ▸ hInv) post p.layout (hMem ▸ stdio.staticIn)
      (memStatic (stdin, Musl.Stdio.fileBytes) (by simp [FileHeap.staticRanges]))
      (by unfold Within; decide) (by unfold Within FileKind.buffer FileKind.capacity; decide)
  have hOutRepO : FileRep o.store stdout .stdout :=
    fileRepAfterHeap_enc (hMem ▸ hInv) post p.layout (hMem ▸ stdio.staticOut)
      (memStatic (stdout, Musl.Stdio.fileBytes) (by simp [FileHeap.staticRanges]))
      (by unfold Within; decide) (by unfold Within FileKind.buffer FileKind.capacity; decide)
  have hErrRepO : FileRep o.store stderr .stderr :=
    fileRepAfterHeap_enc (hMem ▸ hInv) post p.layout (hMem ▸ stdio.staticErr)
      (memStatic (stderr, Musl.Stdio.fileBytes) (by simp [FileHeap.staticRanges]))
      (by unfold Within; decide) (by unfold Within FileKind.buffer FileKind.capacity; decide)
  have hPipeFrameO : PipeFrame l { l.initial with external := o.store } :=
    pipeFrameAfterHeap_enc (hMem ▸ stdio.pipes) post
  have hStaticLoad {r : Range} (hr : r ∈ FileHeap.staticRanges) {off bits : Nat}
      (hFit : off + bits / 8 ≤ r.2) :
      memLoad o.store (r.1 + BitVec.ofNat 64 off) bits = memLoad m (r.1 + BitVec.ofNat 64 off) bits :=
    memLoad_of_bytesKept_sub_enc hKeepM (memStatic r hr) rfl hFit
  have hInputOf : ∀ {rem}, PipeInputWindow l { l.initial with external := m } rem →
      PipeInputWindow l { l.initial with external := o.store } rem := by
    intro rem ⟨xs, hBytes, hQ⟩
    have h8 : field o.store stdin 8 64 = field m stdin 8 64 :=
      hStaticLoad (r := (stdin, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (by decide)
    have h16 : field o.store stdin 16 64 = field m stdin 16 64 :=
      hStaticLoad (r := (stdin, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (by decide)
    refine ⟨xs, ⟨by change (field o.store stdin 16 64).toNat = (field o.store stdin 8 64).toNat + xs.length; rw [h8, h16]; exact hBytes.extent, ?_, ?_⟩, ?_⟩
    · intro hne
      have hRdIn : Readable o.store (0x4177e0 : Ptr) 1032 :=
        (post.keepAfter (0x4177e0, 1032) (memStatic (0x4177e0, 1032) (by simp [FileHeap.staticRanges]))).2
      change Readable o.store (field o.store stdin 8 64) xs.length; rw [h8]
      rcases stdio.staticIn.readBounds with ⟨h0, h1⟩ | ⟨rb1, rb2, rb3⟩
      · have hExt := hBytes.extent; rw [h0, h1] at hExt; simp at hExt; exact (hne (List.eq_nil_of_length_eq_zero hExt.symm)).elim
      · have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBytes.extent
        have hBuf : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat = 0x4177e8 := by unfold Musl.Stdio.FileKind.buffer; decide
        have hCap : Musl.Stdio.FileKind.stdin.capacity = 1024 := rfl
        change (Musl.Stdio.FileKind.stdin.buffer stdin).toNat ≤ (field m stdin 8 64).toNat at rb1
        change (field m stdin 16 64).toNat ≤ (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + Musl.Stdio.FileKind.stdin.capacity at rb3
        rw [hBuf] at rb1; rw [hBuf, hCap] at rb3
        exact hRdIn.sub (by change 0x4177e0 ≤ _; omega) (by change _ ≤ 0x4177e0 + 1032; omega)
    · intro i hi
      change memLoad o.store (field o.store stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
      rcases stdio.staticIn.readBounds with ⟨h0, h1⟩ | ⟨rb1, rb2, rb3⟩
      · have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBytes.extent
        rw [h0, h1] at hExt; simp at hExt; omega
      · have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBytes.extent
        have hBuf : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat = 0x4177e8 := by unfold Musl.Stdio.FileKind.buffer; decide
        have hCap : Musl.Stdio.FileKind.stdin.capacity = 1024 := rfl
        change (Musl.Stdio.FileKind.stdin.buffer stdin).toNat ≤ (field m stdin 8 64).toNat at rb1
        change (field m stdin 16 64).toNat ≤ (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + Musl.Stdio.FileKind.stdin.capacity at rb3
        rw [hBuf] at rb1; rw [hBuf, hCap] at rb3
        let off := (field m stdin 8 64).toNat - 0x4177e0 + i
        have hOffLt : off < 1032 := by
          change (field m stdin 8 64).toNat - 0x4177e0 + i < 1032; omega
        have hBufLim : 0x4177e8 + 1024 ≤ Memory.userLimit := by decide
        have hLeLim : (field m stdin 8 64).toNat + xs.length ≤ Memory.userLimit := by omega
        have hAddr : field m stdin 8 64 + BitVec.ofNat 64 i = (0x4177e0 : Ptr) + BitVec.ofNat 64 off := by
          apply BitVec.eq_of_toNat_eq
          have h1 := toNat_add_ofNat hLeLim hi
          have h2 := toNat_add_ofNat (a := (0x4177e0 : Ptr)) (n := 1032) (i := off) (by decide) hOffLt
          rw [h1, h2]; change _ = 0x4177e0 + ((field m stdin 8 64).toNat - 0x4177e0 + i); omega
        have hEqB : memLoad o.store (field m stdin 8 64 + BitVec.ofNat 64 i) 8 =
            memLoad m (field m stdin 8 64 + BitVec.ofNat 64 i) 8 := by
          rw [hAddr]
          exact hStaticLoad (r := (0x4177e0, 1032)) (by simp [FileHeap.staticRanges]) (by omega)
        exact hEqB.trans (hBytes.bytes i hi)
    · simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesO] using hQ
  have hInputO : ChatInputAt l { l.initial with external := o.store } pipePhase :=
    hInputOf input
  have hSpentO : Loop.pipeSpent l o.store = Loop.pipeSpent l m := by
    have o40 : field o.store stdout 40 64 = field m stdout 40 64 :=
      hStaticLoad (r := (stdout, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (by decide)
    have o56 : field o.store stdout 56 64 = field m stdout 56 64 :=
      hStaticLoad (r := (stdout, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (by decide)
    have e40 : field o.store stderr 40 64 = field m stderr 40 64 :=
      hStaticLoad (r := (stderr, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (by decide)
    have e56 : field o.store stderr 56 64 = field m stderr 56 64 :=
      hStaticLoad (r := (stderr, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (by decide)
    change (Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.sink).length +
        Musl.Stdio.pending o.store stdout + Musl.Stdio.pending o.store stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
        Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
    unfold Musl.Stdio.pending
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesO, o40, o56, e40, e56]
  have hStdioO : PipeStdioInv l (FileHeap.owns H') [] { l.initial with external := o.store } := by
    have keepRd (r : Range) (hr : r ∈ FileHeap.staticRanges) : Readable o.store r.1 r.2 :=
      (post.keepAfter r (memStatic r hr)).2
    have hRefO : ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
        (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (Ptr × Ptr)),
        Readable o.store pair.1 8 ∧ memLoad o.store pair.1 64 = pair.2 := by
      intro q hq
      have hOld := stdio.references q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(keepRd (0x416fc0, 24) (by simp [FileHeap.staticRanges])).sub (by decide) (by decide),
          (hStaticLoad (r := (0x416fc0, 24)) (by simp [FileHeap.staticRanges]) (off := 8) (by decide)).trans hOld.2⟩
      · exact ⟨keepRd (0x417108, 8) (by simp [FileHeap.staticRanges]),
          (hStaticLoad (r := (0x417108, 8)) (by simp [FileHeap.staticRanges]) (off := 0) (by decide)).trans hOld.2⟩
      · exact ⟨(keepRd (0x416fc0, 24) (by simp [FileHeap.staticRanges])).sub (by decide) (by decide),
          (hStaticLoad (r := (0x416fc0, 24)) (by simp [FileHeap.staticRanges]) (off := 16) (by decide)).trans hOld.2⟩
      · exact ⟨keepRd (0x417208, 8) (by simp [FileHeap.staticRanges]),
          (hStaticLoad (r := (0x417208, 8)) (by simp [FileHeap.staticRanges]) (off := 0) (by decide)).trans hOld.2⟩
      · exact ⟨(keepRd (0x416fc0, 24) (by simp [FileHeap.staticRanges])).sub (by decide) (by decide),
          (hStaticLoad (r := (0x416fc0, 24)) (by simp [FileHeap.staticRanges]) (off := 0) (by decide)).trans hOld.2⟩
      · exact ⟨keepRd (0x417008, 8) (by simp [FileHeap.staticRanges]),
          (hStaticLoad (r := (0x417008, 8)) (by simp [FileHeap.staticRanges]) (off := 0) (by decide)).trans hOld.2⟩
    have hHeadValO : memLoad o.store 0x4177c0 64 = memLoad m 0x4177c0 64 :=
      hStaticLoad (r := (0x4177c0, 8)) (by simp [FileHeap.staticRanges]) (off := 0) (by decide)
    have hHeadWrO : Writable Img.code o.store 0x4177c0 8 :=
      writable_congr_code_enc p.layout.codeEq
        (FileHeap.foreignWritable (hMem ▸ hInv) post ⟨_, p.layout.dataSeg, by decide, by decide⟩
          (writable_congr_code_enc p.layout.codeEq.symm (hMem ▸ stdio.listHead.2)) p.layout.instructions)
    refine {
      pipes := hPipeFrameO
      staticIn := hInRepO
      staticOut := hOutRepO
      staticErr := hErrRepO
      references := hRefO
      stderrLbf := (hStaticLoad (r := (stderr, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (off := 144) (bits := 32) (by decide)).trans stdio.stderrLbf
      noThreads := ⟨keepRd (0x417361, 1) (by simp [FileHeap.staticRanges]),
        (hStaticLoad (r := (0x417361, 1)) (by simp [FileHeap.staticRanges]) (off := 0) (by decide)).trans stdio.noThreads.2⟩
      needLocks := ⟨keepRd (0x417363, 1) (by simp [FileHeap.staticRanges]),
        (hStaticLoad (r := (0x417363, 1)) (by simp [FileHeap.staticRanges]) (off := 0) (by decide)).trans stdio.needLocks.2⟩
      listLock := ⟨keepRd (0x4177b8, 4) (by simp [FileHeap.staticRanges]),
        (hStaticLoad (r := (0x4177b8, 4)) (by simp [FileHeap.staticRanges]) (off := 0) (by decide)).trans stdio.listLock.2⟩
      listHead := ⟨keepRd (0x4177c0, 8) (by simp [FileHeap.staticRanges]), hHeadWrO⟩
      links := by rw [hHeadValO]; exact stdio.links
      distinct := by simp
      kinds := by simp
      two := by decide
      heapFiles := by simp
      slotsApart := by simp
      staticApart := by simp
      input := by obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, hInputOf hn⟩
      budget := by
        have hB := stdio.budget
        change Loop.pipeSpent l o.store ≤ Spec.Llama2c.outMax
        rw [hSpentO]; exact hB
    }
  -- `MainHeapState` in `o.store` with `H'`
  have hTrEq : ∀ i < 26, transformerField o.store (mainBase entry + 80) i =
      transformerField m (mainBase entry + 80) i := by
    intro i hi
    unfold transformerField; dsimp only
    let off := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
    have hFit : 80 + off + 8 ≤ 976 := Nat.le_trans (trOff_bounds hi) (by decide)
    have hAdd : mainBase entry + 80 + BitVec.ofNat 64 off = mainBase entry + BitVec.ofNat 64 (80 + off) := by
      rw [BitVec.ofNat_add]; generalize mainBase entry = x; bv_omega
    rw [hAdd]; exact mainLoad (bits := 64) hFit
  have hTokSlotEq : memLoad o.store (Alloc.sp (chatCaller entry) + 8) 64 =
      memLoad m (Alloc.sp (chatCaller entry) + 8) 64 := by
    have hEq : Alloc.sp (chatCaller entry) + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3344 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_enc _ 3352 8 (by decide)
    rw [hEq]; exact topSubLoad (by omega) (by omega)
  have hFdEq : memLoad o.store (mainBase entry + 80 + 264) 32 = memLoad m (mainBase entry + 80 + 264) 32 := by
    rw [show mainBase entry + 80 + 264 = mainBase entry + BitVec.ofNat 64 344 by bv_omega]
    exact mainLoad (bits := 32) (by decide)
  have hMapEq : memLoad o.store (mainBase entry + 80 + 272) 64 = memLoad m (mainBase entry + 80 + 272) 64 := by
    rw [show mainBase entry + 80 + 272 = mainBase entry + BitVec.ofNat 64 352 by bv_omega]
    exact mainLoad (bits := 64) (by decide)
  have hLenEq : memLoad o.store (mainBase entry + 80 + 280) 64 = memLoad m (mainBase entry + 80 + 280) 64 := by
    rw [show mainBase entry + 80 + 280 = mainBase entry + BitVec.ofNat 64 360 by bv_omega]
    exact mainLoad (bits := 64) (by decide)
  have hVocEq : memLoad o.store (mainBase entry + 368) 64 = memLoad m (mainBase entry + 368) 64 :=
    mainLoad (off := 368) (bits := 64) (by decide)
  have hScoEq : memLoad o.store (mainBase entry + 376) 64 = memLoad m (mainBase entry + 376) 64 :=
    mainLoad (off := 376) (bits := 64) (by decide)
  have hIdxEq : memLoad o.store (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 :=
    mainLoad (off := 384) (bits := 64) (by decide)
  have hCntEq : memLoad o.store (mainBase entry + 392) 32 = memLoad m (mainBase entry + 392) 32 :=
    mainLoad (off := 392) (bits := 32) (by decide)
  have hMaxLenEq : memLoad o.store (mainBase entry + 368 + 28) 32 = memLoad m (mainBase entry + 368 + 28) 32 := by
    rw [show mainBase entry + 368 + 28 = mainBase entry + BitVec.ofNat 64 396 by bv_omega]
    exact mainLoad (bits := 32) (by decide)
  have hSamEq : memLoad o.store (mainBase entry + 56) 64 = memLoad m (mainBase entry + 56) 64 :=
    mainLoad (off := 56) (bits := 64) (by decide)
  obtain ⟨t, sorted, ht1, ht2, ht3, ht4, htRec, htIdx, htSep, htTok⟩ := ex.mainHeap.tokenizer
  have hApart : MainHeapApartFrom entry m t sorted skip := by
    rcases hSkip with rfl | hAp
    · exact ⟨fun _ _ h => h, alloc_ne_zero_enc hInv htRec.vocab, alloc_ne_zero_enc hInv htRec.scores,
        fun h => h, fun j hj => alloc_ne_zero_enc hInv (htRec.entries j hj).owned,
        fun h => h, fun h => h⟩
    · exact hAp t sorted ht1 ht2 ht3
  have hVocabSurv := hSurvive (t.vocab, 256000) htRec.vocab hApart.2.1
  have hScoresSurv := hSurvive (t.scores, 128000) htRec.scores hApart.2.2.1
  have hPieceSurv : ∀ j < 32000,
      (t.ptr m j, (Calls.Tokenizer.piece j).length + 1) ∈ H'.allocs ∧
      (t.ptr m j, (Calls.Tokenizer.piece j).length + 1) ∈ A := fun j hj =>
    hSurvive _ (htRec.entries j hj).owned (hApart.2.2.2.2.1 j hj)
  have hPtrEq : ∀ j < 32000, t.ptr o.store j = t.ptr m j := fun j hj => by
    unfold Llama2c.BuildTokenizer.Tables.ptr
    exact memLoad_of_bytesKept_sub_enc hKeptA hVocabSurv.2 rfl (by omega)
  have hRecO : Llama2c.BuildTokenizer.Records t H' o.store 32000 := by
    refine ⟨htRec.bound, hVocabSurv.1, hScoresSurv.1, ?_, fun i hi j hj ne => by
      rw [hPtrEq i hi, hPtrEq j hj]; exact htRec.distinct i hi j hj ne⟩
    intro i hi
    have e := htRec.entries i hi
    have hPS := hPieceSurv i hi
    have hSco : memLoad o.store (t.score i) 32 = memLoad m (t.score i) 32 := by
      unfold Llama2c.BuildTokenizer.Tables.score
      exact memLoad_of_bytesKept_sub_enc hKeptA hScoresSurv.2 rfl (by omega)
    refine ⟨(hPtrEq i hi).symm ▸ hPS.1, ?_, hSco.trans e.score⟩
    rw [hPtrEq i hi]
    refine ⟨e.string.1, (FileHeap.allocationAccess post.inv hPS.1).1, ?_⟩
    intro b hb
    have hBLt : b < (Calls.Tokenizer.piece i).length + 1 := by simpa using hb
    exact (memLoad_of_bytesKept_sub_enc hKeptA hPS.2 rfl (by omega)).trans (e.string.2.2 b hb)
  have hCkAfter := post.keepAfter (chatCheckpoint entry) memCk
  have hMapO : let p0 := memLoad o.store (mainBase entry + 80 + 272) 64
      p0 = (chatCheckpoint entry).1 ∧ p0.toNat % 4096 = 0 ∧ p0.toNat + 7160352768 ≤ Memory.userLimit ∧
      (∀ r ∈ (heapEnv l).foreign, NumDisjoint (p0, 7160352768) r) ∧
      (∀ r ∈ H'.regions, NumDisjoint (p0, 7160352768) r.range) ∧
      Readable o.store p0 7160352768 := by
    rw [hMapEq]
    obtain ⟨m1, m2, m3, m4, _, _⟩ := ex.mainHeap.mapping
    have hCkEq : (memLoad m (mainBase entry + 80 + 272) 64, 7160352768) = chatCheckpoint entry :=
      Prod.ext m1 rfl
    exact ⟨m1, m2, m3, m4,
      fun r hr => hCkEq ▸ hCkAfter.1 r hr,
      by rw [m1]; exact hCkAfter.2⟩
  have hMainHeapO : MainHeapState l entry o.store H' := by
    refine {
      computeHistory := ex.mainHeap.computeHistory.frame
        (fun gs => (show GsGlobal d.mem from hMem ▸ gs).afterHeap (c := ⟨d, heapEnv l, H, 0x418078, _⟩)
          (hMem ▸ hInv) post p.layout.dataSeg rfl hScrFloor)
        (fun _ _ _ fit => mainLoad (by omega))
        (fun i hi size hr => (hSurvive _ hr (hApart.1 i hi (alloc_ne_zero_enc hInv hr))).1)
        (fun i hi r hr ptr _ off fit => by
          have ne : r.1 ≠ skip := by
            rw [ptr]
            apply hApart.1 i (by omega)
            rw [← ptr]
            exact alloc_ne_zero_enc hInv hr
          exact FileHeap.fieldKept hKeptA (hSurvive _ hr ne).2 fit)
      inv := post.inv
      owns := fun i hi => by
        rw [hTrEq i hi]
        rcases ex.mainHeap.owns i hi with h0 | ⟨n, hIn⟩
        · exact .inl h0
        · exact .inr ⟨n, (hSurvive _ hIn (hApart.1 i hi (alloc_ne_zero_enc hInv hIn))).1⟩
      distinct := fun i hi j hj => by rw [hTrEq i hi, hTrEq j (Nat.lt_trans hj hi)]; exact ex.mainHeap.distinct i hi j hj
      classifier := by rw [hTrEq 9 (by decide)]; exact ex.mainHeap.classifier
      fd := hFdEq.trans ex.mainHeap.fd
      length := hLenEq.trans ex.mainHeap.length
      mapping := hMapO
      tokenizer := ⟨t, sorted, hVocEq.trans ht1, hScoEq.trans ht2, hIdxEq.trans ht3, hCntEq.trans ht4,
        hRecO,
        htIdx.imp id (fun hIn => (hSurvive _ hIn (hApart.2.2.2.1 (alloc_ne_zero_enc hInv hIn))).1),
        fun i hi hp => by
          rw [hTrEq i hi] at hp ⊢
          obtain ⟨s1, s2, s3, s4⟩ := htSep i hi hp
          exact ⟨s1, s2, s3, fun j hj => by rw [hPtrEq j hj]; exact s4 j hj⟩,
        by
          rw [hTokSlotEq]
          refine ⟨htTok.1.imp id (fun hIn => (hSurvive _ hIn (hApart.2.2.2.2.2.1 (alloc_ne_zero_enc hInv hIn))).1),
            fun hnz => ?_⟩
          obtain ⟨k1, k2, k3, k4, k5, k6⟩ := htTok.2 hnz
          exact ⟨k1, k2, k3, fun j hj => by rw [hPtrEq j hj]; exact k4 j hj,
            fun i hi => by rw [hTrEq i hi]; exact k5 i hi,
            by rw [hSamEq]; exact k6⟩⟩
      sampler := by
        rw [hSamEq]
        refine ⟨ex.mainHeap.sampler.1.imp id (fun hIn => (hSurvive _ hIn (hApart.2.2.2.2.2.2 (alloc_ne_zero_enc hInv hIn))).1),
          fun hnz => ?_⟩
        obtain ⟨s1, s2⟩ := ex.mainHeap.sampler.2 hnz
        exact ⟨fun i hi => by rw [hTrEq i hi]; exact s1 i hi, by rw [hVocEq]; exact s2⟩
    }
  -- Remaining `ChatPersistent` fields
  have hExitO : ExitReads o.store := by
    have hE (r : Range) (hr : r ∈ chatExitRanges) :
        Readable o.store r.1 r.2 ∧
        (∀ off bits, off + bits / 8 ≤ r.2 →
          memLoad o.store (r.1 + BitVec.ofNat 64 off) bits = memLoad m (r.1 + BitVec.ofNat 64 off) bits) :=
      ⟨(post.keepAfter r (memExit r hr)).2,
       fun off bits hfit => memLoad_of_bytesKept_sub_enc hKeepM (memExit r hr) rfl hfit⟩
    have h0 := hE (0x416fa8, 8) (by simp [chatExitRanges])
    have h1 := hE (0x416fe0, 8) (by simp [chatExitRanges])
    have h2 := hE (0x417328, 4) (by simp [chatExitRanges])
    have h3 := hE (0x4180a8, 4) (by simp [chatExitRanges])
    have h4 := hE (0x417320, 1) (by simp [chatExitRanges])
    exact {
      fini := ⟨h0.1, (h0.2 0 64 (by decide)).trans p.exitReads.fini.2⟩
      weak := ⟨h1.1, (h1.2 0 64 (by decide)).trans p.exitReads.weak.2⟩
      lock := ⟨h2.1, (h2.2 0 32 (by decide)).trans p.exitReads.lock.2⟩
      tid := h3.1
      flag := h4.1
    }
  have hTidWordO : memLoad o.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
    (memLoad_of_bytesKept_sub_enc hKeepM (memExit (0x4180a8, 4) (by simp [chatExitRanges])) (off := 0) rfl (by decide)).trans p.tidWord
  have hStdinEofO : (field o.store stdin 0 32 &&& 16) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.source = [] ∧
      field o.store stdin 8 64 = field o.store stdin 16 64 := by
    have f0 : field o.store stdin 0 32 = field m stdin 0 32 :=
      hStaticLoad (r := (stdin, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (by decide)
    have f8 : field o.store stdin 8 64 = field m stdin 8 64 :=
      hStaticLoad (r := (stdin, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (by decide)
    have f16 : field o.store stdin 16 64 = field m stdin 16 64 :=
      hStaticLoad (r := (stdin, Musl.Stdio.fileBytes)) (by simp [FileHeap.staticRanges]) (by decide)
    rw [f0, f8, f16]
    simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesO] using p.stdinEof
  have hUserSentO : memLoad o.store (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
    have hEq : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_enc _ 3352 1167 (by decide)
    rw [hEq]
    exact (topSubLoad (by omega) (by omega)).trans (hEq ▸ p.userSentinel)
  have hMainSavedO : BytesKept entry.external o.store [(mainBase entry + 920, 56)] := by
    intro r hr i hi
    obtain rfl := List.mem_singleton.mp hr
    have hAddr : mainBase entry + 920 + BitVec.ofNat 64 i =
        (mainBase entry + 968) - BitVec.ofNat 64 keepOff + BitVec.ofNat 64 (keepOff - 968 + 920 + i) := by
      have h1 : (mainBase entry + 968) - BitVec.ofNat 64 keepOff + BitVec.ofNat 64 (keepOff - 968) = mainBase entry := by
        rw [bv_sub_add_enc _ keepOff (keepOff - 968) (by omega), Nat.sub_sub_self (by omega)]
        bv_omega
      rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, h1]
      bv_omega
    have hStep : memByte o.store (mainBase entry + 920 + BitVec.ofNat 64 i) =
        memByte m (mainBase entry + 920 + BitVec.ofNat 64 i) := by
      rw [hAddr]
      exact hKeepM _ memBand (keepOff - 968 + 920 + i) (by omega)
    exact hStep.trans (p.mainSaved _ (List.mem_singleton.mpr rfl) i hi)
  obtain ⟨_, hTimM⟩ := p.timers
  have hQuietO : Output.VisitTimers o.store o.store :=
    ⟨TimersExpired.refl o.store,
     ProvableZdr.Llama2c.MapWeights.TimerFrame.tableQuiet
       (ProvableZdr.Llama2c.MapWeights.TimerFrame.of_heap (hMem ▸ post.frame.kernel))
       (currentFileTableAfterHeap_enc (hMem ▸ post.frame.kernel))
       hTimM.quiet⟩
  have ⟨hRoO, hGotO⟩ := Concrete.imageAfterHeap (hMem ▸ hInv) post (by omega) (hMem ▸ p.rodata) (hMem ▸ p.gotFdopen)
  have hPersO : ChatPersistent l entry o.store := {
    sys := post.sys
    noFile := hNoFileO
    modelFd := hModelFdO
    stdinEof := hStdinEofO
    rodata := hRoO
    gotFdopen := hGotO
    exitReads := hExitO
    tidWord := hTidWordO
    errno := post.errno
    window := hWinO
    layout := p.layout
    abi := p.abi
    top := p.top
    userSentinel := hUserSentO
    mainSaved := hMainSavedO
    timers := ⟨o.store, hQuietO⟩
    heapState := ⟨H', hMainHeapO⟩
    zero := (post.mappingAt_pageZero hInv.1 (by decide : 0 < BackingStore.pageSize)).trans (hMem ▸ p.zero)
    low := lowPagesAfterHeap_enc hInv.1 post (by simp [heapEnv]) (hMem ▸ p.low)
    process := p.process.afterHeap task.current (hMem ▸ post.frame.kernel)
    processAtEntry := (currentProcessAfterHeap_enc (hMem ▸ post.frame.kernel)).trans p.processAtEntry
    maxTokenLen := (p.mainFieldsAfter (fun h _ => mainLoad h)).1
    bytePieces := (p.mainFieldsAfter (fun h _ => mainLoad h)).2.1
    samplerFields := (p.mainFieldsAfter (fun h _ => mainLoad h)).2.2
  }
  -- `ChatEncodeExtras` in `o.store`
  have hHoleO : (Memory.space o.store).mappingAt? 0 = none :=
    (post.mappingAt_pageZero hInv.1 (by decide : 0 < BackingStore.pageSize)).trans (hMem ▸ ex.hole)
  have hLowO : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space o.store) :=
    lowPagesAfterHeap_enc hInv.1 post (by simp [heapEnv]) (hMem ▸ ex.low)
  have hProcO : Llama2c.BuildTokenizer.FaultProcess o.store l.tid :=
    ex.process.afterHeap task.current (hMem ▸ post.frame.kernel)
  have hDataRoomO : Mallocng.DataRoom o.store H' need' := by
    intro proc lim hProc hLim
    have hProcM : m.currentProcess? = some proc :=
      (currentProcessAfterHeap_enc (hMem ▸ post.frame.kernel)).symm.trans hProc
    have hRoomM := ex.dataRoom proc lim hProcM hLim
    have hBase : H'.dataBase = H.dataBase := post.dataBase
    have hCharge := post.charge
    cases request with
    | none =>
      simp only at hNeed
      have hEqP : H'.dataPages = H.dataPages := hCharge
      rw [hBase, hEqP]; omega
    | some n =>
      simp only at hNeed
      have hLeP : H'.dataPages ≤ H.dataPages + Budget.need n := hCharge.1
      rw [hBase]; omega
  have hSortedO : ∀ (t' : Llama2c.BuildTokenizer.Tables) (sorted' : BitVec 64),
      memLoad o.store (mainBase entry + 368) 64 = t'.vocab →
      memLoad o.store (mainBase entry + 384) 64 = sorted' →
      sorted' ≠ 0 →
      ∃ src, Llama2c.BuildTokenizer.Encode.Sorted o.store sorted' src ∧
        ∀ i < 32000, memLoad o.store (SortTree.cell sorted' i) 64 = t'.ptr o.store (src i) := by
    intro t' sorted' hv' hs' hnz'
    have hvM : memLoad m (mainBase entry + 368) 64 = t'.vocab := hVocEq.symm.trans hv'
    have hsM : memLoad m (mainBase entry + 384) 64 = sorted' := hIdxEq.symm.trans hs'
    obtain ⟨src, hS, hP⟩ := ex.sortedValid t' sorted' hvM hsM hnz'
    have htVocEq : t'.vocab = t.vocab := hvM.symm.trans ht1
    have hSortedEq : sorted' = sorted := hsM.symm.trans ht3
    rw [hSortedEq] at hnz' hS hP ⊢
    have hSIn : (sorted, 512000) ∈ H.allocs := htIdx.resolve_left hnz'
    have hSSurv := hSurvive (sorted, 512000) hSIn (hApart.2.2.2.1 hnz')
    have hPtEq' : ∀ j < 32000, t'.ptr m j = t.ptr m j := fun j _ => by
      unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [htVocEq]
    have hPtEqO' : ∀ j < 32000, t'.ptr o.store j = t.ptr o.store j := fun j _ => by
      unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [htVocEq]
    have hRes := sortedAfterHeap_enc post.inv hSSurv hVocabSurv.2 hPieceSurv hKeptA hS
      (fun i hi => (hP i hi).trans (hPtEq' (src i) (hS.inside i hi)))
    exact ⟨src, hRes.1, fun i hi => (hRes.2 i hi).trans (hPtEqO' (src i) (hS.inside i hi)).symm⟩
  exact ⟨hPersO, hStdioO, hInputO, hSpentO, hTaskO,
    ⟨hMainHeapO, hMaxLenEq.trans ex.maxTokenLen, hSortedO, hHoleO, hLowO, hProcO, hDataRoomO⟩⟩

/-! ### Pure `KeptBytes` transport for stack and live-heap writes inside `encode` -/

/-- A write range `w` is an `encode` pure write if it lies in chat's active stack
    below `Alloc.sp (chatCaller entry)` (`[top - 32712, top - 3352)`), at the
    count slot `(Alloc.sp + 92, 4)`, or inside a live allocation in `H.allocs`
    belonging to `(tokens, 4608)` or `(scratch, 57)`. -/
def EncodePureWrite (entry : KernelState) (tokens scratch : BitVec 64) (w : Range) : Prop :=
  ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧
    w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3352) ∨
  w = (Alloc.sp (chatCaller entry) + 92, 4) ∨
  (tokens ≠ 0 ∧ Within w (tokens, 4608)) ∨
  (scratch ≠ 0 ∧ Within w (scratch, 57))

theorem allocNumDisjoint_enc {E H m} {a b : Range}
    (inv : HeapInv E m H) (ha : a ∈ H.allocs) (hb : b ∈ H.allocs) (hne : a ≠ b) :
    NumDisjoint a b :=
  Llama2c.BuildTokenizer.Build.apartMembers (Mallocng.Calloc.allocs_disjoint inv) ha hb hne

theorem allocLow_enc {E H m} {a : Range} (inv : HeapInv E m H) (ha : a ∈ H.allocs) :
    a.1.toNat + a.2 ≤ Memory.userLimit :=
  (FileHeap.allocationAccess inv ha).1.1

theorem stackForeign_enc {l entry m} (p : ChatPersistent l entry m) :
    FileHeap.Foreign (heapEnv l) ((mainBase entry + 968) - BitVec.ofNat 64 32712) 32768 :=
  p.layout.stackForeign

theorem allocApartStack_enc {l entry H m} {a w : Range}
    (p : ChatPersistent l entry m) (inv : HeapInv (heapEnv l) m H)
    (ha : a ∈ H.allocs)
    (hLo : (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat)
    (hHi : w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat + 56) :
    NumDisjoint a w := by
  have hDisj := Llama2c.Calls.alloc_foreign inv ha (stackForeign_enc p)
  have hSub : Within w ((mainBase entry + 968) - BitVec.ofNat 64 32712, 32768) := by
    unfold Within; dsimp only; rw [p.window.base]; have := p.window.low; omega
  exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub hDisj

theorem allocApartStatic_enc {l entry H m} {a w : Range}
    (p : ChatPersistent l entry m) (inv : HeapInv (heapEnv l) m H)
    (ha : a ∈ H.allocs) (_hw : w.1.toNat + w.2 ≤ 0x419000)
    (hWithin : Within w (0x416fa0, 0x1220) ∨ Within w (0x413000, 0x2de8)) :
    NumDisjoint a w := by
  rcases hWithin with hData | hRo
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hData
      (Llama2c.Calls.alloc_foreign inv ha ⟨_, p.layout.dataSeg, Nat.le_refl _, Nat.le_refl _⟩)
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hRo
      (Llama2c.Calls.alloc_foreign inv ha ⟨_, p.layout.rodata, Nat.le_refl _, Nat.le_refl _⟩)

/-- Every `EncodePureWrite` is heap-safe (off-heap above `0x419000` or inside a
    live allocation), disjoint from static data/rodata, `main`'s frame,
    `Alloc.sp + 8`, `userSentinel`, `user`, `rendered`, `Epilogue.Saved`, and
    every tokenizer/sorted allocation distinct from `tokens` and `scratch`. -/
theorem encodePureWrite_facts {l entry H m tokens scratch w}
    (p : ChatPersistent l entry m) (inv : HeapInv (heapEnv l) m H)
    (hTok : tokens ≠ 0 → (tokens, 4608) ∈ H.allocs)
    (hScr : scratch ≠ 0 → (scratch, 57) ∈ H.allocs)
    (hw : EncodePureWrite entry tokens scratch w) :
    (w.1.toNat + w.2 ≤ Memory.userLimit ∧
      ((0x419000 ≤ w.1.toNat ∧ ∀ r ∈ H.regions, NumDisjoint r.range w) ∨
        ∃ a ∈ H.allocs, Within w a)) ∧
    (∀ u : Range, (Within u (0x416fa0, 0x1220) ∨ Within u (0x413000, 0x2de8)) → NumDisjoint u w) ∧
    (∀ u : Range,
      ((mainBase entry + 968).toNat - 3352 ≤ u.1.toNat ∧ u.1.toNat + u.2 ≤ (mainBase entry + 968).toNat + 56) →
      NumDisjoint u (Alloc.sp (chatCaller entry) + 92, 4) →
      NumDisjoint u w) ∧
    (∀ a : Range, a ∈ H.allocs → (tokens ≠ 0 → a ≠ (tokens, 4608)) → (scratch ≠ 0 → a ≠ (scratch, 57)) → NumDisjoint a w) := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hBaseWin := p.window.base
  obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
  rw [hBaseWin] at fxLo fxHi
  have hCntEq : Alloc.sp (chatCaller entry) + 92 = (mainBase entry + 968) - BitVec.ofNat 64 3260 :=
    chatSp_add_92_enc entry
  have hCntNat : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 := by
    rw [hCntEq]; exact p.window.at_ (by decide : 3260 ≤ 32712)
  have hStaticHi (u : Range) (hu : Within u (0x416fa0, 0x1220) ∨ Within u (0x413000, 0x2de8)) :
      u.1.toNat + u.2 ≤ 0x419000 := by
    rcases hu with h1 | h2
    · exact Nat.le_trans h1.2 (by decide)
    · exact Nat.le_trans h2.2 (by decide)
  rcases hw with ⟨wLo, wHi⟩ | rfl | ⟨hTokNz, hInTok⟩ | ⟨hScrNz, hInScr⟩
  · -- Case 1: stack write below `Alloc.sp` (`[top - 32712, top - 3352)`)
    have hInFx : Within w fx := by unfold Within; omega
    refine ⟨⟨by omega, .inl ⟨by omega, fun r hr =>
        NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInFx (inv.1.regionsForeign r hr fx hfx)⟩⟩,
      fun u hu => .inl (Nat.le_trans (hStaticHi u hu) (by omega)),
      fun u hu _ => .inr (by change w.1.toNat + w.2 ≤ u.1.toNat; omega),
      fun a ha _ _ => allocApartStack_enc p inv ha wLo (by omega)⟩
  · -- Case 2: `(Alloc.sp + 92, 4)`
    have hCnt419 : 0x419000 ≤ (Alloc.sp (chatCaller entry) + 92).toNat := by
      rw [hCntNat]; exact Nat.le_trans hSb (Nat.sub_le_sub_left (by decide) _)
    have hInFx : Within (Alloc.sp (chatCaller entry) + 92, 4) fx := by
      unfold Within; dsimp only; rw [hCntNat]; omega
    refine ⟨⟨by dsimp only; rw [hCntNat]; omega, .inl ⟨hCnt419, fun r hr =>
        NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInFx (inv.1.regionsForeign r hr fx hfx)⟩⟩,
      fun u hu => .inl (Nat.le_trans (hStaticHi u hu) hCnt419),
      fun u _ hDisj => hDisj,
      fun a ha _ _ => allocApartStack_enc p inv ha (by dsimp only; rw [hCntNat]; omega)
        (by dsimp only; rw [hCntNat]; omega)⟩
  · -- Case 3: inside `(tokens, 4608)`
    have hTokIn := hTok hTokNz
    have hLim := allocLow_enc inv hTokIn
    refine ⟨⟨Nat.le_trans hInTok.2 hLim, .inr ⟨(tokens, 4608), hTokIn, hInTok⟩⟩,
      fun u hu => (NumDisjoint.within hInTok ⟨Nat.le_refl _, Nat.le_refl _⟩
        (allocApartStatic_enc p inv hTokIn (hStaticHi u hu) hu)).symm,
      fun u hu _ => (NumDisjoint.within hInTok ⟨Nat.le_refl _, Nat.le_refl _⟩
        (allocApartStack_enc p inv hTokIn (by omega) hu.2)).symm,
      fun a ha hNeTok _ => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInTok
        (allocNumDisjoint_enc inv ha hTokIn (hNeTok hTokNz))⟩
  · -- Case 4: inside `(scratch, 57)`
    have hScrIn := hScr hScrNz
    have hLim := allocLow_enc inv hScrIn
    refine ⟨⟨Nat.le_trans hInScr.2 hLim, .inr ⟨(scratch, 57), hScrIn, hInScr⟩⟩,
      fun u hu => (NumDisjoint.within hInScr ⟨Nat.le_refl _, Nat.le_refl _⟩
        (allocApartStatic_enc p inv hScrIn (hStaticHi u hu) hu)).symm,
      fun u hu _ => (NumDisjoint.within hInScr ⟨Nat.le_refl _, Nat.le_refl _⟩
        (allocApartStack_enc p inv hScrIn (by omega) hu.2)).symm,
      fun a ha _ hNeScr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInScr
        (allocNumDisjoint_enc inv ha hScrIn (hNeScr hScrNz))⟩

private theorem descriptorRange_ne {r : Range} {dst : Ptr} {n : Nat}
    (descriptor : r.2 = 16 ∨ r.2 = 512) (different : n ≠ 16 ∧ n ≠ 512) : r ≠ (dst, n) := by
  intro eq
  have size : r.2 = n := congrArg Prod.snd eq
  omega

/-- Transport `ChatPersistent`, `PipeStdioInv`, `ChatInputAt`, `pipeSpent`,
    `CallsTaskEntry`, and `ChatEncodeExtras` across any pure `KeptBytes m k W`
    whose writes all satisfy `EncodePureWrite entry tokens scratch`. -/
theorem encodeAfterPureWrites {l entry H m k pipePhase} {need : Nat} {tokens scratch : BitVec 64}
    {W : List Range}
    (p : ChatPersistent l entry m)
    (ex : ChatEncodeExtras l entry m H need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : ChatInputAt l { l.initial with external := m } pipePhase)
    (task : CallsTaskEntry m l.tid)
    (hTokSlot : memLoad m (Alloc.sp (chatCaller entry) + 8) 64 = tokens)
    (hTokOwned : tokens ≠ 0 → (tokens, 4608) ∈ H.allocs)
    (hScrOwned : scratch ≠ 0 → (scratch, 57) ∈ H.allocs)
    (hScrApart : scratch ≠ 0 → ∀ t sorted,
      memLoad m (mainBase entry + 368) 64 = t.vocab →
      memLoad m (mainBase entry + 376) 64 = t.scores →
      memLoad m (mainBase entry + 384) 64 = sorted →
      MainHeapApartFrom entry m t sorted scratch)
    (fr : KeptBytes m k W)
    (hW : ∀ w ∈ W, EncodePureWrite entry tokens scratch w) :
    ChatPersistent l entry k ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := k } ∧
      ChatInputAt l { l.initial with external := k } pipePhase ∧
      Loop.pipeSpent l k = Loop.pipeSpent l m ∧
      CallsTaskEntry k l.tid ∧
      ChatEncodeExtras l entry k H need := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hInv := ex.mainHeap.inv
  have hFacts := fun w hw => encodePureWrite_facts p hInv hTokOwned hScrOwned (hW w hw)
  obtain ⟨hInvK, hSysK⟩ := Calls.HeapStatics.preserve hInv p.sys p.window.injective fr
    (fun w hw => (hFacts w hw).1)
  obtain ⟨_, hEqK⟩ := fr.eq
  have hSpK : k.currentSpace? = m.currentSpace? := by rw [hEqK]; rfl
  have hPipesK : k.pipes = m.pipes := by rw [hEqK]
  have hTaskK : CallsTaskEntry k l.tid := task.of_tasks (by rw [hEqK]) (by rw [hEqK])
  have hStaticLoad {u : Ptr} {bits : Nat}
      (hu : Within (u, bits / 8) (0x416fa0, 0x1220) ∨ Within (u, bits / 8) (0x413000, 0x2de8)) :
      memLoad k u bits = memLoad m u bits := by
    have hLim : u.toNat + bits / 8 ≤ Memory.userLimit := by
      rcases hu with h1 | h2
      · exact Nat.le_trans h1.2 (by decide)
      · exact Nat.le_trans h2.2 (by decide)
    apply fr.load_disj p.window.injective hLim
    intro w hw
    exact ⟨(hFacts w hw).1.1, (hFacts w hw).2.1 _ hu⟩
  have hStackBandLoad {u : Ptr} {bits : Nat}
      (hLo : (mainBase entry + 968).toNat - 3352 ≤ u.toNat)
      (hHiU : u.toNat + bits / 8 ≤ (mainBase entry + 968).toNat + 56)
      (hNotCnt : NumDisjoint (u, bits / 8) (Alloc.sp (chatCaller entry) + 92, 4)) :
      memLoad k u bits = memLoad m u bits := by
    apply fr.load_disj p.window.injective (by omega)
    intro w hw
    exact ⟨(hFacts w hw).1.1, (hFacts w hw).2.2.1 _ ⟨hLo, hHiU⟩ hNotCnt⟩
  have hCntNat : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 := by
    rw [chatSp_add_92_enc]; exact p.window.at_ (by decide : 3260 ≤ 32712)
  have hMainLoad {off bits : Nat} (hFit : off + bits / 8 ≤ 976) :
      memLoad k (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    have hMbNat : (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 := by
      have h := p.window.at_ (k := 968) (by decide)
      rwa [← mainBase_sub_968_enc] at h
    have hNat : (mainBase entry + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - 968 + off := by
      have h1 := toNat_add_ofNat (a := mainBase entry) (n := 977) (by omega) (by omega : off < 977)
      omega
    exact hStackBandLoad (by omega) (by omega) (.inr (by dsimp only; omega))
  -- Alloc bytes kept for any allocation distinct from `(tokens, 4608)` and `(scratch, 57)`
  have hAllocKept {a : Range} (ha : a ∈ H.allocs) (hNeTok : tokens ≠ 0 → a ≠ (tokens, 4608))
      (hNeScr : scratch ≠ 0 → a ≠ (scratch, 57)) :
      ∀ i < a.2, memByte k (a.1 + BitVec.ofNat 64 i) = memByte m (a.1 + BitVec.ofNat 64 i) := by
    intro i hi
    have hLim := allocLow_enc hInv ha
    have aEq := toNat_add_ofNat hLim hi
    apply fr.bytes _ (by omega)
    intro w hw
    have hSub : Within (a.1 + BitVec.ofNat 64 i, 1) a := by unfold Within; dsimp only; rw [aEq]; omega
    exact p.window.injective.apart (by omega) (hFacts w hw).1.1
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ ((hFacts w hw).2.2.2 a ha hNeTok hNeScr))
  have hAllocLoad {a : Range} (ha : a ∈ H.allocs) (hNeTok : tokens ≠ 0 → a ≠ (tokens, 4608))
      (hNeScr : scratch ≠ 0 → a ≠ (scratch, 57)) {off bits : Nat} (hFit : off + bits / 8 ≤ a.2) :
      memLoad k (a.1 + BitVec.ofNat 64 off) bits = memLoad m (a.1 + BitVec.ofNat 64 off) bits := by
    apply memLoad_congr; intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hAllocKept ha hNeTok hNeScr (off + i) (by omega)
  -- `MainHeapState` in `k`
  have hTrEq : ∀ i < 26, transformerField k (mainBase entry + 80) i =
      transformerField m (mainBase entry + 80) i := by
    intro i hi
    unfold transformerField; dsimp only
    let off := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
    have hAdd : mainBase entry + 80 + BitVec.ofNat 64 off = mainBase entry + BitVec.ofNat 64 (80 + off) := by
      rw [BitVec.ofNat_add]; generalize mainBase entry = x; bv_omega
    rw [hAdd]; exact hMainLoad (bits := 64) (Nat.le_trans (trOff_bounds hi) (by decide))
  have hTokSlotEq : memLoad k (Alloc.sp (chatCaller entry) + 8) 64 =
      memLoad m (Alloc.sp (chatCaller entry) + 8) 64 := by
    have hEq8 : Alloc.sp (chatCaller entry) + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3344 := by
      rw [chatCaller_sp_eq]; generalize mainBase entry + 968 = x; bv_omega
    have hNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
      rw [hEq8]; exact p.window.at_ (by decide : 3344 ≤ 32712)
    exact hStackBandLoad (by omega) (by omega) (.inl (by dsimp only; omega))
  have hFdEq : memLoad k (mainBase entry + 80 + 264) 32 = memLoad m (mainBase entry + 80 + 264) 32 := by
    rw [show mainBase entry + 80 + 264 = mainBase entry + BitVec.ofNat 64 344 by bv_omega]
    exact hMainLoad (bits := 32) (by decide)
  have hMapEq : memLoad k (mainBase entry + 80 + 272) 64 = memLoad m (mainBase entry + 80 + 272) 64 := by
    rw [show mainBase entry + 80 + 272 = mainBase entry + BitVec.ofNat 64 352 by bv_omega]
    exact hMainLoad (bits := 64) (by decide)
  have hLenEq : memLoad k (mainBase entry + 80 + 280) 64 = memLoad m (mainBase entry + 80 + 280) 64 := by
    rw [show mainBase entry + 80 + 280 = mainBase entry + BitVec.ofNat 64 360 by bv_omega]
    exact hMainLoad (bits := 64) (by decide)
  have hVocEq : memLoad k (mainBase entry + 368) 64 = memLoad m (mainBase entry + 368) 64 :=
    hMainLoad (off := 368) (bits := 64) (by decide)
  have hScoEq : memLoad k (mainBase entry + 376) 64 = memLoad m (mainBase entry + 376) 64 :=
    hMainLoad (off := 376) (bits := 64) (by decide)
  have hIdxEq : memLoad k (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 :=
    hMainLoad (off := 384) (bits := 64) (by decide)
  have hCntEq : memLoad k (mainBase entry + 392) 32 = memLoad m (mainBase entry + 392) 32 :=
    hMainLoad (off := 392) (bits := 32) (by decide)
  have hMaxLenEq : memLoad k (mainBase entry + 368 + 28) 32 = memLoad m (mainBase entry + 368 + 28) 32 := by
    rw [show mainBase entry + 368 + 28 = mainBase entry + BitVec.ofNat 64 396 by bv_omega]
    exact hMainLoad (bits := 32) (by decide)
  have hSamEq : memLoad k (mainBase entry + 56) 64 = memLoad m (mainBase entry + 56) 64 :=
    hMainLoad (off := 56) (bits := 64) (by decide)
  obtain ⟨t, sorted, ht1, ht2, ht3, ht4, htRec, htIdx, htSep, htTok⟩ := ex.mainHeap.tokenizer
  have hVocNeTok : tokens ≠ 0 → (t.vocab, 256000) ≠ (tokens, 4608) :=
    fun hnz h => (htTok.2 (hTokSlot ▸ hnz)).1 (hTokSlot ▸ (congrArg Prod.fst h).symm)
  have hScoNeTok : tokens ≠ 0 → (t.scores, 128000) ≠ (tokens, 4608) :=
    fun hnz h => (htTok.2 (hTokSlot ▸ hnz)).2.1 (hTokSlot ▸ (congrArg Prod.fst h).symm)
  have hVocNeScr : scratch ≠ 0 → (t.vocab, 256000) ≠ (scratch, 57) := fun hnz h =>
    (hScrApart hnz t sorted ht1 ht2 ht3).2.1 (congrArg Prod.fst h)
  have hScoNeScr : scratch ≠ 0 → (t.scores, 128000) ≠ (scratch, 57) := fun hnz h =>
    (hScrApart hnz t sorted ht1 ht2 ht3).2.2.1 (congrArg Prod.fst h)
  have hPtrEq : ∀ j < 32000, t.ptr k j = t.ptr m j := fun j hj => by
    unfold Llama2c.BuildTokenizer.Tables.ptr
    exact hAllocLoad htRec.vocab hVocNeTok hVocNeScr (by omega)
  have hRecK : Llama2c.BuildTokenizer.Records t H k 32000 := by
    refine ⟨htRec.bound, htRec.vocab, htRec.scores, ?_, fun i hi j hj ne => by
      rw [hPtrEq i hi, hPtrEq j hj]; exact htRec.distinct i hi j hj ne⟩
    intro i hi
    have e := htRec.entries i hi
    have hPNeTok : tokens ≠ 0 → (t.ptr m i, (Calls.Tokenizer.piece i).length + 1) ≠ (tokens, 4608) :=
      fun hnz h => (htTok.2 (hTokSlot ▸ hnz)).2.2.2.1 i hi (hTokSlot ▸ (congrArg Prod.fst h).symm)
    have hPNeScr : scratch ≠ 0 → (t.ptr m i, (Calls.Tokenizer.piece i).length + 1) ≠ (scratch, 57) :=
      fun hnz h => (hScrApart hnz t sorted ht1 ht2 ht3).2.2.2.2.1 i hi (congrArg Prod.fst h)
    have hSco : memLoad k (t.score i) 32 = memLoad m (t.score i) 32 := by
      unfold Llama2c.BuildTokenizer.Tables.score
      exact hAllocLoad htRec.scores hScoNeTok hScoNeScr (by omega)
    refine ⟨(hPtrEq i hi).symm ▸ e.owned, ?_, hSco.trans e.score⟩
    rw [hPtrEq i hi]
    refine ⟨e.string.1, fr.readable e.string.2.1, ?_⟩
    intro b hb
    have hBLt : b < (Calls.Tokenizer.piece i).length + 1 := by simpa using hb
    exact (hAllocLoad e.owned hPNeTok hPNeScr (by omega)).trans (e.string.2.2 b hb)
  have hMainHeapK : MainHeapState l entry k H := by
    refine {
      computeHistory := ex.mainHeap.computeHistory.frame
        (fun gs => ⟨fr.readable gs.1, (hStaticLoad (.inl (by unfold Within; decide))).trans gs.2⟩)
        (fun _ _ _ fit => hMainLoad (by omega)) (fun _ _ _ hr => hr)
        (fun _ _ r hr _ sz off fit => hAllocLoad hr (fun _ => descriptorRange_ne sz (by decide)) (fun _ => descriptorRange_ne sz (by decide)) fit)
      inv := hInvK
      owns := fun i hi => by rw [hTrEq i hi]; exact ex.mainHeap.owns i hi
      distinct := fun i hi j hj => by rw [hTrEq i hi, hTrEq j (Nat.lt_trans hj hi)]; exact ex.mainHeap.distinct i hi j hj
      classifier := by rw [hTrEq 9 (by decide)]; exact ex.mainHeap.classifier
      fd := hFdEq.trans ex.mainHeap.fd
      length := hLenEq.trans ex.mainHeap.length
      mapping := by
        rw [hMapEq]
        obtain ⟨m1, m2, m3, m4, m5, m6⟩ := ex.mainHeap.mapping
        exact ⟨m1, m2, m3, m4, m5, fr.readable m6⟩
      tokenizer := ⟨t, sorted, hVocEq.trans ht1, hScoEq.trans ht2, hIdxEq.trans ht3, hCntEq.trans ht4,
        hRecK, htIdx,
        fun i hi hp => by
          rw [hTrEq i hi] at hp ⊢
          obtain ⟨s1, s2, s3, s4⟩ := htSep i hi hp
          exact ⟨s1, s2, s3, fun j hj => by rw [hPtrEq j hj]; exact s4 j hj⟩,
        by
          rw [hTokSlotEq]
          refine ⟨htTok.1, fun hnz => ?_⟩
          obtain ⟨k1, k2, k3, k4, k5, k6⟩ := htTok.2 hnz
          exact ⟨k1, k2, k3, fun j hj => by rw [hPtrEq j hj]; exact k4 j hj,
            fun i hi => by rw [hTrEq i hi]; exact k5 i hi,
            by rw [hSamEq]; exact k6⟩⟩
      sampler := by
        rw [hSamEq]
        refine ⟨ex.mainHeap.sampler.1, fun hnz => ?_⟩
        obtain ⟨s1, s2⟩ := ex.mainHeap.sampler.2 hnz
        exact ⟨fun i hi => by rw [hTrEq i hi]; exact s1 i hi, by rw [hVocEq]; exact s2⟩
    }
  -- `PipeStdioInv`, `ChatInputAt`, `pipeSpent`, `ChatPersistent`
  have hFileRepK {q : Ptr} {kind : Musl.Stdio.FileKind} (rep : FileRep m q kind)
      (hq : Within (q, Musl.Stdio.fileBytes) (0x416fa0, 0x1220)) : FileRep k q kind :=
    rep.words (fr.readable rep.readable) (fr.writable rep.writable)
      (fr.readable rep.bufRead) (fr.writable rep.bufWrite)
      (fun off bits hm => by
        have fit := repWordsFit _ hm
        have hLim : q.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := Nat.le_trans hq.2 (by decide)
        have aEq := toNat_add_ofNat hLim (by omega : off < Musl.Stdio.fileBytes)
        have h1 : 0x416fa0 ≤ q.toNat := hq.1
        have h2 : q.toNat + Musl.Stdio.fileBytes ≤ 0x416fa0 + 0x1220 := hq.2
        have hFitB : off + bits / 8 ≤ Musl.Stdio.fileBytes := fit.2
        exact hStaticLoad (.inl (by unfold Within; dsimp only; rw [aEq]; change 0x416fa0 ≤ _ ∧ _ ≤ 0x416fa0 + 0x1220; omega)))
  have hInputOf : ∀ {rem}, PipeInputWindow l { l.initial with external := m } rem →
      PipeInputWindow l { l.initial with external := k } rem := by
    intro rem ⟨xs, hBytes, hQ⟩
    have h8 : field k stdin 8 64 = field m stdin 8 64 := hStaticLoad (.inl (by unfold Within; decide))
    have h16 : field k stdin 16 64 = field m stdin 16 64 := hStaticLoad (.inl (by unfold Within; decide))
    refine ⟨xs, ⟨by change (field k stdin 16 64).toNat = (field k stdin 8 64).toNat + xs.length; rw [h8, h16]; exact hBytes.extent,
      fun hne => by change Readable k (field k stdin 8 64) xs.length; rw [h8]; exact fr.readable (hBytes.readable hne),
      fun i hi => by
        change memLoad k (field k stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
        rcases stdio.staticIn.readBounds with ⟨h0, h1⟩ | ⟨rb1, rb2, rb3⟩
        · have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBytes.extent
          rw [h0, h1] at hExt; simp at hExt; omega
        · have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBytes.extent
          have hBuf : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat = 0x4177e8 := by unfold Musl.Stdio.FileKind.buffer; decide
          have hCap : Musl.Stdio.FileKind.stdin.capacity = 1024 := rfl
          change (Musl.Stdio.FileKind.stdin.buffer stdin).toNat ≤ (field m stdin 8 64).toNat at rb1
          change (field m stdin 16 64).toNat ≤ (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + Musl.Stdio.FileKind.stdin.capacity at rb3
          rw [hBuf] at rb1; rw [hBuf, hCap] at rb3
          have hBufLim : 0x4177e8 + 1024 ≤ Memory.userLimit := by decide
          have hLeLim : (field m stdin 8 64).toNat + xs.length ≤ Memory.userLimit := by omega
          have aEq := toNat_add_ofNat hLeLim hi
          exact (hStaticLoad (.inl (by unfold Within; dsimp only; rw [aEq]; change 0x416fa0 ≤ _ ∧ _ ≤ 0x416fa0 + 0x1220; omega))).trans (hBytes.bytes i hi)⟩,
      by simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesK] using hQ⟩
  have hSpentK : Loop.pipeSpent l k = Loop.pipeSpent l m := by
    have o40 : field k stdout 40 64 = field m stdout 40 64 := hStaticLoad (.inl (by unfold Within; decide))
    have o56 : field k stdout 56 64 = field m stdout 56 64 := hStaticLoad (.inl (by unfold Within; decide))
    have e40 : field k stderr 40 64 = field m stderr 40 64 := hStaticLoad (.inl (by unfold Within; decide))
    have e56 : field k stderr 56 64 = field m stderr 56 64 := hStaticLoad (.inl (by unfold Within; decide))
    change (Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink).length +
        Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
        Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
    unfold Musl.Stdio.pending
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesK, o40, o56, e40, e56]
  have hPfK : PipeFrame l { l.initial with external := k } := by
    rw [hEqK]
    exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have hStdioK : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := k } := {
    pipes := hPfK
    staticIn := hFileRepK stdio.staticIn (by unfold Within; decide)
    staticOut := hFileRepK stdio.staticOut (by unfold Within; decide)
    staticErr := hFileRepK stdio.staticErr (by unfold Within; decide)
    references := fun q hq => by
      have hOld := stdio.references q hq
      have hIn : Within (q.1, 8) (0x416fa0, 0x1220) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Within; decide)
      exact ⟨fr.readable hOld.1, (hStaticLoad (.inl hIn)).trans hOld.2⟩
    stderrLbf := (hStaticLoad (.inl (by unfold Within; decide))).trans stdio.stderrLbf
    noThreads := ⟨fr.readable stdio.noThreads.1, (hStaticLoad (.inl (by unfold Within; decide))).trans stdio.noThreads.2⟩
    needLocks := ⟨fr.readable stdio.needLocks.1, (hStaticLoad (.inl (by unfold Within; decide))).trans stdio.needLocks.2⟩
    listLock := ⟨fr.readable stdio.listLock.1, (hStaticLoad (.inl (by unfold Within; decide))).trans stdio.listLock.2⟩
    listHead := ⟨fr.readable stdio.listHead.1, fr.writable stdio.listHead.2⟩
    links := by
      have hH : memLoad k 0x4177c0 64 = memLoad m 0x4177c0 64 := hStaticLoad (.inl (by unfold Within; decide))
      rw [hH]; exact stdio.links
    distinct := by simp
    kinds := by simp
    two := by decide
    heapFiles := by simp
    slotsApart := by simp
    staticApart := by simp
    input := by obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, hInputOf hn⟩
    budget := by change Loop.pipeSpent l k ≤ Spec.Llama2c.outMax; rw [hSpentK]; exact stdio.budget
  }
  have hRoK : RodataAtLaunch k := by
    refine ⟨fun a n lo hi => fr.readable (p.rodata.access a n lo hi), ?_, p.rodata.inj.of_space fr.space⟩
    intro a lo hi
    have hIn : Within (a, 1) (0x413000, 0x2de8) := by
      unfold Within; change 0x413000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0x413000 + 0x2de8; omega
    have hEqB : memLoad k a 8 = memLoad m a 8 := hStaticLoad (.inr hIn)
    have hByte := UInt8.toBitVec_inj.mp (by simpa [memLoad] using hEqB)
    exact hByte.trans (p.rodata.byte a lo hi)
  have hUserSentK : memLoad k (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
    have hNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
      rw [chatCaller_sp_eq, bv_sub_add_enc _ 3352 1167 (by decide)]
      exact p.window.at_ (by decide : 2185 ≤ 32712)
    exact (hStackBandLoad (by omega) (by omega) (.inr (by dsimp only; omega))).trans p.userSentinel
  have hMainSavedK : BytesKept entry.external k [(mainBase entry + 920, 56)] := by
    intro r hr i hi
    obtain rfl := List.mem_singleton.mp hr
    have hAddr : mainBase entry + 920 + BitVec.ofNat 64 i = mainBase entry + BitVec.ofNat 64 (920 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    have hL : memLoad k (mainBase entry + 920 + BitVec.ofNat 64 i) 8 =
        memLoad m (mainBase entry + 920 + BitVec.ofNat 64 i) 8 := by
      rw [hAddr]; exact hMainLoad (bits := 8) (by omega)
    have hB := UInt8.toBitVec_inj.mp (by simpa [memLoad] using hL)
    exact hB.trans (p.mainSaved _ (List.mem_singleton.mpr rfl) i hi)
  have hExitK : ExitReads k := {
    fini := ⟨fr.readable p.exitReads.fini.1, (hStaticLoad (.inl (by unfold Within; decide))).trans p.exitReads.fini.2⟩
    weak := ⟨fr.readable p.exitReads.weak.1, (hStaticLoad (.inl (by unfold Within; decide))).trans p.exitReads.weak.2⟩
    lock := ⟨fr.readable p.exitReads.lock.1, (hStaticLoad (.inl (by unfold Within; decide))).trans p.exitReads.lock.2⟩
    tid := fr.readable p.exitReads.tid
    flag := fr.readable p.exitReads.flag
  }
  have hErrnoK : ErrnoOk (heapEnv l) k 0x418078 :=
    p.errno.of_kept fr p.window.injective (fun w hw => ⟨(hFacts w hw).1.1, (hFacts w hw).2.1 _ (.inl (by unfold Within; decide))⟩)
  have hPersK : ChatPersistent l entry k := {
    sys := hSysK
    noFile := fr.space.symm ▸ p.noFile
    modelFd := by rw [hEqK]; exact p.modelFd
    stdinEof := by
      have f0 : field k stdin 0 32 = field m stdin 0 32 := hStaticLoad (.inl (by unfold Within; decide))
      have f8 : field k stdin 8 64 = field m stdin 8 64 := hStaticLoad (.inl (by unfold Within; decide))
      have f16 : field k stdin 16 64 = field m stdin 16 64 := hStaticLoad (.inl (by unfold Within; decide))
      rw [f0, f8, f16]
      simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesK] using p.stdinEof
    rodata := hRoK
    gotFdopen := (hStaticLoad (.inl (by unfold Within; decide))).trans p.gotFdopen
    exitReads := hExitK
    tidWord := (hStaticLoad (.inl (by unfold Within; decide))).trans p.tidWord
    errno := hErrnoK
    window := p.window.of_space fr.space
    layout := p.layout
    abi := p.abi
    top := p.top
    userSentinel := hUserSentK
    mainSaved := hMainSavedK
    timers := ⟨k, ⟨TimersExpired.refl k, tableQuiet_of_kept_enc fr (Exists.choose_spec p.timers).quiet⟩⟩
    heapState := ⟨H, hMainHeapK⟩
    zero := by rw [fr.space]; exact p.zero
    low := by rw [fr.space]; exact p.low
    process := p.process.kept fr
    processAtEntry := (show k.currentProcess? = m.currentProcess? by rw [hEqK]; rfl).trans p.processAtEntry
    maxTokenLen := (p.mainFieldsAfter (fun h _ => hMainLoad h)).1
    bytePieces := (p.mainFieldsAfter (fun h _ => hMainLoad h)).2.1
    samplerFields := (p.mainFieldsAfter (fun h _ => hMainLoad h)).2.2
  }
  -- `Sorted` preserved across `EncodePureWrite`
  have hSortedK : ∀ (t' : Llama2c.BuildTokenizer.Tables) (sorted' : BitVec 64),
      memLoad k (mainBase entry + 368) 64 = t'.vocab →
      memLoad k (mainBase entry + 384) 64 = sorted' →
      sorted' ≠ 0 →
      ∃ src, Llama2c.BuildTokenizer.Encode.Sorted k sorted' src ∧
        ∀ i < 32000, memLoad k (SortTree.cell sorted' i) 64 = t'.ptr k (src i) := by
    intro t' sorted' hv' hs' hnz'
    have hvM : memLoad m (mainBase entry + 368) 64 = t'.vocab := hVocEq.symm.trans hv'
    have hsM : memLoad m (mainBase entry + 384) 64 = sorted' := hIdxEq.symm.trans hs'
    obtain ⟨src, hS, hP⟩ := ex.sortedValid t' sorted' hvM hsM hnz'
    have htVocEq : t'.vocab = t.vocab := hvM.symm.trans ht1
    have hSortedEq : sorted' = sorted := hsM.symm.trans ht3
    rw [hSortedEq] at hnz' hS hP ⊢
    have hSIn : (sorted, 512000) ∈ H.allocs := htIdx.resolve_left hnz'
    have hSNeTok : tokens ≠ 0 → (sorted, 512000) ≠ (tokens, 4608) :=
      fun hnz h => (htTok.2 (hTokSlot ▸ hnz)).2.2.1 (hTokSlot ▸ (congrArg Prod.fst h).symm)
    have hSNeScr : scratch ≠ 0 → (sorted, 512000) ≠ (scratch, 57) :=
      fun hnz h => (hScrApart hnz t sorted ht1 ht2 ht3).2.2.2.1 hnz' (congrArg Prod.fst h)
    have hPtEq' : ∀ j < 32000, t'.ptr m j = t.ptr m j := fun j _ => by
      unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [htVocEq]
    have hPtEqK' : ∀ j < 32000, t'.ptr k j = t.ptr k j := fun j _ => by
      unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [htVocEq]
    have hKeptAll : BytesKept m k ([(sorted, 512000), (t.vocab, 256000)] ++
        (List.range 32000).map fun j => (t.ptr m j, (Calls.Tokenizer.piece j).length + 1)) := by
      intro a ha i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at ha
      rcases ha with (rfl | rfl) | ⟨j, hj, rfl⟩
      · exact hAllocKept hSIn hSNeTok hSNeScr i hi
      · exact hAllocKept htRec.vocab hVocNeTok hVocNeScr i hi
      · have hPNeTok : tokens ≠ 0 → (t.ptr m j, (Calls.Tokenizer.piece j).length + 1) ≠ (tokens, 4608) :=
          fun hnz h => (htTok.2 (hTokSlot ▸ hnz)).2.2.2.1 j hj (hTokSlot ▸ (congrArg Prod.fst h).symm)
        have hPNeScr : scratch ≠ 0 → (t.ptr m j, (Calls.Tokenizer.piece j).length + 1) ≠ (scratch, 57) :=
          fun hnz h => (hScrApart hnz t sorted ht1 ht2 ht3).2.2.2.2.1 j hj (congrArg Prod.fst h)
        exact hAllocKept (htRec.entries j hj).owned hPNeTok hPNeScr i hi
    have hRes := sortedAfterHeap_enc hInvK ⟨hSIn, by simp⟩ (by simp)
      (fun j hj => ⟨(htRec.entries j hj).owned, List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)⟩)
      hKeptAll hS (fun i hi => (hP i hi).trans (hPtEq' (src i) (hS.inside i hi)))
    exact ⟨src, hRes.1, fun i hi => (hRes.2 i hi).trans (hPtEqK' (src i) (hS.inside i hi)).symm⟩
  have hDataRoomK : Mallocng.DataRoom k H need := by
    intro proc lim hProc hLim
    have hProcM : m.currentProcess? = some proc := by
      have : k.currentProcess? = m.currentProcess? := by rw [hEqK]; rfl
      exact this.symm.trans hProc
    exact ex.dataRoom proc lim hProcM hLim
  exact ⟨hPersK, hStdioK, hInputOf input, hSpentK, hTaskK,
    ⟨hMainHeapK, hMaxLenEq.trans ex.maxTokenLen, hSortedK,
     fr.space.symm ▸ ex.hole, fr.space.symm ▸ ex.low, ex.process.kept fr, hDataRoomK⟩⟩

/-- Transport `ChatPersistent`, `PipeStdioInv`, `ChatInputAt`, `pipeSpent`,
    `CallsTaskEntry`, and `ChatEncodeExtras` across installing `dst` into
    `mainBase entry + 384` and running `installIndex` (`indexWritesAll`). -/
theorem encodeAfterInstallIndex {l entry H m k pipePhase} {need : Nat}
    {t : Llama2c.BuildTokenizer.Tables} {dst : BitVec 64} {src : Nat → Nat}
    (p : ChatPersistent l entry m)
    (ex : ChatEncodeExtras l entry m H need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : ChatInputAt l { l.initial with external := m } pipePhase)
    (task : CallsTaskEntry m l.tid)
    (hVoc : memLoad m (mainBase entry + 368) 64 = t.vocab)
    (hSco : memLoad m (mainBase entry + 376) 64 = t.scores)
    (hRec : Llama2c.BuildTokenizer.Records t H m 32000)
    (hDstOwned : (dst, 512000) ∈ H.allocs)
    (hDstApart : MainHeapApartFrom entry m t 0 dst)
    (hDstSlot : memLoad k (mainBase entry + 384) 64 = dst)
    (hSorted : Llama2c.BuildTokenizer.Encode.Sorted k dst src)
    (hPtrs : ∀ i < 32000, memLoad k (SortTree.cell dst i) 64 = t.ptr m (src i))
    (fr : KeptBytes m k ((mainBase entry + 384, 8) ::
      Llama2c.BuildTokenizer.Encode.indexWritesAll ((mainBase entry + 968) - BitVec.ofNat 64 3448) dst)) :
    ChatPersistent l entry k ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := k } ∧
      ChatInputAt l { l.initial with external := k } pipePhase ∧
      Loop.pipeSpent l k = Loop.pipeSpent l m ∧
      CallsTaskEntry k l.tid ∧
      ChatEncodeExtras l entry k H need := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hBaseWin := p.window.base
  have hInv := ex.mainHeap.inv
  obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
  rw [hBaseWin] at fxLo fxHi
  have hDstLim := allocLow_enc hInv hDstOwned
  have hSlotEq : mainBase entry + 384 = (mainBase entry + 968) - BitVec.ofNat 64 584 := mainBase_add_384_enc entry
  have hSlotNat : (mainBase entry + 384).toNat = (mainBase entry + 968).toNat - 584 := by
    rw [hSlotEq]; exact p.window.at_ (by decide : 584 ≤ 32712)
  have hW456 : ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8).toNat = (mainBase entry + 968).toNat - 3456 := by
    change ((mainBase entry + 968) - BitVec.ofNat 64 3448 - BitVec.ofNat 64 8).toNat = _
    rw [bv_sub_sub_enc]; exact p.window.at_ (by decide : 3456 ≤ 32712)
  have hW5744 : ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8 - 2288).toNat = (mainBase entry + 968).toNat - 5744 := by
    change ((mainBase entry + 968) - BitVec.ofNat 64 3448 - BitVec.ofNat 64 8 - BitVec.ofNat 64 2288).toNat = _
    rw [bv_sub_sub_enc, bv_sub_sub_enc]; exact p.window.at_ (by decide : 5744 ≤ 32712)
  have hWFacts : ∀ w ∈ (mainBase entry + 384, 8) ::
      Llama2c.BuildTokenizer.Encode.indexWritesAll ((mainBase entry + 968) - BitVec.ofNat 64 3448) dst,
      (w.1.toNat + w.2 ≤ Memory.userLimit ∧
        ((0x419000 ≤ w.1.toNat ∧ ∀ r ∈ H.regions, NumDisjoint r.range w) ∨
          ∃ a ∈ H.allocs, Within w a)) ∧
      (∀ u : Range, (Within u (0x416fa0, 0x1220) ∨ Within u (0x413000, 0x2de8)) → NumDisjoint u w) ∧
      (∀ u : Range,
        ((mainBase entry + 968).toNat - 3448 ≤ u.1.toNat ∧ u.1.toNat + u.2 ≤ (mainBase entry + 968).toNat + 56) →
        NumDisjoint u (mainBase entry + 384, 8) →
        NumDisjoint u w) ∧
      (∀ a : Range, a ∈ H.allocs → a ≠ (dst, 512000) → NumDisjoint a w) := by
    have hStaticHi (u : Range) (hu : Within u (0x416fa0, 0x1220) ∨ Within u (0x413000, 0x2de8)) :
        u.1.toNat + u.2 ≤ 0x419000 := by
      rcases hu with h1 | h2
      · exact Nat.le_trans h1.2 (by decide)
      · exact Nat.le_trans h2.2 (by decide)
    intro w hw
    unfold Llama2c.BuildTokenizer.Encode.indexWritesAll at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · have hSlot419 : 0x419000 ≤ (mainBase entry + 384).toNat := by
        rw [hSlotNat]; exact Nat.le_trans hSb (Nat.sub_le_sub_left (by decide) _)
      have hInFx : Within (mainBase entry + 384, 8) fx := by unfold Within; dsimp only; rw [hSlotNat]; omega
      exact ⟨⟨by dsimp only; rw [hSlotNat]; omega, .inl ⟨hSlot419,
          fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInFx (hInv.1.regionsForeign r hr fx hfx)⟩⟩,
        fun u hu => .inl (Nat.le_trans (hStaticHi u hu) hSlot419),
        fun _ _ hD => hD,
        fun a ha _ => allocApartStack_enc p hInv ha (by dsimp only; rw [hSlotNat]; omega) (by dsimp only; rw [hSlotNat]; omega)⟩
    · exact ⟨⟨hDstLim, .inr ⟨(dst, 512000), hDstOwned, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩⟩,
        fun u hu => (allocApartStatic_enc p hInv hDstOwned (hStaticHi u hu) hu).symm,
        fun u hu _ => (allocApartStack_enc p hInv hDstOwned (by omega) hu.2).symm,
        fun a ha hne => allocNumDisjoint_enc hInv ha hDstOwned hne⟩
    · have hW456_419 : 0x419000 ≤ ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8).toNat := by
        rw [hW456]; exact Nat.le_trans hSb (Nat.sub_le_sub_left (by decide) _)
      have hInFx : Within ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8, 8) fx := by
        unfold Within; dsimp only; rw [hW456]; omega
      exact ⟨⟨by dsimp only; rw [hW456]; omega, .inl ⟨hW456_419,
          fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInFx (hInv.1.regionsForeign r hr fx hfx)⟩⟩,
        fun u hu => .inl (Nat.le_trans (hStaticHi u hu) hW456_419),
        fun u hu _ => .inr (by dsimp only; rw [hW456]; omega),
        fun a ha _ => allocApartStack_enc p hInv ha (by dsimp only; rw [hW456]; omega) (by dsimp only; rw [hW456]; omega)⟩
    · have hW5744_419 : 0x419000 ≤ ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8 - 2288).toNat := by
        rw [hW5744]; exact Nat.le_trans hSb (Nat.sub_le_sub_left (by decide) _)
      have hInFx : Within ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8 - 2288, 2288) fx := by
        unfold Within; dsimp only; rw [hW5744]; omega
      exact ⟨⟨by dsimp only; rw [hW5744]; omega, .inl ⟨hW5744_419,
          fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInFx (hInv.1.regionsForeign r hr fx hfx)⟩⟩,
        fun u hu => .inl (Nat.le_trans (hStaticHi u hu) hW5744_419),
        fun u hu _ => .inr (by dsimp only; rw [hW5744]; omega),
        fun a ha _ => allocApartStack_enc p hInv ha (by dsimp only; rw [hW5744]; omega) (by dsimp only; rw [hW5744]; omega)⟩
    · exact ⟨⟨hDstLim, .inr ⟨(dst, 512000), hDstOwned, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩⟩,
        fun u hu => (allocApartStatic_enc p hInv hDstOwned (hStaticHi u hu) hu).symm,
        fun u hu _ => (allocApartStack_enc p hInv hDstOwned (by omega) hu.2).symm,
        fun a ha hne => allocNumDisjoint_enc hInv ha hDstOwned hne⟩
  obtain ⟨hInvK, hSysK⟩ := Calls.HeapStatics.preserve hInv p.sys p.window.injective fr (fun w hw => (hWFacts w hw).1)
  obtain ⟨_, hEqK⟩ := fr.eq
  have hPipesK : k.pipes = m.pipes := by rw [hEqK]
  have hTaskK : CallsTaskEntry k l.tid := task.of_tasks (by rw [hEqK]) (by rw [hEqK])
  have hStaticLoad {u : Ptr} {bits : Nat}
      (hu : Within (u, bits / 8) (0x416fa0, 0x1220) ∨ Within (u, bits / 8) (0x413000, 0x2de8)) :
      memLoad k u bits = memLoad m u bits := by
    have hLim : u.toNat + bits / 8 ≤ Memory.userLimit := by
      rcases hu with h1 | h2
      · exact Nat.le_trans h1.2 (by decide)
      · exact Nat.le_trans h2.2 (by decide)
    apply fr.load_disj p.window.injective hLim
    intro w hw; exact ⟨(hWFacts w hw).1.1, (hWFacts w hw).2.1 _ hu⟩
  have hStackBandLoad {u : Ptr} {bits : Nat}
      (hLo : (mainBase entry + 968).toNat - 3448 ≤ u.toNat)
      (hHiU : u.toNat + bits / 8 ≤ (mainBase entry + 968).toNat + 56)
      (hNotSlot : NumDisjoint (u, bits / 8) (mainBase entry + 384, 8)) :
      memLoad k u bits = memLoad m u bits := by
    apply fr.load_disj p.window.injective (by omega)
    intro w hw; exact ⟨(hWFacts w hw).1.1, (hWFacts w hw).2.2.1 _ ⟨hLo, hHiU⟩ hNotSlot⟩
  have hMainLoad {off bits : Nat} (hFit : off + bits / 8 ≤ 976) (hDisj : off + bits / 8 ≤ 384 ∨ 392 ≤ off) :
      memLoad k (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    have hMbNat : (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 := by
      have h := p.window.at_ (k := 968) (by decide)
      rwa [← mainBase_sub_968_enc] at h
    have hNat : (mainBase entry + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - 968 + off := by
      have h1 := toNat_add_ofNat (a := mainBase entry) (n := 977) (by omega) (by omega : off < 977)
      omega
    exact hStackBandLoad (by omega) (by omega) (by rcases hDisj with h1 | h2; exact .inl (by dsimp only; omega); exact .inr (by dsimp only; omega))
  have hAllocLoad {a : Range} (ha : a ∈ H.allocs) (hNeDst : a ≠ (dst, 512000)) {off bits : Nat}
      (hFit : off + bits / 8 ≤ a.2) :
      memLoad k (a.1 + BitVec.ofNat 64 off) bits = memLoad m (a.1 + BitVec.ofNat 64 off) bits := by
    apply memLoad_congr; intro i hi
    have hLim := allocLow_enc hInv ha
    have aEq := toNat_add_ofNat hLim (by omega : off + i < a.2)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply fr.bytes _ (by omega)
    intro w hw
    have hSub : Within (a.1 + BitVec.ofNat 64 (off + i), 1) a := by unfold Within; dsimp only; rw [aEq]; omega
    exact p.window.injective.apart (by omega) (hWFacts w hw).1.1
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ ((hWFacts w hw).2.2.2 a ha hNeDst))
  have hTrEq : ∀ i < 26, transformerField k (mainBase entry + 80) i =
      transformerField m (mainBase entry + 80) i := by
    intro i hi
    unfold transformerField; dsimp only
    let off := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
    have hAdd : mainBase entry + 80 + BitVec.ofNat 64 off = mainBase entry + BitVec.ofNat 64 (80 + off) := by
      rw [BitVec.ofNat_add]; generalize mainBase entry = x; bv_omega
    rw [hAdd]; exact hMainLoad (bits := 64) (Nat.le_trans (trOff_bounds hi) (by decide)) (.inl (trOff_bounds hi))
  have hTokSlotEq : memLoad k (Alloc.sp (chatCaller entry) + 8) 64 =
      memLoad m (Alloc.sp (chatCaller entry) + 8) 64 := by
    have hEq8 : Alloc.sp (chatCaller entry) + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3344 := by
      rw [chatCaller_sp_eq]; generalize mainBase entry + 968 = x; bv_omega
    have hNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
      rw [hEq8]; exact p.window.at_ (by decide : 3344 ≤ 32712)
    exact hStackBandLoad (by omega) (by omega) (.inl (by dsimp only; omega))
  have hVocEq : memLoad k (mainBase entry + 368) 64 = memLoad m (mainBase entry + 368) 64 :=
    hMainLoad (off := 368) (bits := 64) (by decide) (.inl (by decide))
  have hScoEq : memLoad k (mainBase entry + 376) 64 = memLoad m (mainBase entry + 376) 64 :=
    hMainLoad (off := 376) (bits := 64) (by decide) (.inl (by decide))
  have hCntEq : memLoad k (mainBase entry + 392) 32 = memLoad m (mainBase entry + 392) 32 :=
    hMainLoad (off := 392) (bits := 32) (by decide) (.inr (by decide))
  have hMaxLenEq : memLoad k (mainBase entry + 368 + 28) 32 = memLoad m (mainBase entry + 368 + 28) 32 := by
    rw [show mainBase entry + 368 + 28 = mainBase entry + BitVec.ofNat 64 396 by bv_omega]
    exact hMainLoad (bits := 32) (by decide) (.inr (by decide))
  have hSamEq : memLoad k (mainBase entry + 56) 64 = memLoad m (mainBase entry + 56) 64 :=
    hMainLoad (off := 56) (bits := 64) (by decide) (.inl (by decide))
  have hFdEq : memLoad k (mainBase entry + 80 + 264) 32 = memLoad m (mainBase entry + 80 + 264) 32 := by
    rw [show mainBase entry + 80 + 264 = mainBase entry + BitVec.ofNat 64 344 by bv_omega]
    exact hMainLoad (bits := 32) (by decide) (.inl (by decide))
  have hMapEq : memLoad k (mainBase entry + 80 + 272) 64 = memLoad m (mainBase entry + 80 + 272) 64 := by
    rw [show mainBase entry + 80 + 272 = mainBase entry + BitVec.ofNat 64 352 by bv_omega]
    exact hMainLoad (bits := 64) (by decide) (.inl (by decide))
  have hLenEq : memLoad k (mainBase entry + 80 + 280) 64 = memLoad m (mainBase entry + 80 + 280) 64 := by
    rw [show mainBase entry + 80 + 280 = mainBase entry + BitVec.ofNat 64 360 by bv_omega]
    exact hMainLoad (bits := 64) (by decide) (.inl (by decide))
  have hPtrEq : ∀ j < 32000, t.ptr k j = t.ptr m j := fun j hj => by
    unfold Llama2c.BuildTokenizer.Tables.ptr
    exact hAllocLoad hRec.vocab (fun h => hDstApart.2.1 (congrArg Prod.fst h)) (by omega)
  have hRecK : Llama2c.BuildTokenizer.Records t H k 32000 := by
    refine ⟨hRec.bound, hRec.vocab, hRec.scores, ?_, fun i hi j hj ne => by
      rw [hPtrEq i hi, hPtrEq j hj]; exact hRec.distinct i hi j hj ne⟩
    intro i hi
    have e := hRec.entries i hi
    have hScoL : memLoad k (t.score i) 32 = memLoad m (t.score i) 32 := by
      unfold Llama2c.BuildTokenizer.Tables.score
      exact hAllocLoad hRec.scores (fun h => hDstApart.2.2.1 (congrArg Prod.fst h)) (by omega)
    refine ⟨(hPtrEq i hi).symm ▸ e.owned, ?_, hScoL.trans e.score⟩
    rw [hPtrEq i hi]
    refine ⟨e.string.1, fr.readable e.string.2.1, ?_⟩
    intro b hb
    have hBLt : b < (Calls.Tokenizer.piece i).length + 1 := by simpa using hb
    exact (hAllocLoad e.owned (fun h => hDstApart.2.2.2.2.1 i hi (congrArg Prod.fst h)) (by omega)).trans (e.string.2.2 b hb)
  obtain ⟨t0, sorted0, ht01, ht02, ht03, ht04, _, _, ht0Sep, ht0Tok⟩ := ex.mainHeap.tokenizer
  have ht0VocEq : t0.vocab = t.vocab := ht01.symm.trans hVoc
  have ht0ScoEq : t0.scores = t.scores := ht02.symm.trans hSco
  have ht0PtrEq : ∀ j < 32000, t0.ptr m j = t.ptr m j := fun j _ => by
    unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [ht0VocEq]
  have hMainHeapK : MainHeapState l entry k H := {
    computeHistory := ex.mainHeap.computeHistory.frame
      (fun gs => ⟨fr.readable gs.1, (hStaticLoad (.inl (by unfold Within; decide))).trans gs.2⟩)
      (fun _ _ _ fit => hMainLoad (by omega) (.inl (by omega))) (fun _ _ _ hr => hr)
      (fun _ _ r hr _ sz off fit => hAllocLoad hr (descriptorRange_ne sz (by decide)) fit)
    inv := hInvK
    owns := fun i hi => by rw [hTrEq i hi]; exact ex.mainHeap.owns i hi
    distinct := fun i hi j hj => by rw [hTrEq i hi, hTrEq j (Nat.lt_trans hj hi)]; exact ex.mainHeap.distinct i hi j hj
    classifier := by rw [hTrEq 9 (by decide)]; exact ex.mainHeap.classifier
    fd := hFdEq.trans ex.mainHeap.fd
    length := hLenEq.trans ex.mainHeap.length
    mapping := by
      rw [hMapEq]
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := ex.mainHeap.mapping
      exact ⟨m1, m2, m3, m4, m5, fr.readable m6⟩
    tokenizer := ⟨t, dst, hVocEq.trans hVoc, hScoEq.trans hSco, hDstSlot, hCntEq.trans ht04,
      hRecK, .inr hDstOwned,
      fun i hi hp => by
        rw [hTrEq i hi] at hp ⊢
        obtain ⟨s1, s2, _, s4⟩ := ht0Sep i hi hp
        exact ⟨ht0VocEq ▸ s1, ht0ScoEq ▸ s2, hDstApart.1 i hi hp,
          fun j hj => by rw [hPtrEq j hj, ← ht0PtrEq j hj]; exact s4 j hj⟩,
      by
        rw [hTokSlotEq]
        refine ⟨ht0Tok.1, fun hnz => ?_⟩
        obtain ⟨k1, k2, _, k4, k5, k6⟩ := ht0Tok.2 hnz
        exact ⟨ht0VocEq ▸ k1, ht0ScoEq ▸ k2, hDstApart.2.2.2.2.2.1 hnz,
          fun j hj => by rw [hPtrEq j hj, ← ht0PtrEq j hj]; exact k4 j hj,
          fun i hi => by rw [hTrEq i hi]; exact k5 i hi,
          by rw [hSamEq]; exact k6⟩⟩
    sampler := by
      rw [hSamEq]
      refine ⟨ex.mainHeap.sampler.1, fun hnz => ?_⟩
      obtain ⟨s1, s2⟩ := ex.mainHeap.sampler.2 hnz
      exact ⟨fun i hi => by rw [hTrEq i hi]; exact s1 i hi, by rw [hVocEq]; exact s2⟩
  }
  have hFileRepK {q : Ptr} {kind : Musl.Stdio.FileKind} (rep : FileRep m q kind)
      (hq : Within (q, Musl.Stdio.fileBytes) (0x416fa0, 0x1220)) : FileRep k q kind :=
    rep.words (fr.readable rep.readable) (fr.writable rep.writable)
      (fr.readable rep.bufRead) (fr.writable rep.bufWrite)
      (fun off bits hm => by
        have fit := repWordsFit _ hm
        have hLim : q.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := Nat.le_trans hq.2 (by decide)
        have aEq := toNat_add_ofNat hLim (by omega : off < Musl.Stdio.fileBytes)
        have h1 : 0x416fa0 ≤ q.toNat := hq.1
        have h2 : q.toNat + Musl.Stdio.fileBytes ≤ 0x416fa0 + 0x1220 := hq.2
        have hFitB : off + bits / 8 ≤ Musl.Stdio.fileBytes := fit.2
        exact hStaticLoad (.inl (by unfold Within; dsimp only; rw [aEq]; change 0x416fa0 ≤ _ ∧ _ ≤ 0x416fa0 + 0x1220; omega)))
  have hInputOf : ∀ {rem}, PipeInputWindow l { l.initial with external := m } rem →
      PipeInputWindow l { l.initial with external := k } rem := by
    intro rem ⟨xs, hBytes, hQ⟩
    have h8 : field k stdin 8 64 = field m stdin 8 64 := hStaticLoad (.inl (by unfold Within; decide))
    have h16 : field k stdin 16 64 = field m stdin 16 64 := hStaticLoad (.inl (by unfold Within; decide))
    refine ⟨xs, ⟨by change (field k stdin 16 64).toNat = (field k stdin 8 64).toNat + xs.length; rw [h8, h16]; exact hBytes.extent,
      fun hne => by change Readable k (field k stdin 8 64) xs.length; rw [h8]; exact fr.readable (hBytes.readable hne),
      fun i hi => by
        change memLoad k (field k stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
        rcases stdio.staticIn.readBounds with ⟨h0, h1⟩ | ⟨rb1, rb2, rb3⟩
        · have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBytes.extent
          rw [h0, h1] at hExt; simp at hExt; omega
        · have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBytes.extent
          have hBuf : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat = 0x4177e8 := by unfold Musl.Stdio.FileKind.buffer; decide
          have hCap : Musl.Stdio.FileKind.stdin.capacity = 1024 := rfl
          change (Musl.Stdio.FileKind.stdin.buffer stdin).toNat ≤ (field m stdin 8 64).toNat at rb1
          change (field m stdin 16 64).toNat ≤ (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + Musl.Stdio.FileKind.stdin.capacity at rb3
          rw [hBuf] at rb1; rw [hBuf, hCap] at rb3
          have hBufLim : 0x4177e8 + 1024 ≤ Memory.userLimit := by decide
          have hLeLim : (field m stdin 8 64).toNat + xs.length ≤ Memory.userLimit := by omega
          have aEq := toNat_add_ofNat hLeLim hi
          exact (hStaticLoad (.inl (by unfold Within; dsimp only; rw [aEq]; change 0x416fa0 ≤ _ ∧ _ ≤ 0x416fa0 + 0x1220; omega))).trans (hBytes.bytes i hi)⟩,
      by simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesK] using hQ⟩
  have hSpentK : Loop.pipeSpent l k = Loop.pipeSpent l m := by
    have o40 : field k stdout 40 64 = field m stdout 40 64 := hStaticLoad (.inl (by unfold Within; decide))
    have o56 : field k stdout 56 64 = field m stdout 56 64 := hStaticLoad (.inl (by unfold Within; decide))
    have e40 : field k stderr 40 64 = field m stderr 40 64 := hStaticLoad (.inl (by unfold Within; decide))
    have e56 : field k stderr 56 64 = field m stderr 56 64 := hStaticLoad (.inl (by unfold Within; decide))
    change (Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink).length +
        Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
        Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
    unfold Musl.Stdio.pending
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesK, o40, o56, e40, e56]
  have hPfK : PipeFrame l { l.initial with external := k } := by
    rw [hEqK]
    exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have hStdioK : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := k } := {
    pipes := hPfK
    staticIn := hFileRepK stdio.staticIn (by unfold Within; decide)
    staticOut := hFileRepK stdio.staticOut (by unfold Within; decide)
    staticErr := hFileRepK stdio.staticErr (by unfold Within; decide)
    references := fun q hq => by
      have hOld := stdio.references q hq
      have hIn : Within (q.1, 8) (0x416fa0, 0x1220) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Within; decide)
      exact ⟨fr.readable hOld.1, (hStaticLoad (.inl hIn)).trans hOld.2⟩
    stderrLbf := (hStaticLoad (.inl (by unfold Within; decide))).trans stdio.stderrLbf
    noThreads := ⟨fr.readable stdio.noThreads.1, (hStaticLoad (.inl (by unfold Within; decide))).trans stdio.noThreads.2⟩
    needLocks := ⟨fr.readable stdio.needLocks.1, (hStaticLoad (.inl (by unfold Within; decide))).trans stdio.needLocks.2⟩
    listLock := ⟨fr.readable stdio.listLock.1, (hStaticLoad (.inl (by unfold Within; decide))).trans stdio.listLock.2⟩
    listHead := ⟨fr.readable stdio.listHead.1, fr.writable stdio.listHead.2⟩
    links := by
      have hH : memLoad k 0x4177c0 64 = memLoad m 0x4177c0 64 := hStaticLoad (.inl (by unfold Within; decide))
      rw [hH]; exact stdio.links
    distinct := by simp
    kinds := by simp
    two := by decide
    heapFiles := by simp
    slotsApart := by simp
    staticApart := by simp
    input := by obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, hInputOf hn⟩
    budget := by change Loop.pipeSpent l k ≤ Spec.Llama2c.outMax; rw [hSpentK]; exact stdio.budget
  }
  have hRoK : RodataAtLaunch k := by
    refine ⟨fun a n lo hi => fr.readable (p.rodata.access a n lo hi), ?_, p.rodata.inj.of_space fr.space⟩
    intro a lo hi
    have hIn : Within (a, 1) (0x413000, 0x2de8) := by
      unfold Within; change 0x413000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0x413000 + 0x2de8; omega
    have hEqB : memLoad k a 8 = memLoad m a 8 := hStaticLoad (.inr hIn)
    exact (UInt8.toBitVec_inj.mp (by simpa [memLoad] using hEqB)).trans (p.rodata.byte a lo hi)
  have hUserSentK : memLoad k (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
    have hNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
      rw [chatCaller_sp_eq, bv_sub_add_enc _ 3352 1167 (by decide)]
      exact p.window.at_ (by decide : 2185 ≤ 32712)
    exact (hStackBandLoad (by omega) (by omega) (.inl (by dsimp only; omega))).trans p.userSentinel
  have hMainSavedK : BytesKept entry.external k [(mainBase entry + 920, 56)] := by
    intro r hr i hi
    obtain rfl := List.mem_singleton.mp hr
    have hAddr : mainBase entry + 920 + BitVec.ofNat 64 i = mainBase entry + BitVec.ofNat 64 (920 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    have hL : memLoad k (mainBase entry + 920 + BitVec.ofNat 64 i) 8 =
        memLoad m (mainBase entry + 920 + BitVec.ofNat 64 i) 8 := by
      rw [hAddr]; exact hMainLoad (bits := 8) (by omega) (.inr (by omega))
    exact (UInt8.toBitVec_inj.mp (by simpa [memLoad] using hL)).trans (p.mainSaved _ (List.mem_singleton.mpr rfl) i hi)
  have hExitK : ExitReads k := {
    fini := ⟨fr.readable p.exitReads.fini.1, (hStaticLoad (.inl (by unfold Within; decide))).trans p.exitReads.fini.2⟩
    weak := ⟨fr.readable p.exitReads.weak.1, (hStaticLoad (.inl (by unfold Within; decide))).trans p.exitReads.weak.2⟩
    lock := ⟨fr.readable p.exitReads.lock.1, (hStaticLoad (.inl (by unfold Within; decide))).trans p.exitReads.lock.2⟩
    tid := fr.readable p.exitReads.tid
    flag := fr.readable p.exitReads.flag
  }
  have hPersK : ChatPersistent l entry k := {
    sys := hSysK
    noFile := fr.space.symm ▸ p.noFile
    modelFd := by rw [hEqK]; exact p.modelFd
    stdinEof := by
      have f0 : field k stdin 0 32 = field m stdin 0 32 := hStaticLoad (.inl (by unfold Within; decide))
      have f8 : field k stdin 8 64 = field m stdin 8 64 := hStaticLoad (.inl (by unfold Within; decide))
      have f16 : field k stdin 16 64 = field m stdin 16 64 := hStaticLoad (.inl (by unfold Within; decide))
      rw [f0, f8, f16]
      simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesK] using p.stdinEof
    rodata := hRoK
    gotFdopen := (hStaticLoad (.inl (by unfold Within; decide))).trans p.gotFdopen
    exitReads := hExitK
    tidWord := (hStaticLoad (.inl (by unfold Within; decide))).trans p.tidWord
    errno := p.errno.of_kept fr p.window.injective (fun w hw => ⟨(hWFacts w hw).1.1, (hWFacts w hw).2.1 _ (.inl (by unfold Within; decide))⟩)
    window := p.window.of_space fr.space
    layout := p.layout
    abi := p.abi
    top := p.top
    userSentinel := hUserSentK
    mainSaved := hMainSavedK
    timers := ⟨k, ⟨TimersExpired.refl k, tableQuiet_of_kept_enc fr (Exists.choose_spec p.timers).quiet⟩⟩
    heapState := ⟨H, hMainHeapK⟩
    zero := by rw [fr.space]; exact p.zero
    low := by rw [fr.space]; exact p.low
    process := p.process.kept fr
    processAtEntry := (show k.currentProcess? = m.currentProcess? by rw [hEqK]; rfl).trans p.processAtEntry
    maxTokenLen := (p.mainFieldsAfter (fun h d => hMainLoad h d)).1
    bytePieces := (p.mainFieldsAfter (fun h d => hMainLoad h d)).2.1
    samplerFields := (p.mainFieldsAfter (fun h d => hMainLoad h d)).2.2
  }
  have hSortedK : ∀ (t' : Llama2c.BuildTokenizer.Tables) (sorted' : BitVec 64),
      memLoad k (mainBase entry + 368) 64 = t'.vocab →
      memLoad k (mainBase entry + 384) 64 = sorted' →
      sorted' ≠ 0 →
      ∃ src', Llama2c.BuildTokenizer.Encode.Sorted k sorted' src' ∧
        ∀ i < 32000, memLoad k (SortTree.cell sorted' i) 64 = t'.ptr k (src' i) := by
    intro t' sorted' hv' hs' _
    have hEqS : sorted' = dst := hs'.symm.trans hDstSlot
    have hEqV : t'.vocab = t.vocab := hv'.symm.trans (hVocEq.trans hVoc)
    subst hEqS
    refine ⟨src, hSorted, fun i hi => ?_⟩
    have hTp : t'.ptr k (src i) = t.ptr m (src i) := by
      have h1 : t'.ptr k (src i) = t.ptr k (src i) := by
        unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [hEqV]
      exact h1.trans (hPtrEq (src i) (hSorted.inside i hi))
    rw [hTp]; exact hPtrs i hi
  have hDataRoomK : Mallocng.DataRoom k H need := by
    intro proc lim hProc hLim
    have hProcM : m.currentProcess? = some proc := by
      have : k.currentProcess? = m.currentProcess? := by rw [hEqK]; rfl
      exact this.symm.trans hProc
    exact ex.dataRoom proc lim hProcM hLim
  exact ⟨hPersK, hStdioK, hInputOf input, hSpentK, hTaskK,
    ⟨hMainHeapK, hMaxLenEq.trans ex.maxTokenLen, hSortedK,
     fr.space.symm ▸ ex.hole, fr.space.symm ▸ ex.low, ex.process.kept fr, hDataRoomK⟩⟩

end ProvableZdr.Llama2c.ChatLoop



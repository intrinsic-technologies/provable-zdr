import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward.KeepPersistent.Frame

namespace ProvableZdr.Llama2c.Parts.Forward.KeepPersistent

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Llama2c.Main.Cleanup (transformerField)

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

theorem transport {l entry regs m k H} (p : ChatPersistent l entry m)
    (stack : word regs 4 = Alloc.sp (chatCaller entry))
    (owned : Parts.Forward.RunBuffersOwned entry m H) (visit : ChatVisitHeap l entry m H)
    (fr : KeptBytes m k ([(word regs 4 - 8, 8)] ++ Parts.Forward.positionWrites entry regs m)) :
    ChatPersistent l entry k ∧ ChatVisitHeap l entry k H := by
  have hLow := p.window.low
  have hHi := p.window.high
  have hInv := visit.mainHeap.inv
  have hFacts := fun w hw => writeFacts p stack owned hInv (w := w) hw
  obtain ⟨hInvK, hSysK⟩ := Calls.HeapStatics.preserve hInv p.sys p.window.injective fr
    (fun w hw => (hFacts w hw).1)
  obtain ⟨_, hEqK⟩ := fr.eq
  have hPipesK : k.pipes = m.pipes := by rw [hEqK]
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
      (hHiU : u.toNat + bits / 8 ≤ (mainBase entry + 968).toNat + 56) :
      memLoad k u bits = memLoad m u bits := by
    apply fr.load_disj p.window.injective (by omega)
    intro w hw
    exact ⟨(hFacts w hw).1.1, (hFacts w hw).2.2.1 _ ⟨hLo, hHiU⟩⟩
  have hMainLoad {off bits : Nat} (hFit : off + bits / 8 ≤ 976) :
      memLoad k (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    have hMbNat : (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 := by
      have h := p.window.at_ (k := 968) (by decide)
      rwa [← mainBase_sub_968_enc] at h
    have hNat : (mainBase entry + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - 968 + off := by
      have h1 := toNat_add_ofNat (a := mainBase entry) (n := 977) (by omega) (by omega : off < 977)
      omega
    exact hStackBandLoad (by omega) (by omega)

  have hAllocKept {a : Range} (ha : a ∈ H.allocs) (apart : ∀ f, a ≠ (runPtr entry m f, f.bytes)) :
      ∀ i < a.2, memByte k (a.1 + BitVec.ofNat 64 i) = memByte m (a.1 + BitVec.ofNat 64 i) := by
    intro i hi
    have hLim := allocLow_enc hInv ha
    have aEq := toNat_add_ofNat hLim hi
    apply fr.bytes _ (by omega)
    intro w hw
    have hSub : Within (a.1 + BitVec.ofNat 64 i, 1) a := by unfold Within; dsimp only; rw [aEq]; omega
    exact p.window.injective.apart (by omega) (hFacts w hw).1.1
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ ((hFacts w hw).2.2.2 a ha apart))
  have hAllocLoad {a : Range} (ha : a ∈ H.allocs) (apart : ∀ f, a ≠ (runPtr entry m f, f.bytes))
      {off bits : Nat} (hFit : off + bits / 8 ≤ a.2) :
      memLoad k (a.1 + BitVec.ofNat 64 off) bits = memLoad m (a.1 + BitVec.ofNat 64 off) bits := by
    apply memLoad_congr
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hAllocKept ha apart (off + i) (by omega)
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
    exact hStackBandLoad (by omega) (by omega)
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
  have hSamEq : memLoad k (mainBase entry + 56) 64 = memLoad m (mainBase entry + 56) 64 :=
    hMainLoad (off := 56) (bits := 64) (by decide)
  obtain ⟨t, sorted, ht1, ht2, ht3, ht4, htRec, htIdx, htSep, htTok⟩ := visit.mainHeap.tokenizer

  have sep (f : ProvableZdr.Llama2c.RunState.Field) := by
    have hi : 10 + f.ctorIdx < 26 := by cases f <;> decide
    have h := htSep (10 + f.ctorIdx) hi
    dsimp only at h
    rw [field_eq] at h
    exact h (owned f).1
  have hVocSep (f : ProvableZdr.Llama2c.RunState.Field) : (t.vocab,256000) ≠ (runPtr entry m f,f.bytes) :=
    fun eq => (sep f).1 (congrArg Prod.fst eq).symm
  have hScoSep (f : ProvableZdr.Llama2c.RunState.Field) : (t.scores,128000) ≠ (runPtr entry m f,f.bytes) :=
    fun eq => (sep f).2.1 (congrArg Prod.fst eq).symm
  have hPtrEq : ∀ j < 32000, t.ptr k j = t.ptr m j := fun j hj => by
    unfold Llama2c.BuildTokenizer.Tables.ptr
    exact hAllocLoad htRec.vocab hVocSep (by omega)
  have hRecK : Llama2c.BuildTokenizer.Records t H k 32000 := by
    refine ⟨htRec.bound, htRec.vocab, htRec.scores, ?_, fun i hi j hj ne => by
      rw [hPtrEq i hi, hPtrEq j hj]; exact htRec.distinct i hi j hj ne⟩
    intro i hi
    have e := htRec.entries i hi

    have hPieceSep (f : ProvableZdr.Llama2c.RunState.Field) :
        (t.ptr m i,(Calls.Tokenizer.piece i).length + 1) ≠ (runPtr entry m f,f.bytes) :=
      fun eq => (sep f).2.2.2 i hi (congrArg Prod.fst eq).symm
    have hSco : memLoad k (t.score i) 32 = memLoad m (t.score i) 32 := by
      unfold Llama2c.BuildTokenizer.Tables.score
      exact hAllocLoad htRec.scores hScoSep (by omega)
    refine ⟨(hPtrEq i hi).symm ▸ e.owned, ?_, hSco.trans e.score⟩
    rw [hPtrEq i hi]
    refine ⟨e.string.1, fr.readable e.string.2.1, ?_⟩
    intro b hb
    have hBLt : b < (Calls.Tokenizer.piece i).length + 1 := by simpa using hb
    exact (hAllocLoad e.owned hPieceSep (by omega)).trans (e.string.2.2 b hb)
  have hMainHeapK : MainHeapState l entry k H := by
    refine {
      computeHistory := visit.mainHeap.computeHistory.frame
        (fun gs => ⟨fr.readable gs.1, (hStaticLoad (.inl (by unfold Within; decide))).trans gs.2⟩)
        (fun _ _ _ fit => hMainLoad (by omega)) (fun _ _ _ hr => hr)
        (fun _ _ r hr _ sz off fit => hAllocLoad hr (fun f eq => by
          have size := congrArg Prod.snd eq
          change _ = f.bytes at size
          have diff : f.bytes ≠ 16 ∧ f.bytes ≠ 512 := by cases f <;> decide
          omega) fit)
      inv := hInvK
      owns := fun i hi => by rw [hTrEq i hi]; exact visit.mainHeap.owns i hi
      distinct := fun i hi j hj => by rw [hTrEq i hi, hTrEq j (Nat.lt_trans hj hi)]; exact visit.mainHeap.distinct i hi j hj
      classifier := by rw [hTrEq 9 (by decide)]; exact visit.mainHeap.classifier
      fd := hFdEq.trans visit.mainHeap.fd
      length := hLenEq.trans visit.mainHeap.length
      mapping := by
        rw [hMapEq]
        obtain ⟨m1, m2, m3, m4, m5, m6⟩ := visit.mainHeap.mapping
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
        refine ⟨visit.mainHeap.sampler.1, fun hnz => ?_⟩
        obtain ⟨s1, s2⟩ := visit.mainHeap.sampler.2 hnz
        exact ⟨fun i hi => by rw [hTrEq i hi]; exact s1 i hi, by rw [hVocEq]; exact s2⟩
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
    exact (hStackBandLoad (by omega) (by omega)).trans p.userSentinel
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
    timers := ⟨_, (Exists.choose_spec p.timers).afterWrites fr⟩
    heapState := ⟨H, hMainHeapK⟩
    zero := by rw [fr.space]; exact p.zero
    low := by rw [fr.space]; exact p.low
    process := p.process.kept fr
    processAtEntry := (show k.currentProcess? = m.currentProcess? by rw [hEqK]; rfl).trans p.processAtEntry
    maxTokenLen := (p.mainFieldsAfter (fun h _ => hMainLoad h)).1
    bytePieces := (p.mainFieldsAfter (fun h _ => hMainLoad h)).2.1
    samplerFields := (p.mainFieldsAfter (fun h _ => hMainLoad h)).2.2
  }

  refine ⟨hPersK, hMainHeapK, visit.sortedValid.afterFrame visit.mainHeap hMainHeapK hVocEq hIdxEq ?_⟩
  intro r hr size
  apply hAllocKept hr
  intro f eq
  have same := congrArg Prod.snd eq
  change r.2 = f.bytes at same
  have diff : f.bytes ≠ 512000 ∧ f.bytes ≠ 256000 := by cases f <;> decide
  omega

end ProvableZdr.Llama2c.Parts.Forward.KeepPersistent

import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.PostFile

/-! The loop's memory facts after a returning null read (`loopReadPost` for
    `NullRead.spec`). The destination is the unmapped page zero, so it is
    apart from every mapped byte; the FILE keeps equal read cursors. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Llama2c.Main.Cleanup ProvableZdr.Mallocng ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine
open ProvableZdr.Llama2c.Basic.Frame (Survives Mapped)

set_option maxRecDepth 16000

/-- Nothing mapped resolves into the unmapped page zero. -/
theorem zeroApart {m : KernelData} (hole : (Memory.space m).mappingAt? 0 = none) {a : Ptr} {n size : Nat}
    (small : size ≤ 4096) : Apart m a n 0 size := by
  intro i _ j hj cell _ right
  have e : ((0 : Ptr) + BitVec.ofNat 64 j).toNat = j := by
    have : j < 4096 := by omega
    bv_omega
  rw [e] at right
  have z : j / BackingStore.pageSize = 0 := Nat.div_eq_of_lt (by show j < 4096; omega)
  simp only [AddressSpace.mappingAt?, Nat.zero_div] at hole
  simp only [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, z, hole, Option.bind_none,
    Option.map_none] at right
  exact absurd right (by simp)

/-- **Post-return facts of a null loop `fread`.** -/
theorem nullReadPost {l entry H₀ ds J fp pos pages unread} {y : State image} {d : Call} {out rs}
    (cut : CutState l .tokenizer entry H₀)
    (setup : NullSetup l J d fp pos pages unread)
    (memEq : d.mem = y.machine.external)
    (spArg : d.rsp = reg (atPrefix l entry) .rsp - 80)
    (one : Llama2c.word d.args 2 = 1) (positive : 0 < (Fread.size d).toNat) (small : (Fread.size d).toNat ≤ 28)
    (null : Fread.dst d = 0)
    (holeY : (Memory.space y.machine.external).mappingAt? 0 = none)
    (frame80 : TokFrame l entry H₀ ds J y.machine 80)
    (fileY : FileStateAt l J y.machine fp pos)
    (pre : NullRead.spec.pre d d.args d.mem)
    (post : NullRead.spec.post d out rs) :
    TokMem l entry J out.store ∧
    PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := out.store } ∧
    ExitFile.consumed out.store fp ∧
    Llama2c.Main.BuildTokenizerSampler.Pristine l { y.machine with external := out.store } ∧
    Memory.space out.store = Memory.space d.mem ∧ out.store.pipes = d.mem.pipes := by
  let slot := cut.extra.1
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let outerRsp := S + 8 + 968
  have spEq : d.rsp = outerRsp - BitVec.ofNat 64 1056 := by rw [spArg]; dsimp [outerRsp, S, s₀]; bv_omega
  have hole : (Memory.space d.mem).mappingAt? 0 = none := memEq ▸ holeY
  have winD : Window d.mem outerRsp 32712 56 := memEq ▸ frame80.heap.window
  have invD : HeapInv (heapEnv l) d.mem J := memEq ▸ frame80.heap.inv
  have low := winD.low
  have high := winD.high
  have stackBase : 0x419000 ≤ outerRsp.toNat - 32712 := frame80.layout.stackBase
  have topOuter : outerRsp.toNat + 56 ≤ AddressSpace.userAddressLimit := slot.top
  have limLe : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have spNat : d.rsp.toNat = outerRsp.toNat - 1056 := spEq ▸ winD.at_ (k := 1056) (by decide)
  have sp256Nat : (d.rsp - 256).toNat = outerRsp.toNat - 1312 := by
    have e : d.rsp - 256 = outerRsp - 1312 := by rw [spEq, BitVec.sub_sub]; rfl
    rw [e]; exact winD.at_ (k := 1312) (by decide)
  have fpLow : fp.toNat + allocationBytes ≤ Memory.userLimit := by
    have h1 := setup.fpTop
    rw [setup.fpEq] at h1
    change fp.toNat + 1264 ≤ Memory.userLimit
    omega
  have dstZero : Fread.dst d = 0 := null
  have sizeSmall : (Fread.size d).toNat ≤ 4096 := by omega
  have stD : PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := d.mem } :=
    fileY.stdio.sameStore memEq
  have pristineD : Llama2c.Main.BuildTokenizerSampler.Pristine l { y.machine with external := d.mem } :=
    fileY.pristine.sameStore memEq
  have apartFread {a_ : Ptr} {len : Nat} (hlo : a_.toNat + len ≤ Memory.userLimit)
      (hSp : NumDisjoint (a_, len) (d.rsp - 256, 256))
      (hFp : NumDisjoint (a_, len) (fp, allocationBytes))
      (hErr : NumDisjoint (a_, len) (0x4180ac, 4)) :
      ∀ r ∈ Basic.Frame.freadWrites d, Apart d.mem a_ len r.1 r.2 := by
    intro r hr
    simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact winD.injective.apart hlo (by dsimp only; rw [sp256Nat]; omega) hSp
    · rw [setup.fpEq]; exact winD.injective.apart hlo fpLow hFp
    · dsimp only; rw [dstZero]; exact zeroApart hole sizeSmall
    · rw [setup.errnoEq]; exact winD.injective.apart hlo (by decide) hErr
  have hFsApart : ∀ r ∈ Basic.Frame.freadWrites d, Apart d.mem (Llama2c.word d.args 53) 8 r.1 r.2 := by
    rw [setup.fsEq]
    exact apartFread (by decide) (.inl (by rw [sp256Nat]; change 0x418078 + 8 ≤ outerRsp.toNat - 1312; omega))
      (by simpa only [setup.fsEq, setup.fpEq] using setup.refill.tpFile)
      (by unfold NumDisjoint; decide)
  have bounds : NBounds d :=
    ⟨by rw [spNat]; omega, by rw [spNat]; omega, setup.fpEq ▸ fpLow,
      by
        rw [dstZero]
        change 0 + (Fread.size d).toNat ≤ Memory.userLimit
        have : 28 ≤ Memory.userLimit := by decide
        omega,
      positive⟩
  obtain ⟨frOut, viewOut⟩ := nullFrame bounds pre hFsApart post
  have kkOut : FreadKernelKeep l d.mem out.store := nullKernelKeep post
  obtain ⟨repOut, consumedOut, link104, link112, sysOut⟩ :=
    nullFileFacts setup one positive small null hole post
  have fpStackGap : NumDisjoint (fp, allocationBytes) (windowRange outerRsp 32712 56) :=
    alloc_foreign invD setup.own frame80.layout.stackForeign
  have fpDataGap : NumDisjoint (fp, allocationBytes) (0x416fa0, 0x1220) :=
    alloc_foreign invD setup.own ⟨_, frame80.layout.dataSeg, Nat.le_refl _, Nat.le_refl _⟩
  have keepRangeBytes {a_ : Ptr} {len : Nat} (rd : Readable d.mem a_ len)
      (hSp : NumDisjoint (a_, len) (d.rsp - 256, 256))
      (hFp : NumDisjoint (a_, len) (fp, allocationBytes))
      (hErr : NumDisjoint (a_, len) (0x4180ac, 4)) :
      ∀ i < len, memByte out.store (a_ + BitVec.ofNat 64 i) = memByte d.mem (a_ + BitVec.ofNat 64 i) := by
    intro i hi
    have addr := toNat_add_ofNat rd.1 hi
    have hlo1 : (a_ + BitVec.ofNat 64 i).toNat < Memory.userLimit := by rw [addr]; have := rd.1; omega
    have hm1 : Mapped d.mem (a_ + BitVec.ofNat 64 i) 1 := Mapped.of_readable (rd.sub (by rw [addr]; omega) (by rw [addr]; omega))
    have hap := apartFread rd.1 hSp hFp hErr
    exact frOut.bytes _ hlo1 (hm1.2 0 (by decide)) (fun r hr =>
      ((hap r hr).symm.sub rd.1 (by rw [addr]; omega) (by rw [addr]; omega)).symm)
  have keepLoad {a_ : Ptr} {bits : Nat} (rd : Readable d.mem a_ (bits / 8))
      (hSp : NumDisjoint (a_, bits / 8) (d.rsp - 256, 256))
      (hFp : NumDisjoint (a_, bits / 8) (fp, allocationBytes))
      (hErr : NumDisjoint (a_, bits / 8) (0x4180ac, 4)) :
      memLoad out.store a_ bits = memLoad d.mem a_ bits :=
    frOut.load (Mapped.of_readable rd) (apartFread rd.1 hSp hFp hErr)
  have dataSegKeep {a_ : Ptr} {bits : Nat} (rd : Readable d.mem a_ (bits / 8))
      (hLo : 0x416fa0 ≤ a_.toNat) (hHi : a_.toNat + bits / 8 ≤ 0x4180ac) :
      memLoad out.store a_ bits = memLoad d.mem a_ bits := by
    have part : Within (a_, bits / 8) (0x416fa0, 0x1220) := ⟨hLo, by change a_.toNat + bits / 8 ≤ 0x416fa0 + 0x1220; omega⟩
    exact keepLoad rd (.inl (by change a_.toNat + bits / 8 ≤ (d.rsp - 256).toNat; rw [sp256Nat]; omega))
      (NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ fpDataGap.symm) (.inl hHi)
  have topKeep {a_ : Ptr} {bits j : Nat} (hj : j ≤ 1032) (hn : bits / 8 ≤ j + 56)
      (aNat : a_.toNat = outerRsp.toNat - j) (rdD : Readable d.mem a_ (bits / 8)) :
      memLoad out.store a_ bits = memLoad d.mem a_ bits := by
    have part : Within (a_, bits / 8) (windowRange outerRsp 32712 56) := by
      change (outerRsp - BitVec.ofNat 64 32712).toNat ≤ a_.toNat ∧
        a_.toNat + bits / 8 ≤ (outerRsp - BitVec.ofNat 64 32712).toNat + (32712 + 56)
      rw [winD.base, aNat]; omega
    exact keepLoad rdD (.inr (by rw [sp256Nat, aNat]; omega))
      (NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ fpStackGap.symm)
      (.inr (by change 0x4180ac + 4 ≤ a_.toNat; rw [aNat]; omega))
  -- HeapInv and HeapHere on out.store
  have fieldsApart : ∀ f ∈ J.fields, ∀ r ∈ Basic.Frame.freadWrites d,
      Apart d.mem f.range.1 f.range.2 r.1 r.2 := by
    intro f hf r hr
    have fld := invD.2.1.fields f hf
    have fLow : f.range.1.toNat + f.range.2 ≤ Memory.userLimit := fld.1.1
    simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have inW : InWindow outerRsp 32712 56 (d.rsp - 256, 256) :=
        ⟨1312, by decide, by change 256 ≤ 1312 + 56; decide, by rw [spEq, BitVec.sub_sub]; rfl⟩
      exact winD.injective.apart fLow (by dsimp only; rw [sp256Nat]; omega)
        ((frame80.heap.windowSafe inW).2.1 f hf)
    · rw [setup.fpEq]
      exact winD.injective.apart fLow fpLow ((allocSafe invD setup.own ⟨Nat.le_refl _, Nat.le_refl _⟩
        (by simpa only [setup.fsEq, setup.fpEq] using setup.refill.tpFile) fpLow).2.1 f hf)
    · dsimp only; rw [dstZero]; exact zeroApart hole sizeSmall
    · rw [setup.errnoEq]
      exact winD.injective.apart fLow (by decide) (fieldApart invD.1.layout frame80.heap.errnoOff hf)
  have invOut : HeapInv (heapEnv l) out.store J := by
    have rd {p_ n_} (a_ : Readable d.mem p_ n_) : Readable out.store p_ n_ := ⟨a_.1, Accessible.of_space' viewOut a_.2⟩
    have wr {p_ n_} (a_ : Writable (heapEnv l).code d.mem p_ n_) : Writable (heapEnv l).code out.store p_ n_ :=
      ⟨a_.1, Accessible.of_space' viewOut a_.2.1, fun q hq => Apart.of_space' viewOut (a_.2.2 q hq)⟩
    have mem := invD.2.1
    have data := invD.2.2
    refine ⟨invD.1, ⟨?_, fun regR hReg yes => ⟨rd (mem.rw regR hReg yes).1, wr (mem.rw regR hReg yes).2⟩,
      rd mem.ctxRW.1, wr mem.ctxRW.2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      have fld := mem.fields f hf
      have width : 8 * f.width / 8 = f.width := by omega
      refine ⟨rd fld.1, (frOut.load (n := 8 * f.width) (by rw [width]; exact Mapped.of_readable fld.1) ?_).trans fld.2⟩
      rw [width]; exact fieldsApart f hf
    · rw [viewOut]; exact data.budget
    · intro regR hReg x_ lo_ hi_ p_ off_ found
      rw [kkOut.fs]; exact data.noFile regR hReg x_ lo_ hi_ p_ off_ (viewOut ▸ found)
    · intro regR hReg x_ lo_ hi_; rw [viewOut]; exact data.regionsAnon regR hReg x_ lo_ hi_
    · intro x_ hx_
      obtain ⟨pos_, cov⟩ := data.foreignMapped x_ hx_
      exact ⟨pos_, fun i hi => viewOut ▸ cov i hi⟩
    · intro sp actual
      obtain ⟨old, initial_, _⟩ := (memEq ▸ frame80.heap.sys).space
      have selected : sp = old := by
        have hv : (out.store.currentSpace?).getD {} = (d.mem.currentSpace?).getD {} := viewOut
        rw [actual, initial_] at hv
        exact hv
      exact selected ▸ data.brk old initial_
  have errnoOut : ErrnoOk (heapEnv l) out.store 0x418078 := by
    have old := memEq ▸ frame80.heap.errno
    have rd1 : Readable out.store 0x418078 8 := ⟨old.1.1, Accessible.of_space' viewOut old.1.2⟩
    have rd2 : Readable out.store 0x4180ac 4 := ⟨old.2.2.1.1, Accessible.of_space' viewOut old.2.2.1.2⟩
    have wr2 : Writable (heapEnv l).code out.store 0x4180ac 4 :=
      ⟨old.2.2.2.1, Accessible.of_space' viewOut old.2.2.2.2.1, fun q hq => Apart.of_space' viewOut (old.2.2.2.2.2 q hq)⟩
    have val1 : memLoad out.store 0x418078 64 = 0x418078 :=
      (dataSegKeep old.1 (by decide) (by decide)).trans old.2.1
    exact ⟨rd1, val1, rd2, wr2⟩
  have heapOut : HeapHere (heapEnv l) J 0x418078 (frameKeep s₀) out.store outerRsp 32712 56 :=
    ⟨winD.of_space viewOut, invOut, sysOut, errnoOut, frame80.heap.tpOut, frame80.heap.stackOff,
     frame80.heap.tpOff, frame80.heap.errnoOff, fun z => absurd z (Llama2c.Calls.initOfAlloc invD setup.own), frame80.heap.keepOff,
     fun r hr => ⟨(memEq ▸ frame80.heap.keepMapped r hr).1, Accessible.of_space' viewOut (memEq ▸ frame80.heap.keepMapped r hr).2⟩⟩
  -- `TokMem` components
  have savedWord {dOff val : Nat} (small : dOff ≤ 56) (fits : val < 2 ^ 64)
      (old : Composition.Word y.machine (S - BitVec.ofNat 64 dOff) 8 val)
      (s' : KernelState) (hs' : s'.external = out.store) :
      Composition.Word s' (S - BitVec.ofNat 64 dOff) 8 val := by
    have addrEq : S - BitVec.ofNat 64 dOff = outerRsp - BitVec.ofNat 64 (976 + dOff) := by
      dsimp [outerRsp]; rw [BitVec.ofNat_add]; bv_omega
    have aNat : (S - BitVec.ofNat 64 dOff).toNat = outerRsp.toNat - (976 + dOff) :=
      addrEq ▸ winD.at_ (by omega)
    have rdD : Readable d.mem (S - BitVec.ofNat 64 dOff) 8 := addrEq ▸ winD.readAt (by omega) (by omega)
    have rdO : Readable out.store (S - BitVec.ofNat 64 dOff) 8 := ⟨rdD.1, Accessible.of_space' viewOut rdD.2⟩
    have eqLoad : memLoad out.store (S - BitVec.ofNat 64 dOff) 64 = memLoad d.mem (S - BitVec.ofNat 64 dOff) 64 :=
      topKeep (j := 976 + dOff) (by omega) (by omega) aNat rdD
    have hTop : (S - BitVec.ofNat 64 dOff).toNat + 8 ≤ AddressSpace.userAddressLimit := by
      rw [aNat]; omega
    exact keepPhysicalWord (s := y.machine) (z := s') fits (memEq ▸ rdD) (hs' ▸ rdO) hTop
      (by rw [hs', ← memEq]; exact eqLoad) old
  have keptFrame : BytesKept s₀.external out.store (frameKeep s₀) := by
    intro r hr i hi
    have prev := frame80.kept r hr i hi
    rw [← memEq] at prev
    refine Eq.trans ?_ prev
    have rdMax : Readable d.mem r.1 (max 1 r.2) := memEq ▸ frame80.heap.keepMapped r hr
    have rd1 : Readable d.mem r.1 r.2 := rdMax.sub (Nat.le_refl _) (by omega)
    have hOff := frame80.heap.keepOff r hr
    have hFp : NumDisjoint r (fp, allocationBytes) := by
      obtain ⟨regR, hReg, _, hLo, hHi⟩ := invD.1.allocsGroup (fp, allocationBytes) setup.own
      have hDisjReg := hOff.1 regR hReg
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨hLo, hHi⟩ (keepRange_apart hDisjReg)
    have hErr : NumDisjoint r (0x4180ac, 4) := by
      have hE := hOff.2.2; unfold errnoAddr at hE; simpa using hE
    have hSp : NumDisjoint r (d.rsp - 256, 256) := by
      have e : d.rsp - 256 = outerRsp - BitVec.ofNat 64 1312 := by rw [spEq, BitVec.sub_sub]; rfl
      rw [e]; exact (frameKeepAway cut frame80 r hr).1
    exact keepRangeBytes rd1 hSp hFp hErr i hi
  have builtOut : TransformerMem l J out.store base := by
    have bD := memEq ▸ frame80.built
    have keepBase (off bits : Nat) (fit : off + bits / 8 ≤ 368) :
        memLoad out.store (base + BitVec.ofNat 64 off) bits = memLoad d.mem (base + BitVec.ofNat 64 off) bits := by
      have e : base = outerRsp - 968 := by dsimp [base, outerRsp]; bv_omega
      have n : base.toNat = outerRsp.toNat - 968 := e ▸ winD.at_ (k := 968) (by decide)
      have rdB : Readable d.mem base 368 := e ▸ winD.readAt (k := 968) (by decide) (by decide)
      have h369 : base.toNat + 369 ≤ Memory.userLimit := by rw [n]; omega
      have ha : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := toNat_add_ofNat h369 (by omega)
      have rdSub : Readable d.mem (base + BitVec.ofNat 64 off) (bits / 8) :=
        rdB.sub (by rw [ha]; omega) (by rw [ha]; omega)
      exact topKeep (j := 968 - off) (by omega) (by omega) (by rw [ha, n]; omega) rdSub
    have tfEq (i : Nat) (hi : i < 26) :
        transformerField out.store (base + 80) i = transformerField d.mem (base + 80) i := by
      unfold transformerField
      dsimp only
      let off := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
      have hOff : 80 + off + 8 ≤ 368 := by
        dsimp [off]
        by_cases h1 : i < 2
        · simp [h1]; omega
        · by_cases h2 : i < 9
          · simp [h1, h2]; omega
          · by_cases h3 : i = 9
            · simp [h3]
            · simp [h1, h2, h3]; omega
      have hAddr : base + 80 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) := by
        rw [BitVec.ofNat_add]; bv_omega
      change memLoad out.store (base + 80 + BitVec.ofNat 64 off) 64 = memLoad d.mem (base + 80 + BitVec.ofNat 64 off) 64
      rw [hAddr]; exact keepBase (80 + off) 64 hOff
    have mBaseEq : modelBase out.store base = modelBase d.mem base := by
      unfold modelBase
      have hAddr : base + 80 + 272 = base + BitVec.ofNat 64 352 := by bv_omega
      rw [hAddr]; exact keepBase 352 64 (by decide)
    refine ⟨fun i hi => by rw [tfEq i hi]; exact bD.owns i hi,
      fun i hi j hj => by rw [tfEq i hi, tfEq j (by omega)]; exact bD.distinct i hi j hj,
      by rw [tfEq 9 (by decide)]; exact bD.classifier,
      by have hA : base + 80 + 264 = base + BitVec.ofNat 64 344 := by bv_omega
         rw [hA]; exact (keepBase 344 32 (by decide)).trans (by rw [← hA]; exact bD.fd),
      kkOut.desc 3 _ bD.descriptor,
      by have hA : base + 80 + 280 = base + BitVec.ofNat 64 360 := by bv_omega
         rw [hA]; exact (keepBase 360 64 (by decide)).trans (by rw [← hA]; exact bD.length),
      ?_⟩
    rw [mBaseEq]
    exact ⟨bD.mapping.1, bD.mapping.2.1, bD.mapping.2.2.1, bD.mapping.2.2.2.1,
      ⟨bD.mapping.2.2.2.2.1, Accessible.of_space' viewOut bD.mapping.2.2.2.2.2⟩⟩
  have shutOut : ExitReads out.store := by
    have sh := memEq ▸ frame80.shutdown
    exact ⟨⟨⟨sh.fini.1.1, Accessible.of_space' viewOut sh.fini.1.2⟩, (dataSegKeep sh.fini.1 (by decide) (by decide)).trans sh.fini.2⟩,
      ⟨⟨sh.weak.1.1, Accessible.of_space' viewOut sh.weak.1.2⟩, (dataSegKeep sh.weak.1 (by decide) (by decide)).trans sh.weak.2⟩,
      ⟨⟨sh.lock.1.1, Accessible.of_space' viewOut sh.lock.1.2⟩, (dataSegKeep sh.lock.1 (by decide) (by decide)).trans sh.lock.2⟩,
      ⟨sh.tid.1, Accessible.of_space' viewOut sh.tid.2⟩,
      ⟨sh.flag.1, Accessible.of_space' viewOut sh.flag.2⟩⟩
  have tidOut : memLoad out.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
    (dataSegKeep (memEq ▸ frame80.shutdown.tid) (by decide) (by decide)).trans (memEq ▸ frame80.tid)
  have bcOut : BeforeChat out.store := by
    have bc := memEq ▸ frame80.beforeChat
    exact bc.ofFields
      (dataSegKeep (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide))
      (dataSegKeep (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide))
      (dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide))
  have tokMem : TokMem l entry J out.store :=
    ⟨fun save hs s' eq' => savedWord (by simp only [builderSaves, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (BitVec.isLt _) (frame80.saved save hs) s' eq',
     fun s' eq' => by simpa [S] using savedWord (dOff := 0) (by decide) (by decide) (by simpa [S] using frame80.ret) s' eq',
     heapOut, keptFrame, builtOut, shutOut, tidOut, bcOut⟩
  -- `PipeStdioInv` on `out.store`
  have staticRepOut {p_ : Ptr} {kind : Musl.Stdio.FileKind} (rep : FileRep d.mem p_ kind)
      (hLo : 0x416fa0 ≤ p_.toNat) (hHi : p_.toNat + 232 ≤ 0x4180ac) : FileRep out.store p_ kind :=
    rep.ofFields viewOut (fun off bits h => by
      have hle : off + bits / 8 ≤ 232 := h
      have h233 : p_.toNat + 233 ≤ Memory.userLimit := by
        have : (0x4180ac : Nat) + 1 ≤ Memory.userLimit := (by decide)
        omega
      have ha := toNat_add_ofNat h233 (i := off) (by omega)
      exact dataSegKeep (rep.readable.sub (by rw [ha]; omega) (by change _ + bits / 8 ≤ p_.toNat + 232; rw [ha]; omega))
        (by rw [ha]; omega) (by rw [ha]; omega))
  have stdioOut : PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := out.store } := by
    refine ⟨staticRepOut stD.staticIn (by decide) (by decide),
      staticRepOut stD.staticOut (by decide) (by decide),
      staticRepOut stD.staticErr (by decide) (by decide),
      fun pair hp => ⟨⟨(stD.references pair hp).1.1, Accessible.of_space' viewOut (stD.references pair hp).1.2⟩,
        (dataSegKeep (stD.references pair hp).1 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (stD.references pair hp).2⟩,
      kkOut.pipeFrame { y.machine with external := d.mem } rfl stD.pipes,
      (dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide)).trans stD.stderrLbf,
      ⟨⟨stD.noThreads.1.1, Accessible.of_space' viewOut stD.noThreads.1.2⟩,
        (dataSegKeep stD.noThreads.1 (by decide) (by decide)).trans stD.noThreads.2⟩,
      ⟨⟨stD.needLocks.1.1, Accessible.of_space' viewOut stD.needLocks.1.2⟩,
        (dataSegKeep stD.needLocks.1 (by decide) (by decide)).trans stD.needLocks.2⟩,
      ⟨⟨stD.listLock.1.1, Accessible.of_space' viewOut stD.listLock.1.2⟩,
        (dataSegKeep stD.listLock.1 (by decide) (by decide)).trans stD.listLock.2⟩,
      ⟨⟨stD.listHead.1.1, Accessible.of_space' viewOut stD.listHead.1.2⟩,
        ⟨stD.listHead.2.1, Accessible.of_space' viewOut stD.listHead.2.2.1, fun q hq => Apart.of_space' viewOut (stD.listHead.2.2.2 q hq)⟩⟩,
      ?_, stD.distinct, stD.kinds, stD.two, ?_, ?_, ?_, ?_, ?_⟩
    · have hHead := dataSegKeep (a_ := 0x4177c0) (bits := 64) stD.listHead.1 (by decide) (by decide)
      have hL := stD.links
      simp only [Linked] at hL ⊢
      rw [hHead, link104, link112]; exact hL
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨.inr rfl, setup.own, repOut, kkOut.desc 4 _ (stD.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self).2.2.2⟩
    · intro g hg g' hg' hne
      obtain rfl := List.mem_singleton.mp hg; obtain rfl := List.mem_singleton.mp hg'; exact (hne rfl).elim
    · intro g hg r hr
      exact Apart.of_space' viewOut (stD.staticApart g hg r hr)
    · obtain ⟨nIn, bufIn, hBuf, hEqIn⟩ := stD.input
      have h8 := dataSegKeep (a_ := stdin + 8#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide)
      have h16 := dataSegKeep (a_ := stdin + 16#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide)
      have hPipes : Spec.Llama2c.pipeBytes { y.machine with external := out.store } l.ports.source =
          Spec.Llama2c.pipeBytes { y.machine with external := d.mem } l.ports.source := by
        unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [kkOut.pipes]
      refine ⟨nIn, bufIn, ⟨by unfold field; dsimp only; rw [h8, h16]; exact hBuf.extent,
        fun hne => by unfold field; dsimp only; rw [h8]; exact ⟨(hBuf.readable hne).1, Accessible.of_space' viewOut (hBuf.readable hne).2⟩,
        fun i hi => ?_⟩, hPipes ▸ hEqIn⟩
      unfold field; dsimp only; rw [h8]
      rcases stD.staticIn.readBounds with ⟨z8, z16⟩ | ⟨hLoIn, hMidIn, hHiIn⟩
      · have ext0 := hBuf.extent; rw [z8, z16] at ext0; simp at ext0; omega
      · have hne : bufIn ≠ [] := by intro he; rw [he] at hi; simp at hi
        have rdBuf : Readable d.mem (field d.mem stdin 8 64) bufIn.length := hBuf.readable hne
        have addrIn := toNat_add_ofNat rdBuf.1 hi
        have hLoIn' : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat ≤ (field d.mem stdin 8 64).toNat := hLoIn
        have hHiIn' : (field d.mem stdin 16 64).toNat ≤ (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + 1024 := hHiIn
        have hBufLo : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat = 0x4177e8 := by decide
        have hBufHi : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + 1024 ≤ 0x4180ac := by decide
        have hExt : (field d.mem stdin 16 64).toNat = (field d.mem stdin 8 64).toNat + bufIn.length := hBuf.extent
        unfold field at rdBuf addrIn hLoIn' hHiIn' hExt
        exact (dataSegKeep (rdBuf.sub (by rw [addrIn]; omega) (by rw [addrIn]; omega))
          (by rw [addrIn]; omega) (by rw [addrIn]; omega)).trans (hBuf.bytes i hi)
    · have hB := stD.budget
      have hPipes : Spec.Llama2c.pipeBytes { y.machine with external := out.store } l.ports.sink =
          Spec.Llama2c.pipeBytes { y.machine with external := d.mem } l.ports.sink := by
        unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [kkOut.pipes]
      unfold CutCharge stdoutPending stderrPending filePending at hB ⊢
      dsimp only at hB ⊢
      rw [hPipes,
        dataSegKeep (a_ := 0x417220 + 40) (bits := 64) (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide),
        dataSegKeep (a_ := 0x417220 + 56) (bits := 64) (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide),
        dataSegKeep (a_ := 0x417020 + 40) (bits := 64) (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide),
        dataSegKeep (a_ := 0x417020 + 56) (bits := 64) (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide)]
      exact hB
  have hP (id : PipeId) : Spec.Llama2c.pipeBytes { y.machine with external := out.store } id =
      Spec.Llama2c.pipeBytes { y.machine with external := d.mem } id := by
    unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [kkOut.pipes]
  have pristineOut : Llama2c.Main.BuildTokenizerSampler.Pristine l { y.machine with external := out.store } :=
    pristineD.ofFields (hP _) (hP _)
      (by unfold field; dsimp only
          rw [dataSegKeep (a_ := stdin + 8#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide),
              dataSegKeep (a_ := stdin + 16#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide)]
          exact pristineD.empty)
      (fun f hf off hoff => by
        unfold field; dsimp only
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hoff
        rcases hf with rfl | rfl <;> rcases hoff with rfl | rfl
        · exact dataSegKeep (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide)
        · exact dataSegKeep (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide)
        · exact dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide)
        · exact dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide))
  exact ⟨tokMem, stdioOut, consumedOut, pristineOut, viewOut, kkOut.pipes⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

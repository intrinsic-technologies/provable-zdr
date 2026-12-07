import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenPost
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenReceipts
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableSaved
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableMapping
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableTransformer
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableWindow
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontStdio
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontBound
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FileState
import ProvableZdr.Llama2c.BuildTokenizer.FileCursor
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainMalloc
import ProvableZdr.Llama2c.BuildTokenizer.Machine.PieceRules
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowEntry
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadTransport
import ProvableZdr.Llama2c.ReadCheckpoint.OpenLiteralsLaunch
import ProvableZdr.Llama2c.Calls.HeapWrites
import ProvableZdr.Llama2c.Musl.Stdio.FopenInvMemory
import ProvableZdr.Llama2c.Musl.Stdio.Formats
import ProvableZdr.Llama2c.Main.Cleanup.ClosePipes
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapTimers
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AllocationKeys

/-! Full readiness (`openReady`, with no gaps) and postcondition
(`openPostCore` and `openPostOf`) for the tokenizer builder's `fopen("/t", "rb")`
call (B2).

- `openReady` constructs a `Fopen.Context` anchored at the physical call
  `⟨w, y.machine.external⟩` with `tokenizerOpenKeep` (which retains `openKeep`,
  `frameKeep`, and the checkpoint mapping) and proves `Fopen.TimerReady a`
  directly from `TokenizerSlot`, `OpenEntryFacts`, and `Build.AtScores`,
  eliminating all gaps (`streams`, `files`, `path`, `timer`, `staticOff`,
  `staticReadable`, `dataLimit`).
- `openPostCore` proves every non-receipt field of `OpenPost` across all three
  `Fopen.TimerResult` outcomes (`.denied`, `.opened`, `.failed`), plus the
  heap/charge witness `OpenOutcomeHeap`.
- `openPostOf` combines `openPostCore` with the nested-malloc physical receipt
  witness `OpenInteriorReceipts` to deliver the exact existential conclusion of
  `OpenPost`, including `HeapAt` and `FrontBound ... 3`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng Musl.Stdio Img Llama2c.Calls

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

/-! ###Gap-free `fopen` context and `openReady` -/

/-- Retained ranges for the tokenizer's `fopen`: all `openKeep` ranges
    (including `(d.rsp, 1112)` and `openStaticKeep`), `frameKeep s₀`, and the
    live checkpoint mapping `(modelPtr, mappingLength)`. -/
def tokenizerOpenKeep (s₀ : KernelState) (d : Call) (modelPtr : Ptr) : List Range :=
  Llama2c.ReadCheckpoint.openKeep d 1112 ++ frameKeep s₀ ++ [(modelPtr, mappingLength), (reg s₀ .rsi, 8)]

/-- The concrete `Fopen.Context` for the tokenizer's `fopen("/t", "rb")` call. -/
noncomputable def tokenizerOpenContext (l : Launch) (s₀ : KernelState) (J : HeapState)
    (d : Call) (modelPtr : Ptr) : Fopen.Context :=
  ⟨d, l.initial, l.tid, [], l.ports.model, l.ports.tokenizer, true,
    heapEnv l, J, 0x418078, tokenizerOpenKeep s₀ d modelPtr, 0⟩

/-- Shape constraints on the `Fopen.Context` needed by `openPostCore` and
    `openPostOf`. Every field is discharged automatically by `openReady`. -/
structure OpenContextShape (l : Launch) (entry : List Decision) (J : HeapState)
    (y : State image) (v w : Regs) (a : Fopen.Context) : Prop where
  caller : a.caller = ⟨w, y.machine.external⟩
  rsp : a.caller.rsp = reg (atPrefix l entry) .rsp - 80
  obj : Llama2c.word v 5 = reg (atPrefix l entry) .rsp + 8 + 368
  fs : Llama2c.word w 53 = 0x418078
  env : a.E = heapEnv l
  heap : a.H = J
  tp : a.tp = 0x418078
  token : a.token = true
  old : a.old = 0
  tokenizer : a.tokenizer = l.ports.tokenizer
  statics : ∀ r ∈ FileHeap.staticRanges, r ∈ a.keep
  bank : (reg (atPrefix l entry) .rsp - 80, 1112) ∈ a.keep
  frame : ∀ r ∈ frameKeep (atPrefix l entry), r ∈ a.keep
  model : (modelBase y.machine.external (reg (atPrefix l entry) .rsp + 8), mappingLength) ∈ a.keep
  path : (reg (atPrefix l entry) .rsi, 8) ∈ a.keep
  argvHigh : (reg (atPrefix l entry) .rsp + 8 + 968).toNat ≤
    (memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 8) 64).toNat
  top : (reg (atPrefix l entry) .rsp + 8 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit

private theorem keptBytesSymm {m₀ m : KernelData} {W : List Range} (h : KeptBytes m₀ m W) :
    KeptBytes m m₀ W := by
  obtain ⟨b, rfl⟩ := h.eq
  exact ⟨⟨m₀.backing, rfl⟩, fun a ha ap => (h.bytes a ha ap).symm, h.nextPage.symm,
    fun p o ho no => (h.cells p o ho no).symm⟩

private theorem samePageReadable {m : KernelData} {p q : Ptr} {n k : Nat}
    (h : Readable m p n) (npos : 0 < n) (low : q.toNat + k ≤ Memory.userLimit)
    (same : ∀ i < k, (q.toNat + i) / 4096 = p.toNat / 4096) : Readable m q k := by
  obtain ⟨mp, found, perm⟩ := h.2 0 npos
  refine ⟨low, fun i hi => ⟨mp, ?_, perm⟩⟩
  change (Memory.space m).mapping? ((q.toNat + i) / 4096) = some mp
  change (Memory.space m).mapping? ((p.toNat + 0) / 4096) = some mp at found
  rw [Nat.add_zero] at found
  rw [same i hi]
  exact found

private theorem openStaticOff {E : HeapEnv} {H : HeapState} {m : KernelData}
    (inv : HeapInv E m H) (ro : (0x413000, 0x2de8) ∈ E.foreign)
    (dataSeg : (0x416fa0, 0x1220) ∈ E.foreign) {x : Range} (hx : x ∈ Llama2c.ReadCheckpoint.openStaticKeep) :
    (∀ r ∈ H.regions, NumDisjoint (keepRange x) r.range) ∧
      NumDisjoint x (ctxAddr, ctxSize) ∧ NumDisjoint x (errnoAddr 0x418078, 4) := by
  have bounds : ∀ r ∈ Llama2c.ReadCheckpoint.openStaticKeep,
      (Within (keepRange r) (0x413000, 0x2de8) ∨ Within (keepRange r) (0x416fa0, 0x1220)) ∧
      NumDisjoint r (ctxAddr, ctxSize) ∧ NumDisjoint r (errnoAddr 0x418078, 4) := by
    intro r hr
    unfold Llama2c.ReadCheckpoint.openStaticKeep FileHeap.staticRanges fdopenGlobals at hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl))
    all_goals refine ⟨?_, by unfold NumDisjoint ctxAddr ctxSize; decide, by unfold NumDisjoint errnoAddr; decide⟩
    all_goals first
      | exact .inl (by unfold Within keepRange; decide)
      | exact .inr (by unfold Within keepRange; decide)
  obtain ⟨seg, ctx, err⟩ := bounds x hx
  refine ⟨fun r hr => ?_, ctx, err⟩
  rcases seg with hro | hda
  · exact (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hro (inv.1.regionsForeign r hr _ ro)).symm
  · exact (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hda (inv.1.regionsForeign r hr _ dataSeg)).symm

private theorem openStaticReadable {l s H} (files : Concrete.StdioInv l s H)
    (tidRead : Readable s.external 0x4180a8 4) {x : Range} (hx : x ∈ Llama2c.ReadCheckpoint.openStaticKeep) :
    Readable s.external x.1 (max 1 x.2) := by
  have p416 : Readable s.external 0x416fc0 8 := (files.references (0x416fc0, stderr) (by decide)).1
  have p417 : Readable s.external 0x417361 1 := files.threads.1
  have lit := Llama2c.ReadCheckpoint.OpenLiterals.of_rodata files.rodata files.gotFdopen
  unfold Llama2c.ReadCheckpoint.openStaticKeep at hx
  rcases List.mem_append.mp hx with front | extra
  · rcases List.mem_append.mp front with statics | globs
    · unfold FileHeap.staticRanges at statics
      simp only [List.mem_cons, List.not_mem_nil, or_false] at statics
      rcases statics with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact files.staticIn.readable
      · exact files.staticOut.readable
      · exact files.staticErr.readable
      · exact samePageReadable p417 (by decide) (by decide) (fun i hi => by change (0x4177c8 + i) / 4096 = 0x417361 / 4096; omega)
      · exact samePageReadable p417 (by decide) (by decide) (fun i hi => by change (0x4177e0 + i) / 4096 = 0x417361 / 4096; omega)
      · -- (0x417c00, 1032) spans pages 0x417 (first 1024 bytes) and 0x418 (last 8 bytes)
        refine ⟨by decide, fun i hi => ?_⟩
        by_cases lo : i < 1024
        · obtain ⟨mp, found, perm⟩ := p417.2 0 (by decide)
          refine ⟨mp, ?_, perm⟩
          change (Memory.space s.external).mapping? ((0x417c00 + i) / 4096) = some mp
          change (Memory.space s.external).mapping? ((0x417361 + 0) / 4096) = some mp at found
          rw [show (0x417c00 + i) / 4096 = (0x417361 + 0) / 4096 by omega]; exact found
        · obtain ⟨mp, found, perm⟩ := tidRead.2 0 (by decide)
          refine ⟨mp, ?_, perm⟩
          change (Memory.space s.external).mapping? ((0x417c00 + i) / 4096) = some mp
          change (Memory.space s.external).mapping? ((0x4180a8 + 0) / 4096) = some mp at found
          change i < 1032 at hi
          rw [show (0x417c00 + i) / 4096 = (0x4180a8 + 0) / 4096 by omega]; exact found
      · exact samePageReadable p416 (by decide) (by decide) (fun i hi => by change (0x416fc0 + i) / 4096 = 0x416fc0 / 4096; omega)
      · exact (files.references (0x417008, stderr) (by decide)).1
      · exact (files.references (0x417108, stdin) (by decide)).1
      · exact (files.references (0x417208, stdout) (by decide)).1
      · exact files.threads.1
      · exact files.locks.1
      · exact files.listLock.1
      · exact files.listHead.1
    · unfold fdopenGlobals at globs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at globs
      rcases globs with rfl | rfl | rfl | rfl | rfl
      · exact files.threads.1
      · exact samePageReadable p416 (by decide) (by decide) (fun i hi => by
          have h : Fdopen.readPtr.toNat = 0x416fd8 := by decide
          change (Fdopen.readPtr.toNat + i) / 4096 = 0x416fc0 / 4096
          rw [h]; omega)
      · exact files.listHead.1
      · exact files.locks.1
      · exact files.listLock.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at extra
    rcases extra with rfl | rfl | rfl
    · exact lit.mode.tableRead
    · exact lit.mode.modeRead
    · exact samePageReadable p417 (by decide) (by decide) (fun i hi => by change (0x417324 + i) / 4096 = 0x417361 / 4096; omega)

private theorem openKeep_range_cases {d : Call} {R : Ptr} (sp : d.rsp = R - 1056) {x : Range}
    (hx : x ∈ Llama2c.ReadCheckpoint.openKeep d 1112) :
    x ∈ Llama2c.ReadCheckpoint.openStaticKeep ∨ InWindow R 32712 56 (keepRange x) := by
  unfold Llama2c.ReadCheckpoint.openKeep at hx
  rcases List.mem_append.mp hx with older | inner
  · rcases List.mem_append.mp older with both | words
    · rcases List.mem_append.mp both with fixed | window
      · exact .inl fixed
      · obtain rfl := List.mem_singleton.mp window
        exact .inr ⟨1056, by decide, by change 1112 ≤ 1056 + 56; decide, sp⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp words
      have small := List.mem_range.mp hi
      exact .inr ⟨1056 + 8 * i, by omega, by dsimp only; omega, by rw [sp, BitVec.ofNat_add]; bv_omega⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp inner
    have small := List.mem_range.mp hi
    exact .inr ⟨1056 + (48 + 8 * i), by omega, by change 8 ≤ _; omega, by
      change d.rsp - BitVec.ofNat 64 (48 + 8 * i) = _
      rw [sp, BitVec.ofNat_add 1056]; bv_omega⟩

private theorem tokenizerOpenKeep_scratch {s₀ : KernelState} {d : Call} {modelPtr : Ptr} {E : HeapEnv}
    (sp : d.rsp = reg s₀ .rsp - 80)
    (wOuter : Window d.mem (reg s₀ .rsp + 8 + 968) 32712 56)
    (wCaller : Window d.mem d.rsp 1120 1112)
    (layoutCaller : Llama2c.ReadCheckpoint.StdioLayout E 0x418078 d.rsp 1120 1112)
    (argvHigh : (reg s₀ .rsp + 8 + 968).toNat ≤ (memLoad s₀.external (reg s₀ .rsp + 8 + 8) 64).toNat)
    (pathHigh : (reg s₀ .rsp + 8 + 968).toNat ≤ (reg s₀ .rsi).toNat)
    (modelForeign : ∀ r ∈ E.foreign, NumDisjoint (modelPtr, mappingLength) r) :
    ∀ x ∈ tokenizerOpenKeep s₀ d modelPtr, NumDisjoint x (d.rsp - BitVec.ofNat 64 1120, stackScratch) := by
  let S := reg s₀ .rsp
  let outerRsp := S + 8 + 968
  have dSpOuter : d.rsp = outerRsp - 1056 := by rw [sp]; dsimp [outerRsp, S]; bv_omega
  have lowOuter : 32712 ≤ outerRsp.toNat := wOuter.low
  have baseOuter : (d.rsp - BitVec.ofNat 64 1120).toNat = outerRsp.toNat - 2176 := by
    have eq : d.rsp - BitVec.ofNat 64 1120 = outerRsp - BitVec.ofNat 64 2176 := by rw [dSpOuter]; bv_omega
    rw [eq]; exact wOuter.at_ (k := 2176) (by decide)
  intro x hx
  rcases List.mem_append.mp hx with front | mod
  · rcases List.mem_append.mp front with ok | fk
    · exact Llama2c.ReadCheckpoint.openKeepScratch wCaller layoutCaller.stackBase ok
    · unfold NumDisjoint stackScratch
      dsimp only
      rw [baseOuter]
      simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at fk
      rcases fk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have atBase : (reg s₀ .rsp + 8).toNat = outerRsp.toNat - 968 := by
          rw [show reg s₀ .rsp + 8 = outerRsp - BitVec.ofNat 64 968 by dsimp [outerRsp, S]; bv_omega]
          exact wOuter.at_ (k := 968) (by decide)
        exact .inr (by dsimp only; rw [atBase]; omega)
      · have atHi : (reg s₀ .rsp + 8 + 912).toNat = outerRsp.toNat - 56 := by
          rw [show reg s₀ .rsp + 8 + 912 = outerRsp - BitVec.ofNat 64 56 by dsimp [outerRsp, S]; bv_omega]
          exact wOuter.at_ (k := 56) (by decide)
        exact .inr (by dsimp only; rw [atHi]; omega)
      · have ah : outerRsp.toNat ≤ (memLoad s₀.external (reg s₀ .rsp + 8 + 8) 64).toNat := argvHigh
        exact .inr (by dsimp only; omega)
      · have fl := layoutCaller.stackBase
        have dAt : d.rsp.toNat = outerRsp.toNat - 1056 := dSpOuter ▸ wOuter.at_ (k := 1056) (by decide)
        exact .inl (Nat.le_trans (by decide : (Llama2c.Main.Mode.Test.generate.literal).toNat + 9 ≤ 0x419000) (by omega))
      · have fl := layoutCaller.stackBase
        have dAt : d.rsp.toNat = outerRsp.toNat - 1056 := dSpOuter ▸ wOuter.at_ (k := 1056) (by decide)
        exact .inl (Nat.le_trans (by decide : (Llama2c.Main.Mode.Test.chat.literal).toNat + 5 ≤ 0x419000) (by omega))
      · have atS1 : (reg s₀ .rsp + 8 - 1729).toNat = outerRsp.toNat - 2697 := by
          rw [show reg s₀ .rsp + 8 - 1729 = outerRsp - BitVec.ofNat 64 2697 by dsimp [outerRsp, S]; bv_omega]
          exact wOuter.at_ (k := 2697) (by decide)
        exact .inl (by dsimp only; rw [atS1]; omega)
      · have atS2 : (reg s₀ .rsp + 8 - 1217).toNat = outerRsp.toNat - 2185 := by
          rw [show reg s₀ .rsp + 8 - 1217 = outerRsp - BitVec.ofNat 64 2185 by dsimp [outerRsp, S]; bv_omega]
          exact wOuter.at_ (k := 2185) (by decide)
        exact .inl (by dsimp only; rw [atS2]; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mod
    rcases mod with rfl | rfl
    · have sf : FileHeap.Foreign E (d.rsp - BitVec.ofNat 64 1120) stackScratch :=
        wCaller.foreignAt layoutCaller.stackForeign (k := 1120) (by decide) (by decide)
      obtain ⟨area, memArea, lo, hi⟩ := sf
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ (modelForeign area memArea)
    · change outerRsp.toNat ≤ (reg s₀ .rsi).toNat at pathHigh
      unfold NumDisjoint stackScratch; dsimp only; rw [baseOuter]
      exact .inr (by omega)

private theorem nestedHeapAt {d : Call} {E H tp keep newKeep depth} {outerRsp : Ptr}
    (sp : d.rsp = outerRsp - 1056) (layout : Llama2c.ReadCheckpoint.StdioLayout E tp outerRsp 32712 56)
    (here : HeapHere E H tp keep d.mem outerRsp 32712 56) (fit : 1056 + depth ≤ 32712)
    (ranges : ∀ x ∈ newKeep, x ∈ keep ∨ InWindow outerRsp 32712 56 (keepRange x))
    {live : Range} (owned : live ∈ H.allocs) :
    Llama2c.ReadCheckpoint.StdioLayout E tp d.rsp depth 1112 ∧ HeapHere E H tp newKeep d.mem d.rsp depth 1112 := by
  let outer : Call := ⟨(Vector.replicate Reg.count (⟨64, 0⟩ : Value)).set 4 (⟨64, outerRsp⟩ : Value), d.mem⟩
  have hRsp : outer.rsp = outerRsp := by
    change ((Vector.replicate Reg.count (⟨64, 0⟩ : Value)).set 4 (⟨64, outerRsp⟩ : Value))[4].get 64 = outerRsp
    rw [Vector.getElem_set_self]; rfl
  exact Build.mainNestedHeap (outer := outer) (hRsp.symm ▸ sp) (hRsp.symm ▸ layout)
    (hRsp.symm ▸ here) fit (hRsp.symm ▸ ranges) owned

set_option maxHeartbeats 4000000 in
/-- **Gap-free `fopen` readiness** for the canonical `tokenizerOpenContext`:
    proves `OpenContextShape`, return guard `0x404402`, and `Fopen.TimerReady`
    directly from `TokenizerSlot`, `OpenEntryFacts`, and `Build.AtScores`. -/
theorem openReadyAt
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J : HeapState} {y : State image} {v w : Regs}
    {k : KernelData} {tables : Tables}
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078) :
    let a := tokenizerOpenContext l (atPrefix l entry) J ⟨w, y.machine.external⟩
      (modelBase y.machine.external (reg (atPrefix l entry) .rsp + 8))
    OpenContextShape l entry J y v w a ∧
      a.caller.ret = 0x404402 ∧ Fopen.TimerReady a := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let outerRsp := S + 8 + 968
  let d : Call := ⟨w, y.machine.external⟩
  let modelPtr := modelBase y.machine.external base
  let a := tokenizerOpenContext l s₀ J d modelPtr
  have outerEq : (mainCaller s₀).rsp = outerRsp := mainCaller_rsp s₀
  have v4 : Llama2c.word v 4 = outerRsp - 1048 := outerEq ▸ regs.stack
  have v5 : Llama2c.word v 5 = S + 8 + 368 := by
    have := regs.object
    rw [outerEq] at this
    dsimp [outerRsp] at this
    rw [this]; bv_omega
  have dSp : d.rsp = S - 80 := by
    change Llama2c.word w 4 = _
    rw [e.args.stack]
    change Llama2c.word v 4 - 8 = _
    rw [v4]; dsimp [outerRsp]; bv_omega
  have dSpOuter : d.rsp = outerRsp - 1056 := by rw [dSp]; dsimp [outerRsp]; bv_omega
  have wFs : Llama2c.word w 53 = 0x418078 :=
    (congrArg (Value.get 64) (e.args.saved.get 53 (by decide) (by decide))).trans regs.fs
  have wDf : w[22].get 1 = 0 :=
    (congrArg (Value.get 1) (e.args.saved.get 22 (by decide) (by decide))).trans regs.df
  have own : ∃ n, (transformerField y.machine.external (base + 80) 9, n) ∈ J.allocs :=
    (e.frame.built.owns 9 (by decide)).resolve_left e.frame.built.classifier
  obtain ⟨nCls, owned⟩ := own
  have init : J.ctx.initDone ≠ 0 := Llama2c.Calls.initOfAlloc e.frame.heap.inv owned
  have fr : KeptBytes k y.machine.external (Build.BytePieces.openRanges v) :=
    e.store ▸ Build.BytePieces.openFrame v k
  have frSymm : KeptBytes y.machine.external k (Build.BytePieces.openRanges v) := keptBytesSymm fr
  have wY : Window y.machine.external outerRsp 32712 56 := e.frame.heap.window
  have wK : Window k outerRsp 32712 56 := wY.of_space frSymm.space
  have openInOuter : ∀ x ∈ Build.BytePieces.openRanges v, InWindow outerRsp 32712 56 x :=
    fun x hx => outerEq ▸ Build.mainOpenWrites regs (by decide) hx
  have hK : HeapHere (heapEnv l) J 0x418078 (frameKeep s₀) k outerRsp 32712 56 :=
    e.frame.heap.keptSafe init frSymm (fun x hx => e.frame.heap.windowSafe (openInOuter x hx))
  have wr : Writable image.code k (Build.slot v) 8 :=
    (Build.mainScoresRoom (outerEq.symm ▸ hK) regs (by decide)).2
  have pc : d.ret = 0x404402 := by
    have g := Build.openGuard e.args wr
    change memLoad y.machine.external (Llama2c.word w 4) 64 = 0x404402
    rw [e.store]; exact g
  -- Build HeapHere on y.machine.external with tokenizerOpenKeep at outerRsp first, then rebase to d.rsp
  have modelMap := e.frame.built.mapping
  have modelOff : ∀ r ∈ (heapEnv l).foreign, NumDisjoint (modelPtr, mappingLength) r := modelMap.2.2.1
  have heapFullOuter : HeapHere (heapEnv l) J 0x418078
      (Llama2c.ReadCheckpoint.openStaticKeep ++ frameKeep s₀ ++ [(modelPtr, mappingLength), (reg s₀ .rsi, 8)])
      y.machine.external outerRsp 32712 56 := by
    have tidReadK : Readable k 0x4180a8 4 := frSymm.readable e.frame.shutdown.tid
    have offForeign {r : Range} (f : FileHeap.Foreign (heapEnv l) r.1 r.2) :
        NumDisjoint (modelPtr, mappingLength) r := by
      obtain ⟨area, memArea, lo, hi⟩ := f
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ (modelOff area memArea)
    have ctxF : FileHeap.Foreign (heapEnv l) ctxAddr ctxSize :=
      ⟨_, e.frame.layout.dataSeg, by decide, by decide⟩
    have errF : FileHeap.Foreign (heapEnv l) (errnoAddr 0x418078) 4 :=
      ⟨_, e.frame.layout.dataSeg, by decide, by decide⟩
    refine { e.frame.heap with keepOff := ?_, keepMapped := ?_ }
    · intro x hx
      rcases List.mem_append.mp hx with front | mod
      · rcases List.mem_append.mp front with st | fk
        · exact openStaticOff e.frame.heap.inv e.frame.layout.rodata e.frame.layout.dataSeg st
        · exact e.frame.heap.keepOff x fk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mod
        rcases mod with rfl | rfl
        · exact ⟨modelMap.2.2.2.1, offForeign ctxF, offForeign errF⟩
        · refine ⟨fun r hr => e.files.path.2.2.2.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)),
            e.files.path.2.2.2.2.2.2 _ List.mem_cons_self, .inr ?_⟩
          have hfl : 0x419000 ≤ outerRsp.toNat - 32712 := e.frame.layout.stackBase
          have hlo : 32712 ≤ outerRsp.toNat := wY.low
          have hge : outerRsp.toNat ≤ (reg s₀ .rsi).toNat := e.files.path.2.2.2.2.1
          have herr : (errnoAddr 0x418078).toNat + 4 ≤ 0x419000 := by unfold errnoAddr; decide
          change (errnoAddr 0x418078).toNat + 4 ≤ (reg s₀ .rsi).toNat
          omega
    · intro x hx
      rcases List.mem_append.mp hx with front | mod
      · rcases List.mem_append.mp front with st | fk
        · exact fr.readable (openStaticReadable e.files.streams tidReadK st)
        · exact e.frame.heap.keepMapped x fk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mod
        rcases mod with rfl | rfl
        · exact modelMap.2.2.2.2
        · exact fr.readable e.files.path.1
  have rangesIncl : ∀ x ∈ tokenizerOpenKeep s₀ d modelPtr,
      x ∈ (Llama2c.ReadCheckpoint.openStaticKeep ++ frameKeep s₀ ++ [(modelPtr, mappingLength), (reg s₀ .rsi, 8)]) ∨
        InWindow outerRsp 32712 56 (keepRange x) := by
    intro x hx
    rcases List.mem_append.mp hx with front | mod
    · rcases List.mem_append.mp front with ok | fk
      · rcases openKeep_range_cases dSpOuter ok with st | win
        · exact .inl (List.mem_append_left _ (List.mem_append_left _ st))
        · exact .inr win
      · exact .inl (List.mem_append_left _ (List.mem_append_right _ fk))
    · exact .inl (List.mem_append_right _ mod)
  obtain ⟨geo, heapCaller⟩ := nestedHeapAt (d := d) (depth := 1120) dSpOuter e.frame.layout heapFullOuter
    (by decide) rangesIncl owned
  have readableRet := heapCaller.window.readAt (k := 0) (n := 8) (by decide) (by decide)
  have ret : d.Returnable := ⟨by simpa using readableRet, pc ▸ (by decide)⟩
  have dAlign : d.rsp.toNat % 16 = 8 := by
    have addr : d.rsp.toNat = outerRsp.toNat - 1056 := dSpOuter ▸ wY.at_ (k := 1056) (by decide)
    have al : outerRsp.toNat % 16 = 8 := slot.abi
    have lo : 32712 ≤ outerRsp.toNat := wY.low
    omega
  have childAlign : Nat.mod (d.rsp - BitVec.ofNat 64 96).toNat 16 = 8 := by
    rw [BitVec.toNat_sub]
    apply (Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)).trans
    change HMod.hMod (18446744073709551520 + d.rsp.toNat) 16 = 8
    rw [Nat.add_mod, show HMod.hMod (18446744073709551520 : Nat) 16 = 0 by decide,
      show HMod.hMod d.rsp.toNat 16 = 8 from dAlign]
  -- Literals and static stdio globals transported across openFrame v k
  have loadLow (p : Ptr) (bits : Nat) (hi : p.toNat + bits / 8 ≤ dataBase + dataLen) :
      memLoad y.machine.external p bits = memLoad k p bits := by
    have out := e.frame.layout.dataOut hi
    exact fr.load out.1 (fun _ hx => wK.outApart out (openInOuter _ hx))
  have litK : Llama2c.ReadCheckpoint.OpenLiterals k :=
    Llama2c.ReadCheckpoint.OpenLiterals.of_rodata e.files.streams.rodata e.files.streams.gotFdopen
  have litY : Llama2c.ReadCheckpoint.OpenLiterals y.machine.external :=
    ⟨⟨fr.readable litK.mode.tableRead, (loadLow _ _ (by decide)).trans litK.mode.tableHead,
      fr.readable litK.mode.modeRead, (loadLow _ _ (by decide)).trans litK.mode.readMode,
      (loadLow _ _ (by decide)).trans litK.mode.binary, (loadLow _ _ (by decide)).trans litK.mode.nul⟩,
      (loadLow _ _ (by decide)).trans litK.reader⟩
  have tokLimit : TokDataLimit y.machine.external :=
    fun proc lim h1 h2 => e.frame.kernel.dataLimit.soft h1 h2
  have fileRoom : DataRoom y.machine.external J (Budget.need allocationBytes) :=
    e.account.room (by decide) tokLimit (by decide)
  have keptStatic {x : Range} (hx : x ∈ Llama2c.ReadCheckpoint.openStaticKeep) : x ∈ a.keep :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hx))))
  have keptGlobals {x : Range} (hx : x ∈ fdopenGlobals) : x ∈ a.keep :=
    keptStatic (List.mem_append_left _ (List.mem_append_right _ hx))
  have modeEq : OpenEntry.mode d = Llama2c.ReadCheckpoint.readMode := e.args.mode
  have hCaller : FopenCaller a 1120 1112 := by
    refine ⟨heapCaller.window, Nat.le_refl _, by decide, heapCaller, geo.codeEq, wFs, geo.errnoOut,
      geo.stackForeign, modeEq ▸ litY.mode, geo.dataOut (by decide),
      modeEq ▸ geo.dataOut (by decide : Llama2c.ReadCheckpoint.readMode.toNat + 10 ≤ dataBase + dataLen),
      ?_, ?_, childAlign, fileRoom,
      tokenizerOpenKeep_scratch dSp wY heapCaller.window geo slot.argvHigh e.files.path.2.2.2.2.1 modelOff⟩
    · intro i hi
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), rfl⟩
    · intro i hi
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
  have hStatics : FopenStatics a 1120 1112 := by
    have lim : ∀ x ∈ fdopenGlobals, x.1.toNat + x.2 ≤ dataBase + dataLen := by decide +kernel
    refine ⟨geo.instructions, fun x hx => geo.dataOut (lim x hx), keptStatic (by decide), ?_,
      fun x hx => keptGlobals hx, dataForeign geo.data (by decide) (by decide),
      fr.writable e.files.streams.listHead.2,
      (loadLow 0x417361 8 (by decide)).trans e.files.streams.threads.2,
      litY.reader,
      (loadLow 0x4177c0 64 (by decide)).trans e.files.streams.noFiles,
      (loadLow 0x417363 8 (by decide)).trans e.files.streams.locks.2,
      (loadLow 0x4177b8 32 (by decide)).trans e.files.streams.listLock.2⟩
    exact modeEq ▸ keptStatic (by decide : (Llama2c.ReadCheckpoint.readMode, 10) ∈ Llama2c.ReadCheckpoint.openStaticKeep)
  -- KernelRoom for Fopen.input d: all openRanges and requestSpills end at or below outerRsp,
  -- while e.files.path gives outerRsp.toNat ≤ (reg s₀ .rsi).toNat (zero +56 gap!).
  have pathRes : Nonempty (OpenEntry.KernelRoom (Fopen.input d) (Llama2c.word w 7) true) := by
    obtain ⟨rm⟩ := e.files.openRoom
    have pathReg : Llama2c.word w 7 = reg s₀ .rsi :=
      e.args.path.trans (regs.path.trans (by simp only [entryCall, Llama2c.word, argsOf_get]; rfl))
    rw [pathReg]
    have frAll := fr.trans (StackWords.save_kept d (OpenEntry.requestSpills d) d.mem)
    apply Llama2c.ReadCheckpoint.kernelRoomKept rm frAll
    intro x hx
    have lowK : 32712 ≤ outerRsp.toNat := wK.low
    have highK : outerRsp.toNat + 56 ≤ Memory.userLimit := wK.high
    have bound : x.1.toNat + x.2 ≤ outerRsp.toNat := by
      rcases List.mem_append.mp hx with openW | spillW
      · rcases Build.mainOpenRanges openW with ⟨o, n, fit, rfl⟩ | rfl
        · have atObj : (Llama2c.word v 5 + BitVec.ofNat 64 o).toNat = outerRsp.toNat - 600 + o := by
            have eq : (600 - o) + o = 600 := by omega
            have val := congrArg (BitVec.ofNat 64) eq
            rw [BitVec.ofNat_add] at val
            have addr : Llama2c.word v 5 + BitVec.ofNat 64 o = outerRsp - BitVec.ofNat 64 (600 - o) := by
              rw [v5]; dsimp [outerRsp]; bv_omega
            rw [addr, wK.at_ (k := 600 - o) (by omega)]; omega
          dsimp only; omega
        · have atSl : (Build.slot v).toNat = outerRsp.toNat - 1056 := by
            have eq : Build.slot v = outerRsp - BitVec.ofNat 64 1056 := by
              change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
            rw [eq]; exact wK.at_ (k := 1056) (by decide)
          dsimp only; omega
      · obtain ⟨⟨i, _⟩, _, rfl⟩ := List.mem_map.mp spillW
        have hi : i.val < 15 := i.isLt
        have atSp : (d.rsp - BitVec.ofNat 64 (8 * i.val)).toNat = outerRsp.toNat - (1056 + 8 * i.val) := by
          have eq : d.rsp - BitVec.ofNat 64 (8 * i.val) = outerRsp - BitVec.ofNat 64 (1056 + 8 * i.val) := by
            rw [dSpOuter, BitVec.ofNat_add]; bv_omega
          rw [eq]; exact wK.at_ (k := 1056 + 8 * i.val) (by omega)
        change (d.rsp - BitVec.ofNat 64 (8 * i.val)).toNat + 8 ≤ outerRsp.toNat
        omega
    have pathGe : outerRsp.toNat ≤ (reg s₀ .rsi).toNat := e.files.path.2.2.2.2.1
    exact wK.injective.apart (Nat.le_trans rm.path.low (by decide)) (Nat.le_trans bound (by omega))
      (.inr (Nat.le_trans bound pathGe))
  have shape : OpenContextShape l entry J y v w a :=
    ⟨rfl, dSp, v5, wFs, rfl, rfl, rfl, rfl, rfl, rfl,
     fun r hr => keptStatic (List.mem_append_left _ (List.mem_append_left _ hr)),
     by
       apply List.mem_append_left
       apply List.mem_append_left
       apply List.mem_append_left
       apply List.mem_append_left
       apply List.mem_append_right
       exact List.mem_singleton.mpr (congrArg (fun p => (p, 1112)) dSp.symm),
     fun r hr => List.mem_append_left _ (List.mem_append_right _ hr),
     List.mem_append_right _ List.mem_cons_self,
     List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
     slot.argvHigh, slot.top⟩
  refine ⟨shape, pc, hCaller.timerReady hStatics rfl ret wDf pathRes ?_⟩
  intro k' v' sameFS req room
  have fs : k'.fileSystem = l.initial.external.fileSystem :=
    sameFS.trans e.frame.kernel.fileSystem
  exact tokenizerFopenLookup req room fs

/-- **Gap-free `fopen` readiness.** Constructs `a : Fopen.Context` from
    `TokenizerSlot`, `OpenEntryFacts`, and `Build.AtScores` with zero
    gaps, proving both `OpenContextShape` and `Fopen.TimerReady a`. -/
theorem openReady
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J : HeapState} {y : State image} {v w : Regs}
    {k : KernelData} {tables : Tables}
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078) :
    ∃ a : Fopen.Context, OpenContextShape l entry J y v w a ∧
      a.caller.ret = 0x404402 ∧ Fopen.TimerReady a :=
  ⟨_, openReadyAt slot e regs⟩

/-! ###Pipe, descriptor, file-offset, and memory transport helpers -/

private theorem ftCompare (a b : FileTableId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFileTableId.ord]

local instance : Std.TransCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_swap := by intros; simp only [ftCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [ftCompare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.LawfulEqCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_of_compare := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg FileTableId.mk ((Std.compare_eq_iff_eq).mp ((ftCompare _ _).symm.trans h))

private theorem timersSame {a b : KernelData} (h : TimersExpired a b) :
    SameMem a b ∧ (Musl.CallsReady a → Musl.CallsReady b) ∧ b.currentProcess? = a.currentProcess? := by
  refine ⟨⟨h.memory.1, h.memory.2.1, (expiredFileFrame h).1⟩,
    fun r => Musl.CallsReady.expiryKeeps.along h r, ?_⟩
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem timerReplySame {a : Fopen.Context} {tid ev raw m}
    (r : Fopen.TimerReply a tid ev raw m) :
    SameMem (Fopen.input a.caller) m ∧
      (Musl.CallsReady (Fopen.input a.caller) → Musl.CallsReady m) ∧
      m.currentProcess? = (Fopen.input a.caller).currentProcess? := by
  obtain ⟨start, expired, before⟩ := r.before
  obtain ⟨k, ret, after_⟩ := r.result
  have s0 := timersSame expired
  have s1 := phaseSame before (before.current.symm.trans r.current)
  have s2 := returnedSame ret
  have s3 := phaseSame after_ ((Fopen.memory ret).1.trans r.current)
  exact ⟨((s0.1.trans s1.1).trans s2.1).trans s3.1,
    fun h => s3.2.1 (s2.2.1 (s1.2.1 (s0.2.1 h))),
    s3.2.2.trans (s2.2.2.trans (s1.2.2.trans s0.2.2))⟩

private theorem closeCurrent {tid token ev m k} (close : Fopen.TimerClosed tid token ev m k) :
    ev.1.external.current = some tid := by
  obtain ⟨ans, call, _, record, ok, _⟩ := close.completed
  rw [← ok.1]
  cases cur : ev.1.external.current with
  | none => simp [Ladder.completedSyscall, cur] at record
  | some t =>
    simp only [Ladder.completedSyscall, cur, Option.bind_eq_bind, Option.bind_some] at record
    obtain ⟨task, _, record⟩ := Option.bind_eq_some_iff.mp record
    repeat' (split at record <;> try contradiction)
    all_goals exact congrArg (fun c : Ladder.Syscall => some c.tid) (Option.some.inj record)

private theorem closeOutcomeSame {k dst : KernelData} {args : RawArguments}
    (out : CloseOutcome k args 0 dst) (ready : Musl.CallsReady k) :
    SameMem k dst ∧ Musl.CallsReady dst ∧ dst.currentProcess? = k.currentProcess? := by
  have nk := ready.kvm
  have kept := out.kept nk
  have res := close_outcome_resources nk out
  have lookup : dst.task? = k.task? := by funext id; unfold KernelData.task?; rw [kept.2.1]
  have space : dst.currentSpace? = k.currentSpace? := by
    simp only [KernelData.currentSpace?, KernelData.currentTask?, KernelData.space?, kept.1, lookup, kept.2.2.1]
  have nkDst : NoKvm dst := by
    cases out with
    | closed => exact (closeKernel_releaseKept nk _ _ _).noKvm
  have curTask : dst.currentTask? = k.currentTask? := by
    unfold KernelData.currentTask?; rw [kept.1, lookup]
  have proc : dst.currentProcess? = k.currentProcess? := by
    simp only [KernelData.currentProcess?, curTask, KernelData.process?, res.1]
  have quiet : CurrentQuiet dst := by
    intro task htask
    rw [curTask] at htask
    obtain ⟨tq, nr⟩ := ready.quiet task htask
    exact ⟨tq, nr.of_tasks kept.2.1⟩
  have noH : Musl.NoSignalHandlers dst := fun t a h =>
    ready.noHandler t a ((HandlerAt.congr (by rw [lookup]) res.1).mp h)
  exact ⟨⟨space, kept.2.2.2, res.2.1⟩, ⟨quiet, nkDst, noH⟩, proc⟩

private theorem timerClosedSame {tid token ev m final_}
    (close : Fopen.TimerClosed tid token ev m final_) (ready : Musl.CallsReady m) :
    SameMem m final_ ∧ Musl.CallsReady final_ ∧ final_.currentProcess? = m.currentProcess? := by
  obtain ⟨start, expired, before⟩ := close.before
  obtain ⟨args, k, _, eff, after_⟩ := close.effect
  have cur := closeCurrent close
  have s0 := timersSame expired
  have s1 := phaseSame before (before.current.symm.trans cur)
  have rEv := s1.2.1 (s0.2.1 ready)
  have s2 := closeOutcomeSame eff rEv
  have curK : k.current = some tid := (eff.kept rEv.kvm).1.trans cur
  have s3 := phaseSame after_ curK
  exact ⟨((s0.1.trans s1.1).trans s2.1).trans s3.1, s3.2.1 s2.2.1,
    s3.2.2.trans (s2.2.2.trans (s1.2.2.trans s0.2.2))⟩

private theorem pipeFrameTimers {l : Launch} {s : KernelState} {a b : KernelData}
    (hist : TimersExpired a b) (before : PipeFrame l {s with external := a}) :
    PipeFrame l {s with external := b} := by
  induction hist with
  | refl => exact before
  | expire time found kind armed rest ih => exact ih (pipeFrameAfterExpiry _ time before found kind)

private theorem pipeFramePhase {l : Launch} {s : KernelState} {a b : KernelData}
    (step : PhaseChanged a b l.tid) (cur : a.current = some l.tid)
    (before : PipeFrame l {s with external := a}) :
    PipeFrame l {s with external := b} :=
  heapPipeAtPhase (entry := {s with external := a}) (now := {s with external := b})
    cur before (KernelKept.of_phase step cur)

private theorem pipeFrameInstall {l : Launch} {s : KernelState} {k : KernelData}
    {task : Task} {id : FileId}
    (cur : k.current = some l.tid) (ht : k.currentTask? = some task)
    (before : PipeFrame l {s with external := k}) :
    PipeFrame l {s with external := k.installOpenFile task.fileTable 4 (OpenLookup.releaseFile id) false} := by
  let dst := k.installOpenFile task.fileTable 4 (OpenLookup.releaseFile id) false
  have taskFound : k.task? l.tid = some task := by
    simpa [KernelData.currentTask?, cur] using ht
  have tabLookup (fd : Nat) (ne : fd ≠ 4) :
      descriptionId? {s with external := dst} l.tid fd = descriptionId? {s with external := k} l.tid fd := by
    unfold descriptionId? KernelData.fileTable?
    have htask : dst.task? l.tid = some task := taskFound
    simp only [htask, taskFound, Bind.bind, Option.bind, Std.TreeMap.get?_eq_getElem?]
    change ((k.fileTables.modify task.fileTable (fun tbl => tbl.insert 4 ⟨k.freshOpenFile, false⟩))[task.fileTable]?).bind _ =
      (k.fileTables[task.fileTable]?).bind _
    rw [Std.TreeMap.getElem?_modify_self]
    cases htbl : k.fileTables[task.fileTable]? with
    | none => rfl
    | some tbl =>
      simp only [Option.map_some, Option.bind_some, FileTable.insert, Option.pure_def]
      change ((tbl.descriptors.insert 4 ⟨k.freshOpenFile, false⟩)[fd]?).bind _ = _
      rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i heq; exact absurd (by simpa using heq) (Ne.symm ne)
      · rfl
  have descFile (fd : Nat) (ne : fd ≠ 4) {f : OpenFile}
      (old : descriptorFile? {s with external := k} l.tid fd = some f) :
      descriptorFile? {s with external := dst} l.tid fd = some f := by
    have idEq := tabLookup fd ne
    have unfoldK : descriptorFile? {s with external := k} l.tid fd =
        (descriptionId? {s with external := k} l.tid fd).bind (fun fid => k.openFiles.openFiles[fid]?) := by
      unfold descriptorFile? descriptionId?
      simp only [Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
      cases k.task? l.tid <;> simp
      rename_i t; cases k.fileTables[t.fileTable]? <;> simp
      rename_i tbl; cases tbl.descriptors[fd]? <;> simp
    have unfoldD : descriptorFile? {s with external := dst} l.tid fd =
        (descriptionId? {s with external := dst} l.tid fd).bind (fun fid => dst.openFiles.openFiles[fid]?) := by
      unfold descriptorFile? descriptionId?
      simp only [Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
      cases dst.task? l.tid <;> simp
      rename_i t; cases dst.fileTables[t.fileTable]? <;> simp
      rename_i tbl; cases tbl.descriptors[fd]? <;> simp
    rw [unfoldK] at old
    obtain ⟨fid, hfid, hfile⟩ := Option.bind_eq_some_iff.mp old
    rw [unfoldD, idEq, hfid, Option.bind_some]
    change (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile id))[fid]? = some f
    have freshNe : k.freshOpenFile ≠ fid := by
      rintro rfl
      have hnone := OpenLookup.freshDescription (k := k)
      rw [Std.TreeMap.get?_eq_getElem?] at hnone
      rw [hnone] at hfile; contradiction
    rw [Std.TreeMap.getElem?_insert]
    simp [freshNe, hfile]
  have pipePred (p : PipeId) (access : OpenFile → Bool) :
      dst.openFiles.openFiles.toList.any (fun (_, f) =>
        match f.target.testPipe with | .is pipe => pipe == p && access f | .isNot | .unknown => false) =
      k.openFiles.openFiles.toList.any (fun (_, f) =>
        match f.target.testPipe with | .is pipe => pipe == p && access f | .isNot | .unknown => false) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨⟨key, g⟩, mem, yes⟩
      have hit : (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile id))[key]? = some g :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      rw [Std.TreeMap.getElem?_insert] at hit
      split at hit
      · cases hit; simp [OpenTarget.testPipe] at yes
      · exact ⟨(key, g), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit, yes⟩
    · rintro ⟨⟨key, f⟩, mem, yes⟩
      have hit : k.openFiles.openFiles[key]? = some f := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      have ne : k.freshOpenFile ≠ key := by
        rintro rfl
        have hnone := OpenLookup.freshDescription (k := k)
        rw [Std.TreeMap.get?_eq_getElem?] at hnone
        rw [hnone] at hit; contradiction
      have hit' : (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile id))[key]? = some f := by
        rw [Std.TreeMap.getElem?_insert]; simp [ne, hit]
      exact ⟨(key, f), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit', yes⟩
  refine ⟨descFile 0 (by decide) before.stdin, descFile 1 (by decide) before.stdout,
    descFile 2 (by decide) before.stderr, ?_, before.source, ?_, before.sink, ?_⟩
  · intro fd hfd
    have ne : fd ≠ 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl <;> decide
    exact (tabLookup fd ne).trans (before.identities fd hfd)
  · exact (pipePred l.ports.source (fun f => decide f.Writable)).trans before.closed
  · exact (congrArg (· || _) (pipePred l.ports.sink (fun f => decide f.Readable))).trans before.reader

private theorem pipeFrameTimerReply {l : Launch} {a : Fopen.Context} {s : KernelState} {ev raw m}
    (tok : a.token = true)
    (r : Fopen.TimerReply a l.tid ev raw m)
    (before : PipeFrame l {s with external := a.caller.mem}) :
    PipeFrame l {s with external := m} := by
  obtain ⟨b, eqIn⟩ := (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
  have pfIn : PipeFrame l {s with external := Fopen.input a.caller} :=
    pipeFrameBacking before (by
      have eq' : Fopen.input a.caller = {a.caller.mem with backing := b} := eqIn
      have hb : (Fopen.input a.caller).backing = b := congrArg KernelData.backing eq'
      rw [hb]; exact eq')
  obtain ⟨start, expired, ph1⟩ := r.before
  obtain ⟨k, ret, ph2⟩ := r.result
  have pf1 := pipeFramePhase ph1 (ph1.current.symm.trans r.current) (pipeFrameTimers expired pfIn)
  have pf2 : PipeFrame l {s with external := k} := by
    rw [tok] at ret
    rcases ret with ⟨_, _, rfl⟩ | ⟨_, _, _, task, ht, rfl⟩
    · exact pf1
    · exact pipeFrameInstall r.current ht pf1
  exact pipeFramePhase ph2 ((Fopen.memory ret).1.trans r.current) pf2

private theorem pipeFrameHeap {l : Launch} {s : KernelState} {c : HeapCall} {o H' depth req}
    (cur : c.call.mem.current = some l.tid)
    (post : HeapPost c o H' depth req)
    (before : PipeFrame l {s with external := c.call.mem}) :
    PipeFrame l {s with external := o.store} :=
  heapPipeAtPhase (entry := {s with external := c.call.mem}) (now := {s with external := o.store})
    cur before post.frame.kernel

private theorem closeKernel_fileTables (k : KernelData) (task : Task) (fd : Nat) (id : OpenFileId)
    (noKvm : NoKvm k) :
    (closeKernel k task fd id).fileTables = (k.modifyFileTable task.fileTable (·.erase fd)).fileTables := by
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have safe : NoKvm closed := ⟨noKvm.files, noKvm.vms⟩
  change (if closed.openFileHeld id then closed else releasedFileResources closed id).fileTables = closed.fileTables
  split
  · rfl
  · simp only [releasedFileResources, releaseDriver_noKvm safe id]
    repeat' split
    all_goals rfl

private theorem pipeFrameClose {l : Launch} {s : KernelState} {k dst : KernelData}
    {args : RawArguments} {inode : FileId}
    (cur : k.current = some l.tid) (arg : args.arg1 = Fopen.fd true) (nk : NoKvm k)
    (live : DescriptorIs k 4 (.file inode)) (out : CloseOutcome k args 0 dst)
    (before : PipeFrame l {s with external := k}) :
    PipeFrame l {s with external := dst} := by
  have fd4 : (args.arg1.setWidth 32).toNat = 4 := by rw [arg]; decide
  have desc := Llama2c.Main.Cleanup.Close.descriptions nk (fd4 ▸ live) out
  have kept := out.kept nk
  have taskEq : dst.task? l.tid = k.task? l.tid := by unfold KernelData.task?; rw [kept.2.1]
  have tabEq : ∀ fd ≠ 4, descriptionId? {s with external := dst} l.tid fd =
      descriptionId? {s with external := k} l.tid fd := by
    intro fd ne
    cases out with
    | @closed task table entry hcur htab _ _ _ =>
      have tf : k.task? l.tid = some task := by simpa [KernelData.currentTask?, cur] using hcur
      have tables : (closeKernel k task (args.arg1.setWidth 32).toNat entry.openFileId).fileTables =
          (k.modifyFileTable task.fileTable (·.erase 4)).fileTables := by
        rw [fd4]
        exact closeKernel_fileTables k task 4 entry.openFileId nk
      have orig : k.fileTables[task.fileTable]? = some table := by
        simpa [KernelData.currentFileTable?, hcur, KernelData.fileTable?] using htab
      unfold descriptionId?
      simp only [taskEq, tf, Bind.bind, Option.bind, KernelData.fileTable?,
        Std.TreeMap.get?_eq_getElem?, tables]
      change ((k.fileTables.modify task.fileTable (·.erase 4))[task.fileTable]?).bind _ =
        (k.fileTables[task.fileTable]?).bind _
      rw [Std.TreeMap.getElem?_modify_self, orig]
      simp only [Option.map_some, Option.bind_some, FileTable.erase]
      change ((table.descriptors.erase 4)[fd]?).bind _ = _
      rw [Std.TreeMap.getElem?_erase]
      split
      · rename_i heq; exact absurd (by simpa using heq) (Ne.symm ne)
      · rfl
  have descFile (fd : Nat) (ne : fd ≠ 4) (p : PipeId) (flags : BitVec 32)
      (old : descriptorFile? {s with external := k} l.tid fd = some (Llama2c.pipeFile p flags)) :
      descriptorFile? {s with external := dst} l.tid fd = some (Llama2c.pipeFile p flags) := by
    have unfoldK : descriptorFile? {s with external := k} l.tid fd =
        (descriptionId? {s with external := k} l.tid fd).bind (fun fid => k.openFiles.openFiles[fid]?) := by
      unfold descriptorFile? descriptionId?
      simp only [Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
      cases k.task? l.tid <;> simp
      rename_i t; cases k.fileTables[t.fileTable]? <;> simp
      rename_i tbl; cases tbl.descriptors[fd]? <;> simp
    have unfoldD : descriptorFile? {s with external := dst} l.tid fd =
        (descriptionId? {s with external := dst} l.tid fd).bind (fun fid => dst.openFiles.openFiles[fid]?) := by
      unfold descriptorFile? descriptionId?
      simp only [Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
      cases dst.task? l.tid <;> simp
      rename_i t; cases dst.fileTables[t.fileTable]? <;> simp
      rename_i tbl; cases tbl.descriptors[fd]? <;> simp
    rw [unfoldK] at old
    obtain ⟨fid, hfid, hfile⟩ := Option.bind_eq_some_iff.mp old
    rw [unfoldD, tabEq fd ne, hfid, Option.bind_some]
    exact desc.pipe fid (Llama2c.pipeFile p flags) p hfile rfl
  have pipeAt (fd : Nat) (p : PipeId) (flags : BitVec 32)
      (old : descriptorFile? {s with external := k} l.tid fd = some (Llama2c.pipeFile p flags)) :
      dst.pipe? p = k.pipe? p := by
    unfold descriptorFile? at old
    obtain ⟨t, _, old⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨tbl, _, old⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨entry, _, hfile⟩ := Option.bind_eq_some_iff.mp old
    exact desc.queue entry.openFileId (Llama2c.pipeFile p flags) p hfile rfl
  have srcQ := pipeAt 0 l.ports.source _ before.stdin
  have sinkQ := pipeAt 1 l.ports.sink _ before.stdout
  refine ⟨descFile 0 (by decide) _ _ before.stdin, descFile 1 (by decide) _ _ before.stdout,
    descFile 2 (by decide) _ _ before.stderr, ?_, ?_, ?_, ?_, ?_⟩
  · intro fd hfd
    have ne : fd ≠ 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl <;> decide
    exact (tabEq fd ne).trans (before.identities fd hfd)
  · rw [srcQ]; exact before.source
  · rw [desc.writer]; exact before.closed
  · rw [sinkQ]; exact before.sink
  · rw [desc.reader]; exact before.reader

private theorem phaseDescriptor {a b : KernelData} {tid fd target}
    (ph : PhaseChanged a b tid) (cur : a.current = some tid)
    (d : DescriptorIs a fd target) : DescriptorIs b fd target := by
  obtain ⟨tbl, ent, f, sel, atFd, found, targ⟩ := d
  have htab := Musl.Stdio.Close.phase_table ph cur
  have hof : b.openFiles = a.openFiles := by obtain ⟨_, _, _, _, _, rfl⟩ := ph; rfl
  exact ⟨tbl, ent, f, htab.trans sel, atFd, hof ▸ found, targ⟩

private theorem expiredStatic {a b : KernelData} {id : OpenFileId} {f : OpenFile}
    (hist : TimersExpired a b) (found : a.openFiles.openFiles.get? id = some f)
    (static : Mallocng.StaticTarget f.target) : b.openFiles.openFiles.get? id = some f := by
  induction hist with
  | refl => exact found
  | @expire k0 k1 timer opened st dl tm hf ht _ rest ih =>
    apply ih
    have ne : id ≠ timer := by
      rintro rfl
      obtain rfl := Option.some.inj (found.symm.trans hf)
      rcases static with ⟨_, h⟩ | ⟨_, h⟩ | h <;> (rw [h] at ht; cases ht)
    rw [expiredKernel_openFile found timer st dl tm]
    rcases static with ⟨_, h⟩ | ⟨_, h⟩ | h <;> (simp [expiredOpenTarget, ne, h]; rw [← h])

private theorem timersPipes {a b : KernelData} (h : TimersExpired a b) : b.pipes = a.pipes := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem phasePipes {a b : KernelData} {tid : Tid} (h : PhaseChanged a b tid) : b.pipes = a.pipes := by
  obtain ⟨_, _, _, _, _, eq⟩ := h; rw [eq]; rfl

private theorem pipeFrameTimerClosed {l : Launch} {s : KernelState} {ev m final_} {inode : FileId}
    (close : Fopen.TimerClosed l.tid true ev m final_) (ready : Musl.CallsReady m)
    (live : DescriptorIs m 4 (.file inode))
    (before : PipeFrame l {s with external := m}) :
    PipeFrame l {s with external := final_} ∧
      (∀ id, id ∈ [l.ports.source, l.ports.sink] →
        Llama2c.pipeBytes {s with external := final_} id = Llama2c.pipeBytes {s with external := m} id) := by
  obtain ⟨start, expired, ph1⟩ := close.before
  obtain ⟨args, k, argEq, eff, ph2⟩ := close.effect
  have cur := closeCurrent close
  have rStart := Musl.CallsReady.expiryKeeps.along expired ready
  have rEv := Musl.CallsReady.phase ph1 rStart
  have pfStart := pipeFrameTimers expired before
  have pfEv := pipeFramePhase ph1 (ph1.current.symm.trans cur) pfStart
  have liveStart : DescriptorIs start 4 (.file inode) := by
    obtain ⟨tbl, entry, file, sel, atFd, found, targ⟩ := live
    exact ⟨tbl, entry, file, (expiredSelection expired).1.trans sel, atFd,
      expiredRegular expired found targ, targ⟩
  have liveEv : DescriptorIs ev.1.external 4 (.file inode) :=
    phaseDescriptor ph1 (ph1.current.symm.trans cur) liveStart
  have pfK := pipeFrameClose cur argEq rEv.kvm liveEv eff pfEv
  have curK : k.current = some l.tid := (eff.kept rEv.kvm).1.trans cur
  have pfFin := pipeFramePhase ph2 curK pfK
  refine ⟨pfFin, fun id hid => ?_⟩
  have fd4 : (args.arg1.setWidth 32).toNat = 4 := by rw [argEq]; decide
  have desc := Llama2c.Main.Cleanup.Close.descriptions rEv.kvm (fd4 ▸ liveEv) eff
  have pipesSame : final_.pipe? id = m.pipe? id := by
    have pExp : start.pipes = m.pipes := timersPipes expired
    have p1 : ev.1.external.pipes = start.pipes := phasePipes ph1
    have p2 : final_.pipes = k.pipes := phasePipes ph2
    have pClose : k.pipe? id = ev.1.external.pipe? id := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      rcases hid with rfl | rfl
      · have h0 := pfEv.stdin
        unfold descriptorFile? at h0
        obtain ⟨t, _, h0⟩ := Option.bind_eq_some_iff.mp h0
        obtain ⟨tbl, _, h0⟩ := Option.bind_eq_some_iff.mp h0
        obtain ⟨entry, _, hf⟩ := Option.bind_eq_some_iff.mp h0
        exact desc.queue entry.openFileId _ l.ports.source hf rfl
      · have h1 := pfEv.stdout
        unfold descriptorFile? at h1
        obtain ⟨t, _, h1⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨tbl, _, h1⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨entry, _, hf⟩ := Option.bind_eq_some_iff.mp h1
        exact desc.queue entry.openFileId _ l.ports.sink hf rfl
    change final_.pipes.get? id = m.pipes.get? id
    rw [p2]
    exact pClose.trans (by unfold KernelData.pipe?; rw [p1, pExp])
  unfold Llama2c.pipeBytes
  rw [pipesSame]

private theorem descriptorAfterTimerReply {a : Fopen.Context} {tid ev raw m fd target}
    (r : Fopen.TimerReply a tid ev raw m) (static : Mallocng.StaticTarget target)
    (old : DescriptorIs a.caller.mem fd target) : DescriptorIs m fd target := by
  obtain ⟨_, eqIn⟩ := (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
  have dIn : DescriptorIs (Fopen.input a.caller) fd target := by
    change DescriptorIs (StackWords.save _ _ _) fd target
    rw [eqIn]; exact old
  obtain ⟨start, expired, ph1⟩ := r.before
  obtain ⟨k, ret, ph2⟩ := r.result
  have dStart : DescriptorIs start fd target := by
    obtain ⟨tbl, entry, f, sel, atFd, found, targ⟩ := dIn
    exact ⟨tbl, entry, f, (expiredSelection expired).1.trans sel, atFd,
      expiredStatic expired found (targ.symm ▸ static), targ⟩
  have dEv := phaseDescriptor ph1 (ph1.current.symm.trans r.current) dStart
  have dK : DescriptorIs k fd target := by
    rcases ret with ⟨_, _, rfl⟩ | ⟨_, _, keepOld, _⟩
    · exact dEv
    · exact keepOld fd target dEv
  exact phaseDescriptor ph2 ((Fopen.memory ret).1.trans r.current) dK

private theorem fileAtAfterTimerReply {a : Fopen.Context} {tid ev m}
    (tok : a.token = true) (r : Fopen.TimerReply a tid ev (Fopen.fd a.token) m)
    {tbl : FileTable} (table : a.caller.mem.currentFileTable? = some tbl) :
    File.At m a.tokenizer 0 := by
  obtain ⟨_, eqIn⟩ := (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
  have tIn : (Fopen.input a.caller).currentFileTable? = some tbl := by
    change (StackWords.save _ _ _).currentFileTable? = _; rw [eqIn]; exact table
  obtain ⟨start, expired, ph1⟩ := r.before
  obtain ⟨k, ret, ph2⟩ := r.result
  have tStart : start.currentFileTable? = some tbl := (expiredSelection expired).1.trans tIn
  have tEv : ev.1.external.currentFileTable? = some tbl :=
    (Musl.Stdio.Close.phase_table ph1 (ph1.current.symm.trans r.current)).trans tStart
  rw [tok] at ret
  have atK : File.At k a.tokenizer 0 := by
    rcases ret with ⟨err, eq, _⟩ | ⟨_, _, _, task, ht, rfl⟩
    · exact (show ¬ Musl.ErrorResult (4 : Ptr) by decide)
        (by rw [show (4 : Ptr) = Fopen.fd true by rfl, eq]; exact Musl.errorResult_result err) |>.elim
    · refine ⟨_, ⟨ev.1.external.freshOpenFile, false⟩,
        OpenLookup.installedTable ht tEv 4 a.tokenizer, ?_, ?_⟩
      · change (tbl.descriptors.insert 4 _).get? 4 = _; simp
      · change (ev.1.external.openFiles.openFiles.insert _ _).get? _ = _; simp
  exact atK.phase ph2 ((Fopen.memory ret).1.trans r.current)

private theorem requestSpills_slots (c : Call) :
    ∀ x ∈ StackWords.ranges c (OpenEntry.requestSpills c),
      ∃ k : Nat, 8 ≤ k ∧ k ≤ 112 ∧ x = (c.rsp - BitVec.ofNat 64 k, 8) := by
  intro x hx
  obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp hx
  have rangeI : 1 ≤ i.val ∧ i.val ≤ 14 := by
    simp only [OpenEntry.requestSpills, OpenEntry.widen, OpenEntry.callSpills, OpenEntry.searched,
      OpenEntry.spills, OpenEntry.pushed, OpenEntry.flagsSpills, Fmode.stores,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
      List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ⟨⟨j, _⟩, hj, hEq, _⟩ | ⟨⟨j, _⟩, hj, hEq, _⟩
    · have : i.val = j.val := by rw [← hEq]; unfold ModeSearch.deeper; simp
      rw [this]
      rcases hj with (((⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) | ⟨rfl, _⟩ <;> decide
    · have : i.val = 6 + j.val := by rw [← hEq]; unfold ModeSearch.deeper; simp
      rw [this]
      rcases hj with ((((⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) <;> decide
  exact ⟨8 * i.val, by omega, by omega, rfl⟩

private theorem callSpills_slots (c : Call) :
    ∀ x ∈ StackWords.ranges c (OpenEntry.callSpills c true),
      ∃ k : Nat, 8 ≤ k ∧ k ≤ 72 ∧ x = (c.rsp - BitVec.ofNat 64 k, 8) := by
  intro x hx
  obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp hx
  have rangeI : 1 ≤ i.val ∧ i.val ≤ 9 := by
    simp only [OpenEntry.callSpills, OpenEntry.searched, OpenEntry.spills, OpenEntry.pushed,
      ↓reduceIte, Prod.mk.injEq,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (((⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
      (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) | ⟨rfl, _⟩ <;> decide
  exact ⟨8 * i.val, by omega, by omega, rfl⟩

theorem stdioAndPristineOnY {l entry H₀ ds J y v w k tables}
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (v4 : Llama2c.word v 4 = reg (atPrefix l entry) .rsp - 72)
    (v5 : Llama2c.word v 5 = reg (atPrefix l entry) .rsp + 8 + 368) :
    Concrete.StdioInv l y.machine J ∧ Pristine l y.machine := by
  let S := reg (atPrefix l entry) .rsp
  let outerRsp := S + 8 + 968
  have fr : KeptBytes k y.machine.external (Build.BytePieces.openRanges v) :=
    e.store ▸ Build.BytePieces.openFrame v k
  have frSymm := keptBytesSymm fr
  have wY : Window y.machine.external outerRsp 32712 56 := e.frame.heap.window
  have wK : Window k outerRsp 32712 56 := wY.of_space frSymm.space
  have floor : 0x419000 ≤ outerRsp.toNat - 32712 := e.frame.layout.stackBase
  have openBound : ∀ x ∈ Build.BytePieces.openRanges v,
      outerRsp.toNat - 1056 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ outerRsp.toNat := by
    intro x hx
    have lo : 32712 ≤ outerRsp.toNat := wK.low
    rcases Build.mainOpenRanges hx with ⟨o, n, fit, rfl⟩ | rfl
    · have eq : (600 - o) + o = 600 := by omega
      have val := congrArg (BitVec.ofNat 64) eq
      rw [BitVec.ofNat_add] at val
      have addr : Llama2c.word v 5 + BitVec.ofNat 64 o = outerRsp - BitVec.ofNat 64 (600 - o) := by
        rw [v5]; dsimp [outerRsp, S]; bv_omega
      have atO : (Llama2c.word v 5 + BitVec.ofNat 64 o).toNat = outerRsp.toNat - 600 + o := by
        rw [addr, wK.at_ (k := 600 - o) (by omega)]; omega
      dsimp only; rw [atO]; omega
    · have atSl : (Build.slot v).toNat = outerRsp.toNat - 1056 := by
        have eq : Build.slot v = outerRsp - BitVec.ofNat 64 1056 := by
          change Llama2c.word v 4 - 8 = _; rw [v4]; dsimp [outerRsp, S]; bv_omega
        rw [eq]; exact wK.at_ (k := 1056) (by decide)
      dsimp only; rw [atSl]; omega
  have lowKept (p : Ptr) (bits : Nat) (hi : p.toNat + bits / 8 ≤ 0x419000) :
      memLoad y.machine.external p bits = memLoad k p bits := by
    apply fr.load (Nat.le_trans hi (by decide))
    intro x hx
    obtain ⟨xlo, xhi⟩ := openBound x hx
    have hiK : outerRsp.toNat + 56 ≤ Memory.userLimit := wK.high
    exact wK.injective.apart (Nat.le_trans hi (by decide)) (Nat.le_trans xhi (by omega))
      (.inl (by change p.toNat + bits / 8 ≤ x.1.toNat; have := wK.low; omega))
  have st := e.files.streams
  have rep {p : Ptr} {kind : Musl.Stdio.FileKind} (old : FileRep k p kind)
      (pHi : p.toNat + Musl.Stdio.fileBytes ≤ 0x419000)
      (bHi : (kind.buffer p).toNat + kind.capacity ≤ 0x419000) :
      FileRep y.machine.external p kind :=
    old.words (fr.readable old.readable) (fr.writable old.writable)
      (fr.readable old.bufRead) (fr.writable old.bufWrite)
      (fun off bits mem => lowKept _ _ (by
        obtain ⟨posB, fit⟩ := repWordsFit _ mem
        have pos := toNat_add_ofNat old.readable.1 (i := off) (by omega)
        rw [pos]; omega))
  have queues (id : PipeId) : Llama2c.pipeBytes y.machine id =
      Llama2c.pipeBytes {y.machine with external := k} id := by
    obtain ⟨_, eq⟩ := fr.eq
    unfold Llama2c.pipeBytes KernelData.pipe?
    rw [eq]
  have hIn : stdin.toNat = 0x417120 := by decide
  have hOut : stdout.toNat = 0x417220 := by decide
  have hErr : stderr.toNat = 0x417020 := by decide
  have hFb : Musl.Stdio.fileBytes = 232 := rfl
  have inp := fun off bits (hlt : off < Musl.Stdio.fileBytes) (fit : off + bits / 8 ≤ Musl.Stdio.fileBytes) =>
    lowKept (stdin + BitVec.ofNat 64 off) bits (by
      have pos := toNat_add_ofNat st.staticIn.readable.1 (i := off) hlt
      rw [pos, hIn]; omega)
  have outF := fun off bits (hlt : off < Musl.Stdio.fileBytes) (fit : off + bits / 8 ≤ Musl.Stdio.fileBytes) =>
    lowKept (stdout + BitVec.ofNat 64 off) bits (by
      have pos := toNat_add_ofNat st.staticOut.readable.1 (i := off) hlt
      rw [pos, hOut]; omega)
  have errF := fun off bits (hlt : off < Musl.Stdio.fileBytes) (fit : off + bits / 8 ≤ Musl.Stdio.fileBytes) =>
    lowKept (stderr + BitVec.ofNat 64 off) bits (by
      have pos := toNat_add_ofNat st.staticErr.readable.1 (i := off) hlt
      rw [pos, hErr]; omega)
  have head0 : memLoad y.machine.external 0x4177c0 64 = 0 :=
    (lowKept 0x4177c0 64 (by decide)).trans st.noFiles
  obtain ⟨roY, gotY⟩ := st.imageOfStaticWords fr.space (fun a bits hi => lowKept a bits hi)
  have stdioY : Concrete.StdioInv l y.machine J := by
    refine ⟨rep st.staticIn (by decide) (by decide), rep st.staticOut (by decide) (by decide),
      rep st.staticErr (by decide) (by decide), ?_,
      ⟨fr.readable st.threads.1, (lowKept 0x417361 8 (by decide)).trans st.threads.2⟩,
      ⟨fr.readable st.locks.1, (lowKept 0x417363 8 (by decide)).trans st.locks.2⟩,
      ⟨fr.readable st.listLock.1, (lowKept 0x4177b8 32 (by decide)).trans st.listLock.2⟩,
      ⟨fr.readable st.listHead.1, fr.writable st.listHead.2⟩,
      ⟨[], head0, by simp, by simp, by decide, by simp, by simp, by simp⟩,
      ?_, ?_, e.physical.pipe, ?_, head0, roY, gotY⟩
    · intro pair hp
      have hi : pair.1.toNat + 8 ≤ 0x419000 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact ⟨fr.readable (st.references pair hp).1, (lowKept _ _ hi).trans (st.references pair hp).2⟩
    · rw [queues]; exact st.input
    · intro eof
      rw [show field y.machine.external stdin 0 32 = field k stdin 0 32 from inp 0 32 (by decide) (by decide)] at eof
      obtain ⟨emp, curs⟩ := st.eof eof
      exact ⟨(queues _).trans emp,
        (inp 8 64 (by decide) (by decide)).trans (curs.trans (inp 16 64 (by decide) (by decide)).symm)⟩
    · change (Llama2c.pipeBytes y.machine l.ports.sink).length +
        ((field y.machine.external stdout 40 64).toNat - (field y.machine.external stdout 56 64).toNat) +
        ((field y.machine.external stderr 40 64).toNat - (field y.machine.external stderr 56 64).toNat) ≤ _
      rw [queues,
        show field y.machine.external stdout 40 64 = field k stdout 40 64 from outF 40 64 (by decide) (by decide),
        show field y.machine.external stdout 56 64 = field k stdout 56 64 from outF 56 64 (by decide) (by decide),
        show field y.machine.external stderr 40 64 = field k stderr 40 64 from errF 40 64 (by decide) (by decide),
        show field y.machine.external stderr 56 64 = field k stderr 56 64 from errF 56 64 (by decide) (by decide)]
      exact st.budget
  have prY : Pristine l y.machine := by
    apply e.files.pristine.ofFields (queues _) (queues _)
      ((inp 8 64 (by decide) (by decide)).trans (e.files.pristine.empty.trans (inp 16 64 (by decide) (by decide)).symm))
    intro f hf off ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ho
    rcases hf with rfl | rfl <;> rcases ho with rfl | rfl
    · exact outF 40 64 (by decide) (by decide)
    · exact outF 56 64 (by decide) (by decide)
    · exact errF 40 64 (by decide) (by decide)
    · exact errF 56 64 (by decide) (by decide)
  exact ⟨stdioY, prY⟩

private theorem pathOnY {l entry H₀ ds J y v w k tables}
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (v4 : Llama2c.word v 4 = reg (atPrefix l entry) .rsp - 72)
    (v5 : Llama2c.word v 5 = reg (atPrefix l entry) .rsp + 8 + 368) :
    ProvableZdr.Llama2c.CString y.machine.external (reg (atPrefix l entry) .rsi) (Musl.Stdio.Formats.ascii "/t") := by
  let S := reg (atPrefix l entry) .rsp
  let outerRsp := S + 8 + 968
  let pPath := reg (atPrefix l entry) .rsi
  have fr : KeptBytes k y.machine.external (Build.BytePieces.openRanges v) :=
    e.store ▸ Build.BytePieces.openFrame v k
  have frSymm := keptBytesSymm fr
  have wY : Window y.machine.external outerRsp 32712 56 := e.frame.heap.window
  have wK : Window k outerRsp 32712 56 := wY.of_space frSymm.space
  have openBound : ∀ x ∈ Build.BytePieces.openRanges v,
      outerRsp.toNat - 1056 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ outerRsp.toNat := by
    intro x hx
    have lo : 32712 ≤ outerRsp.toNat := wK.low
    rcases Build.mainOpenRanges hx with ⟨o, n, fit, rfl⟩ | rfl
    · have eq : (600 - o) + o = 600 := by omega
      have val := congrArg (BitVec.ofNat 64) eq
      rw [BitVec.ofNat_add] at val
      have addr : Llama2c.word v 5 + BitVec.ofNat 64 o = outerRsp - BitVec.ofNat 64 (600 - o) := by
        rw [v5]; dsimp [outerRsp, S]; bv_omega
      have atO : (Llama2c.word v 5 + BitVec.ofNat 64 o).toNat = outerRsp.toNat - 600 + o := by
        rw [addr, wK.at_ (k := 600 - o) (by omega)]; omega
      dsimp only; rw [atO]; omega
    · have atSl : (Build.slot v).toNat = outerRsp.toNat - 1056 := by
        have eq : Build.slot v = outerRsp - BitVec.ofNat 64 1056 := by
          change Llama2c.word v 4 - 8 = _; rw [v4]; dsimp [outerRsp, S]; bv_omega
        rw [eq]; exact wK.at_ (k := 1056) (by decide)
      dsimp only; rw [atSl]; omega
  have len : (Musl.Stdio.Formats.ascii "/t").length = 2 := by decide +kernel
  have rdK : Readable k pPath 8 := e.files.path.1
  have pathHi : outerRsp.toNat ≤ pPath.toNat := e.files.path.2.2.2.2.1
  change ProvableZdr.Llama2c.CString y.machine.external pPath _
  refine ⟨by decide +kernel, (fr.readable rdK).sub (Nat.le_refl _) (by rw [len]; omega), fun i hi => ?_⟩
  have ilt : i < 3 := by simp only [List.length_append, len, List.length_singleton] at hi; omega
  have pos : (pPath + BitVec.ofNat 64 i).toNat = pPath.toNat + i := toNat_add_ofNat rdK.1 (by omega)
  have hload : memLoad y.machine.external (pPath + BitVec.ofNat 64 i) 8 = memLoad k (pPath + BitVec.ofNat 64 i) 8 := by
    apply fr.load (by rw [pos]; have := rdK.1; omega)
    intro x hx
    obtain ⟨_, xhi⟩ := openBound x hx
    have hiK : outerRsp.toNat + 56 ≤ Memory.userLimit := wK.high
    exact wK.injective.apart (by rw [pos]; have := rdK.1; omega) (Nat.le_trans xhi (by omega))
      (.inr (by dsimp only; rw [pos]; omega))
  have literal : Musl.Stdio.Formats.ascii "/t" = [47, 116] := by decide +kernel
  simp only [hload, literal] at *
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact (by simpa using e.files.path.2.1 : memLoad k (pPath + BitVec.ofNat 64 0) 8 = 47).trans rfl
  · exact (e.files.path.2.2.1).trans rfl
  · exact (e.files.path.2.2.2.1).trans rfl

/-- Classification of interior writes performed by `fopen` and `__fdopen` outside
    `malloc`: stack slots strictly inside `[outerRsp - 2180, outerRsp - 1056)`,
    optionally the errno cell `(0x4180ac, 4)`, optionally `ListAdd.head`
    `(0x4177c0, 8)`, and optionally subranges of a newly allocated `FILE` block. -/
private def FopenWriteKind (outerRsp : Ptr) (allowErrno allowHead : Bool) (alloc : Option Ptr)
    (x : Range) : Prop :=
  (∃ k, 1064 ≤ k ∧ k ≤ 2180 ∧ x = (outerRsp - BitVec.ofNat 64 k, 8)) ∨
  (allowErrno = true ∧ x = (errnoAddr 0x418078, 4)) ∨
  (allowHead = true ∧ x = (ListAdd.head, 8)) ∨
  (∃ fp, alloc = some fp ∧ Within x (fp, allocationBytes))

private theorem pathBandStep {outerRsp pPath : Ptr} {m₁ m₂ : KernelData} {W : List Range}
    {allowErrno : Bool} (w : Window m₁ outerRsp 32712 56)
    (floor : 0x419000 ≤ outerRsp.toNat - 32712)
    (pathHi : outerRsp.toNat ≤ pPath.toNat)
    (old : ProvableZdr.Llama2c.CString m₁ pPath (Musl.Stdio.Formats.ascii "/t"))
    (fr : KeptBytes m₁ m₂ W)
    (kind : ∀ x ∈ W, FopenWriteKind outerRsp allowErrno false none x) :
    ProvableZdr.Llama2c.CString m₂ pPath (Musl.Stdio.Formats.ascii "/t") := by
  have len : (Musl.Stdio.Formats.ascii "/t").length = 2 := by decide +kernel
  refine ⟨old.1, fr.readable old.2.1, fun i hi => ?_⟩
  have ilt : i < 3 := by simp only [List.length_append, len, List.length_singleton] at hi; omega
  have pos : (pPath + BitVec.ofNat 64 i).toNat = pPath.toNat + i :=
    toNat_add_ofNat old.2.1.1 (by rw [len]; omega)
  have hload : memLoad m₂ (pPath + BitVec.ofNat 64 i) 8 = memLoad m₁ (pPath + BitVec.ofNat 64 i) 8 := by
    apply fr.load (by rw [pos]; have := old.2.1.1; rw [len] at this; omega)
    intro x hx
    rcases kind x hx with ⟨k, hlo, hhi, rfl⟩ | ⟨_, rfl⟩ | ⟨hFalse, _⟩ | ⟨_, hNone, _⟩
    · have atK := w.at_ (k := k) (by omega)
      exact w.injective.apart (by rw [pos]; have := old.2.1.1; rw [len] at this; omega)
        (by rw [atK]; have := w.high; omega) (.inr (by dsimp only; rw [pos, atK]; have := w.low; omega))
    · have herr : (errnoAddr 0x418078).toNat + 4 ≤ 0x419000 := by unfold errnoAddr; decide
      exact w.injective.apart (by rw [pos]; have := old.2.1.1; rw [len] at this; omega)
        (by unfold errnoAddr; decide) (.inr (by dsimp only; rw [pos]; have := w.low; omega))
    · cases hFalse
    · cases hNone
  exact hload.trans (old.2.2 i hi)

private theorem pathSame {m₁ m₂ : KernelData} {pPath : Ptr} (s : SameMem m₁ m₂)
    (old : ProvableZdr.Llama2c.CString m₁ pPath (Musl.Stdio.Formats.ascii "/t")) :
    ProvableZdr.Llama2c.CString m₂ pPath (Musl.Stdio.Formats.ascii "/t") :=
  ⟨old.1, ⟨old.2.1.1, Accessible.of_space' s.mspace old.2.1.2⟩, fun i hi => (s.load _ _).trans (old.2.2 i hi)⟩

/-- Helper: reconstruct `TokMem l entry J' m'` and `BytesKept y.machine.external m' K`
    once we have `HeapHere`, preserved bank `(S - 80, 1112)`, preserved `frameKeep`,
    preserved `MappedModel`, preserved fd 3, preserved allocations, `ExitReads`, `tid`,
    and `BeforeChat`. Shared by all three arms of `openPostCore`. -/
private theorem tokMemFromKept
    {l entry H₀ ds J y v w k tables J' m'} {K : List Range}
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (top : (reg (atPrefix l entry) .rsp + 8 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit)
    (hK : ∀ r ∈ K, InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r)
    (heap' : HeapHere (heapEnv l) J' 0x418078 (frameKeep (atPrefix l entry)) m'
      (reg (atPrefix l entry) .rsp + 8 + 968) 32712 56)
    (bankKept : BytesKept y.machine.external m' [(reg (atPrefix l entry) .rsp - 80, 1112)])
    (frameKept : BytesKept y.machine.external m' (frameKeep (atPrefix l entry)))
    (model' : MappedModel l J' m' (modelBase y.machine.external (reg (atPrefix l entry) .rsp + 8)))
    (desc3 : DescriptorIs m' 3 (.file l.ports.model))
    (subAllocs : ∀ r ∈ J.allocs, r ∈ J'.allocs)
    (shutdown' : ExitReads m')
    (tid' : memLoad m' 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    (beforeChat' : BeforeChat m') :
    TokMem l entry J' m' ∧ BytesKept y.machine.external m' K := by
  let S := reg (atPrefix l entry) .rsp
  let base := S + 8
  let outerRsp := S + 8 + 968
  have wY := e.frame.heap.window
  have wM := heap'.window
  have bankEq : S - 80 = outerRsp - BitVec.ofNat 64 1056 := by dsimp [outerRsp]; bv_omega
  have bankReadY : Readable y.machine.external (S - 80) 1112 :=
    bankEq ▸ wY.readAt (k := 1056) (by decide) (by decide)
  have bankReadM : Readable m' (S - 80) 1112 :=
    bankEq ▸ wM.readAt (k := 1056) (by decide) (by decide)
  have bankTop : (S - 80).toNat + 1112 ≤ AddressSpace.userAddressLimit := by
    rw [bankEq, wY.at_ (k := 1056) (by decide)]; have := wY.low; omega
  have savedWord {d val : Nat} (small : d ≤ 80) (fits : val < 2 ^ 64)
      (old : Composition.Word y.machine (S - BitVec.ofNat 64 d) 8 val)
      (t : KernelState) (ht : t.external = m') :
      Composition.Word t (S - BitVec.ofNat 64 d) 8 val := by
    let i := 80 - d
    have idx : i + d = 80 := by dsimp [i]; omega
    have addr : S - BitVec.ofNat 64 d = (S - 80) + BitVec.ofNat 64 i := by
      have eqn := congrArg (BitVec.ofNat 64) idx
      rw [BitVec.ofNat_add] at eqn
      bv_omega
    have pos := toNat_add_ofNat bankReadY.1 (i := i) (by dsimp [i]; omega)
    have same := FileHeap.fieldKept (off := i) (bits := 64) bankKept List.mem_cons_self
      (by dsimp [i]; omega)
    rw [addr] at old ⊢
    apply keepPhysicalWord fits (bankReadY.sub (by rw [pos]; omega) (by rw [pos]; omega))
      (ht.symm ▸ bankReadM.sub (by rw [pos]; omega) (by rw [pos]; omega)) (by rw [pos]; omega) _ old
    rw [ht]; exact same
  have saved' : ∀ save ∈ builderSaves, ∀ t : KernelState, t.external = m' →
      Composition.Word t (S - BitVec.ofNat 64 save.2) 8 (reg (atPrefix l entry) save.1).toNat := by
    intro save hsave t ht
    have depths : ∀ sv ∈ builderSaves, sv.2 ≤ 80 := by decide
    exact savedWord (depths save hsave) (BitVec.isLt _) (e.frame.saved save hsave) t ht
  have ret' : ∀ t : KernelState, t.external = m' → Composition.Word t S 8 0x401220 := by
    intro t ht
    simpa [S] using savedWord (d := 0) (val := 0x401220) (by decide) (by decide)
      (by simpa [S] using e.frame.ret) t ht
  have kept' : BytesKept (atPrefix l entry).external m' (frameKeep (atPrefix l entry)) :=
    fun r hr i hi => (frameKept r hr i hi).trans (e.frame.kept r hr i hi)
  have loadBase (off bits : Nat) (fit : 80 + off + bits / 8 ≤ 976) :
      memLoad m' (base + 80 + BitVec.ofNat 64 off) bits =
        memLoad y.machine.external (base + 80 + BitVec.ofNat 64 off) bits := by
    have addr : base + 80 + BitVec.ofNat 64 off = (S - 80) + BitVec.ofNat 64 (168 + off) := by
      dsimp [base]; rw [BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact FileHeap.fieldKept (off := 168 + off) (bits := bits) bankKept List.mem_cons_self (by omega)
  have tfEq (j : Nat) (hj : j < 26) :
      transformerField m' (base + 80) j = transformerField y.machine.external (base + 80) j := by
    unfold transformerField
    have fit : 80 + (if j < 2 then 32 + 8 * j else if j < 9 then 48 + 8 * j else if j = 9 then 128 else 136 + 8 * (j - 10)) + 64 / 8 ≤ 976 := by
      by_cases h1 : j < 2
      · simp [h1]; omega
      · by_cases h2 : j < 9
        · simp [h1, h2]; omega
        · by_cases h3 : j = 9
          · simp [h3]
          · simp [h1, h2, h3]; omega
    exact loadBase _ 64 fit
  have built' : TransformerMem l J' m' base := by
    have old := e.frame.built
    refine ⟨?_, ?_, ?_, (loadBase 264 32 (by decide)).trans old.fd, desc3,
      (loadBase 280 64 (by decide)).trans old.length, ?_⟩
    · intro j hj
      rw [tfEq j hj]
      exact (old.owns j hj).imp_right fun ⟨n, mem⟩ => ⟨n, subAllocs _ mem⟩
    · intro j hj j' hj'
      rw [tfEq j hj, tfEq j' (by omega)]
      exact old.distinct j hj j' hj'
    · rw [tfEq 9 (by decide)]; exact old.classifier
    · have ptrEq : modelBase m' base = modelBase y.machine.external base := loadBase 272 64 (by decide)
      rw [ptrEq]; exact model'
  have keptK : BytesKept y.machine.external m' K := by
    intro r hr i hi
    obtain ⟨off, hoff, hlen, rAddr⟩ := hK r hr
    have idx : (1056 - off) + off = 1056 := by omega
    have idxBv := congrArg (BitVec.ofNat 64) idx
    rw [BitVec.ofNat_add] at idxBv
    have addr : r.1 = (S - 80) + BitVec.ofNat 64 (1056 - off) := by
      rw [rAddr, bankEq]; dsimp only [outerRsp, S]; bv_omega
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bankKept (S - 80, 1112) List.mem_cons_self (1056 - off + i) (by dsimp; omega)
  exact ⟨⟨saved', ret', heap', kept', built', shutdown', tid', beforeChat'⟩, keptK⟩

private theorem heapHereSame {E H tp keep m m' rsp below above}
    (init : H.ctx.initDone ≠ 0)
    (h : HeapHere E H tp keep m rsp below above) (same : SameMem m m')
    (ready : Musl.CallsReady m') (proc : m'.currentProcess? = m.currentProcess?) :
    HeapHere E H tp keep m' rsp below above :=
  ⟨h.window.of_space same.mspace, same.heapInv h.inv, same.heapSys h.sys ready proc,
    same.errnoOk h.errno, h.tpOut, h.stackOff, h.tpOff, h.errnoOff,
    fun cold => (init cold).elim, h.keepOff,
    fun x hx => same.readable (h.keepMapped x hx)⟩

private theorem exitReadsSame {m m'} (same : SameMem m m') (h : ExitReads m) : ExitReads m' :=
  ⟨⟨same.readable h.fini.1, (same.load _ _).trans h.fini.2⟩,
   ⟨same.readable h.weak.1, (same.load _ _).trans h.weak.2⟩,
   ⟨same.readable h.lock.1, (same.load _ _).trans h.lock.2⟩,
   same.readable h.tid,
   same.readable h.flag⟩

private theorem beforeChatSame {m m'} (same : SameMem m m') (h : BeforeChat m) : BeforeChat m' :=
  h.ofFields (same.load _ _) (same.load _ _) (same.load _ _)

private theorem mappedModelSame {l H m m' p} (same : SameMem m m') (h : MappedModel l H m p) :
    MappedModel l H m' p :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, same.readable h.2.2.2.2⟩

private theorem bytesKeptSame {m₀ m m' rs} (same : SameMem m m') (h : BytesKept m₀ m rs) :
    BytesKept m₀ m' rs := by
  intro r hr i hi
  rw [← h r hr i hi]
  unfold memByte
  simp only [PhysicalMemory.read, Machine.Platform.readByte, same.space, same.backing]

private theorem stdioSame {l : Launch} {s s' : KernelState} {H : HeapState}
    (same : SameMem s.external s'.external)
    (pipe : PipeFrame l s')
    (queues : ∀ id, id ∈ [l.ports.source, l.ports.sink] →
      Llama2c.pipeBytes s' id = Llama2c.pipeBytes s id)
    (h : Concrete.StdioInv l s H) :
    Concrete.StdioInv l s' H := by
  have rep {p : Ptr} {kind : Musl.Stdio.FileKind} (old : FileRep s.external p kind) : FileRep s'.external p kind :=
    old.words (same.readable old.readable) (same.writable old.writable)
      (same.readable old.bufRead) (same.writable old.bufWrite) (fun _ _ _ => same.load _ _)
  have head0 : memLoad s'.external 0x4177c0 64 = 0 := (same.load _ _).trans h.noFiles
  obtain ⟨ro, got⟩ := h.imageOfStaticWords same.mspace (fun a bits _ => same.load a bits)
  refine ⟨rep h.staticIn, rep h.staticOut, rep h.staticErr,
    fun pair hp => ⟨same.readable (h.references pair hp).1, (same.load _ _).trans (h.references pair hp).2⟩,
    ⟨same.readable h.threads.1, (same.load _ _).trans h.threads.2⟩,
    ⟨same.readable h.locks.1, (same.load _ _).trans h.locks.2⟩,
    ⟨same.readable h.listLock.1, (same.load _ _).trans h.listLock.2⟩,
    ⟨same.readable h.listHead.1, same.writable h.listHead.2⟩,
    ⟨[], head0, by simp, by simp, by decide, by simp, by simp, by simp⟩,
    ?_, ?_, pipe, ?_, head0, ro, got⟩
  · rw [queues _ (by simp)]; exact h.input
  · intro eof
    rw [show field s'.external stdin 0 32 = field s.external stdin 0 32 from same.load _ _] at eof
    obtain ⟨emp, curs⟩ := h.eof eof
    exact ⟨(queues _ (by simp)).trans emp,
      (same.load _ _).trans (curs.trans (same.load _ _).symm)⟩
  · change (Llama2c.pipeBytes s' l.ports.sink).length +
      ((field s'.external stdout 40 64).toNat - (field s'.external stdout 56 64).toNat) +
      ((field s'.external stderr 40 64).toNat - (field s'.external stderr 56 64).toNat) ≤ _
    rw [queues _ (by simp),
      show field s'.external stdout 40 64 = field s.external stdout 40 64 from same.load _ _,
      show field s'.external stdout 56 64 = field s.external stdout 56 64 from same.load _ _,
      show field s'.external stderr 40 64 = field s.external stderr 40 64 from same.load _ _,
      show field s'.external stderr 56 64 = field s.external stderr 56 64 from same.load _ _]
    exact h.budget

private theorem pristineSame {l : Launch} {s s' : KernelState}
    (same : SameMem s.external s'.external)
    (queues : ∀ id, id ∈ [l.ports.source, l.ports.sink] →
      Llama2c.pipeBytes s' id = Llama2c.pipeBytes s id)
    (h : Pristine l s) :
    Pristine l s' :=
  h.ofFields (queues _ (by simp)) (queues _ (by simp))
    ((same.load _ _).trans (h.empty.trans (same.load _ _).symm))
    (fun _ _ _ _ => same.load _ _)

private theorem fileAtTimers {m m' tok pos} (hist : TimersExpired m m') (h : File.At m tok pos) :
    File.At m' tok pos := by
  obtain ⟨table, entry, sel, num, desc⟩ := h
  exact ⟨table, entry, (expiredSelection hist).1.trans sel, num, expiredRegular hist desc rfl⟩

private theorem openedAfterTimers {k m p old kind} (opened : Fdopen.Opened k p old kind)
    (space : m.currentSpace? = k.currentSpace?) (backing : m.backing = k.backing) :
    Fdopen.Opened m p old kind := by
  have fields (ptr : Ptr) (off n : Nat) : field m ptr off n = field k ptr off n :=
    Musl.memLoad_of_memory space backing _ _
  obtain ⟨rep, flags, mode, rpos, rend, wbase, wpos, wend, lbf, head, prev, next, back⟩ := opened
  exact ⟨rep.ofFields (congrArg (·.getD {}) space) (fun off n _ => fields _ off n),
    (fields ..).trans flags, (fields ..).trans mode, (fields ..).trans rpos, (fields ..).trans rend,
    (fields ..).trans wbase, (fields ..).trans wpos, (fields ..).trans wend, (fields ..).trans lbf,
    (Musl.memLoad_of_memory space backing _ _).trans head, (fields ..).trans prev, (fields ..).trans next,
    fun nz => (fields ..).trans (back nz)⟩

private theorem fopenWrite_heapSafe {E H keep m outerRsp allowErrno allowHead alloc}
    (h : HeapHere E H 0x418078 keep m outerRsp 32712 56)
    (layout : Llama2c.ReadCheckpoint.StdioLayout E 0x418078 outerRsp 32712 56)
    (hAlloc : ∀ fp, alloc = some fp → (fp, allocationBytes) ∈ H.allocs)
    {x : Range} (hx : FopenWriteKind outerRsp allowErrno allowHead alloc x) :
    HeapSafe H 0x418078 x := by
  rcases hx with ⟨k, _, hhi, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨fp, hfp, sub⟩
  · exact h.windowSafe ⟨k, by omega, by dsimp; omega, rfl⟩
  · refine ⟨by decide, fun f hf => fieldApart h.inv.1.layout h.errnoOff hf, by unfold NumDisjoint errnoAddr; decide⟩
  · exact layout.headSafe h.inv
  · have own := hAlloc fp hfp
    have entire := (FileHeap.allocationAccess h.inv own).1.1
    have tpGap : NumDisjoint (0x418078, 8) (fp, allocationBytes) :=
      (Llama2c.Calls.alloc_foreign h.inv own
        ⟨_, layout.dataSeg, by decide, by decide⟩).symm
    exact Llama2c.Calls.allocSafe h.inv own sub
      (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub tpGap)
      (Nat.le_trans sub.2 entire)

private theorem fopenWrite_apart {l : Launch} {s₀ : KernelState} {H m outerRsp modelPtr}
    {allowErrno allowHead alloc}
    (outerEq : outerRsp = reg s₀ .rsp + 8 + 968)
    (h : HeapHere (heapEnv l) H 0x418078 (frameKeep s₀) m outerRsp 32712 56)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 outerRsp 32712 56)
    (argvHigh : outerRsp.toNat ≤ (memLoad s₀.external (reg s₀ .rsp + 8 + 8) 64).toNat)
    (model : MappedModel l H m modelPtr)
    (hAlloc : ∀ fp, alloc = some fp → (fp, allocationBytes) ∈ H.allocs)
    {x : Range} (hx : FopenWriteKind outerRsp allowErrno allowHead alloc x) :
    (∀ r : Range, r.1.toNat + r.2 ≤ 0x419000 →
      (allowErrno = true → NumDisjoint r (errnoAddr 0x418078, 4)) →
      (allowHead = true → NumDisjoint r (ListAdd.head, 8)) →
      ((0x416fa0 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x416fa0 + 0x1220) ∨
       (0x413000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x413000 + 0x2de8)) →
      Apart m r.1 r.2 x.1 x.2) ∧
    Apart m (reg s₀ .rsp - 80) 1112 x.1 x.2 ∧
    (∀ r ∈ frameKeep s₀, Apart m r.1 r.2 x.1 x.2) ∧
    Apart m modelPtr mappingLength x.1 x.2 := by
  have w := h.window
  have lowW := w.low
  have highW := w.high
  have floor := layout.stackBase
  have allocDisjRange {fp : Ptr} (hfp : alloc = some fp) {r : Range}
      (disj : NumDisjoint r (fp, allocationBytes)) (rLow : r.1.toNat + r.2 ≤ Memory.userLimit)
      (sub : Within x (fp, allocationBytes)) : Apart m r.1 r.2 x.1 x.2 := by
    have own := hAlloc fp hfp
    have entire := (FileHeap.allocationAccess h.inv own).1.1
    exact w.injective.apart rLow (Nat.le_trans sub.2 entire)
      (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub disj)
  have allocDisjForeign {fp : Ptr} (hfp : alloc = some fp) {r : Range}
      (fgn : FileHeap.Foreign (heapEnv l) r.1 r.2) (rLow : r.1.toNat + r.2 ≤ Memory.userLimit)
      (sub : Within x (fp, allocationBytes)) : Apart m r.1 r.2 x.1 x.2 :=
    allocDisjRange hfp (Llama2c.Calls.alloc_foreign h.inv (hAlloc fp hfp) fgn).symm rLow sub
  have allocDisjRegion {fp : Ptr} (hfp : alloc = some fp) {r : Range}
      (off : ∀ reg ∈ H.regions, NumDisjoint r reg.range) (rLow : r.1.toNat + r.2 ≤ Memory.userLimit)
      (sub : Within x (fp, allocationBytes)) : Apart m r.1 r.2 x.1 x.2 := by
    obtain ⟨reg, hreg, _, lo, hi⟩ := h.inv.1.allocsGroup _ (hAlloc fp hfp)
    exact allocDisjRange hfp (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ (off reg hreg)) rLow sub
  have bankEq : reg s₀ .rsp - 80 = outerRsp - BitVec.ofNat 64 1056 := by rw [outerEq]; bv_omega
  have bankPos : (reg s₀ .rsp - 80).toNat = outerRsp.toNat - 1056 := by
    rw [bankEq]; exact w.at_ (k := 1056) (by decide)
  have bankLow : (reg s₀ .rsp - 80).toNat + 1112 ≤ Memory.userLimit := by rw [bankPos]; omega
  have bankForeign : FileHeap.Foreign (heapEnv l) (reg s₀ .rsp - 80) 1112 :=
    bankEq ▸ w.foreignAt layout.stackForeign (k := 1056) (by decide) (by decide)
  have staticPart : ∀ r : Range, r.1.toNat + r.2 ≤ 0x419000 →
      (allowErrno = true → NumDisjoint r (errnoAddr 0x418078, 4)) →
      (allowHead = true → NumDisjoint r (ListAdd.head, 8)) →
      ((0x416fa0 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x416fa0 + 0x1220) ∨
       (0x413000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x413000 + 0x2de8)) →
      Apart m r.1 r.2 x.1 x.2 := by
    intro r rHi hErr hHd seg
    have rLow : r.1.toNat + r.2 ≤ Memory.userLimit := Nat.le_trans rHi (by decide)
    rcases hx with ⟨k, _, hhi, rfl⟩ | ⟨he, rfl⟩ | ⟨hh, rfl⟩ | ⟨fp, hfp, sub⟩
    · have xAt := w.at_ (k := k) (by omega)
      exact w.injective.apart rLow (by rw [xAt]; omega) (.inl (by dsimp only; rw [xAt]; omega))
    · exact w.injective.apart rLow (by decide) (hErr he)
    · exact w.injective.apart rLow (by decide) (hHd hh)
    · have fgn : FileHeap.Foreign (heapEnv l) r.1 r.2 := by
        rcases seg with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨_, layout.dataSeg, a, b⟩
        · exact ⟨_, layout.rodata, a, b⟩
      exact allocDisjForeign hfp fgn rLow sub
  have bankPart : Apart m (reg s₀ .rsp - 80) 1112 x.1 x.2 := by
    rcases hx with ⟨k, hlo, hhi, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨fp, hfp, sub⟩
    · have xAt := w.at_ (k := k) (by omega)
      exact w.injective.apart bankLow (by rw [xAt]; omega) (.inr (by dsimp only; rw [xAt, bankPos]; omega))
    · exact w.injective.apart bankLow (by decide) (.inr (by change 0x4180ac + 4 ≤ _; rw [bankPos]; omega))
    · exact w.injective.apart bankLow (by decide) (.inr (by change 0x4177c0 + 8 ≤ _; rw [bankPos]; omega))
    · exact allocDisjForeign (r := (reg s₀ .rsp - 80, 1112)) hfp bankForeign bankLow sub
  have framePart : ∀ r ∈ frameKeep s₀, Apart m r.1 r.2 x.1 x.2 := by
    intro r hr
    have rRd := h.keepMapped r hr
    have rLow : r.1.toNat + r.2 ≤ Memory.userLimit := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right 1 r.2) _) rRd.1
    rcases hx with ⟨k, hlo, hhi, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨fp, hfp, sub⟩
    · have xAt := w.at_ (k := k) (by omega)
      have xLow : (outerRsp - BitVec.ofNat 64 k).toNat + 8 ≤ Memory.userLimit := by rw [xAt]; omega
      simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have aEq : reg s₀ .rsp + 8 = outerRsp - BitVec.ofNat 64 968 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8).toNat = outerRsp.toNat - 968 := by rw [aEq]; exact w.at_ (k := 968) (by decide)
        exact w.injective.apart rLow xLow (.inr (by dsimp only; rw [xAt, aAt]; omega))
      · have aEq : reg s₀ .rsp + 8 + 912 = outerRsp - BitVec.ofNat 64 56 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8 + 912).toNat = outerRsp.toNat - 56 := by rw [aEq]; exact w.at_ (k := 56) (by decide)
        exact w.injective.apart rLow xLow (.inr (by dsimp only; rw [xAt, aAt]; omega))
      · exact w.injective.apart rLow xLow (.inr (by dsimp only; rw [xAt]; omega))
      · exact w.injective.apart rLow xLow (.inl (by change 0x4130ed + 9 ≤ _; rw [xAt]; omega))
      · exact w.injective.apart rLow xLow (.inl (by change 0x413104 + 5 ≤ _; rw [xAt]; omega))
      · have aEq : reg s₀ .rsp + 8 - 1729 = outerRsp - BitVec.ofNat 64 2697 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8 - 1729).toNat = outerRsp.toNat - 2697 := by rw [aEq]; exact w.at_ (k := 2697) (by decide)
        exact w.injective.apart rLow xLow (.inl (by dsimp only; rw [xAt, aAt]; omega))
      · have aEq : reg s₀ .rsp + 8 - 1217 = outerRsp - BitVec.ofNat 64 2185 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8 - 1217).toNat = outerRsp.toNat - 2185 := by rw [aEq]; exact w.at_ (k := 2185) (by decide)
        exact w.injective.apart rLow xLow (.inl (by dsimp only; rw [xAt, aAt]; omega))
    · simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have aEq : reg s₀ .rsp + 8 = outerRsp - BitVec.ofNat 64 968 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8).toNat = outerRsp.toNat - 968 := by rw [aEq]; exact w.at_ (k := 968) (by decide)
        exact w.injective.apart rLow (by decide) (.inr (by change 0x4180ac + 4 ≤ _; rw [aAt]; omega))
      · have aEq : reg s₀ .rsp + 8 + 912 = outerRsp - BitVec.ofNat 64 56 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8 + 912).toNat = outerRsp.toNat - 56 := by rw [aEq]; exact w.at_ (k := 56) (by decide)
        exact w.injective.apart rLow (by decide) (.inr (by change 0x4180ac + 4 ≤ _; rw [aAt]; omega))
      · exact w.injective.apart rLow (by decide) (.inr (by dsimp only; change 0x4180ac + 4 ≤ _; omega))
      · exact w.injective.apart rLow (by decide) (by change NumDisjoint (0x4130ed, 9) (0x4180ac, 4); unfold NumDisjoint; decide)
      · exact w.injective.apart rLow (by decide) (by change NumDisjoint (0x413104, 5) (0x4180ac, 4); unfold NumDisjoint; decide)
      · have aEq : reg s₀ .rsp + 8 - 1729 = outerRsp - BitVec.ofNat 64 2697 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8 - 1729).toNat = outerRsp.toNat - 2697 := by rw [aEq]; exact w.at_ (k := 2697) (by decide)
        exact w.injective.apart rLow (by decide) (.inr (by change 0x4180ac + 4 ≤ _; rw [aAt]; omega))
      · have aEq : reg s₀ .rsp + 8 - 1217 = outerRsp - BitVec.ofNat 64 2185 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8 - 1217).toNat = outerRsp.toNat - 2185 := by rw [aEq]; exact w.at_ (k := 2185) (by decide)
        exact w.injective.apart rLow (by decide) (.inr (by change 0x4180ac + 4 ≤ _; rw [aAt]; omega))
    · simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have aEq : reg s₀ .rsp + 8 = outerRsp - BitVec.ofNat 64 968 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8).toNat = outerRsp.toNat - 968 := by rw [aEq]; exact w.at_ (k := 968) (by decide)
        exact w.injective.apart rLow (by decide) (.inr (by change 0x4177c0 + 8 ≤ _; rw [aAt]; omega))
      · have aEq : reg s₀ .rsp + 8 + 912 = outerRsp - BitVec.ofNat 64 56 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8 + 912).toNat = outerRsp.toNat - 56 := by rw [aEq]; exact w.at_ (k := 56) (by decide)
        exact w.injective.apart rLow (by decide) (.inr (by change 0x4177c0 + 8 ≤ _; rw [aAt]; omega))
      · exact w.injective.apart rLow (by decide) (.inr (by dsimp only; change 0x4177c0 + 8 ≤ _; omega))
      · exact w.injective.apart rLow (by decide) (by change NumDisjoint (0x4130ed, 9) (0x4177c0, 8); unfold NumDisjoint; decide)
      · exact w.injective.apart rLow (by decide) (by change NumDisjoint (0x413104, 5) (0x4177c0, 8); unfold NumDisjoint; decide)
      · have aEq : reg s₀ .rsp + 8 - 1729 = outerRsp - BitVec.ofNat 64 2697 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8 - 1729).toNat = outerRsp.toNat - 2697 := by rw [aEq]; exact w.at_ (k := 2697) (by decide)
        exact w.injective.apart rLow (by decide) (.inr (by change 0x4177c0 + 8 ≤ _; rw [aAt]; omega))
      · have aEq : reg s₀ .rsp + 8 - 1217 = outerRsp - BitVec.ofNat 64 2185 := by rw [outerEq]; bv_omega
        have aAt : (reg s₀ .rsp + 8 - 1217).toNat = outerRsp.toNat - 2185 := by rw [aEq]; exact w.at_ (k := 2185) (by decide)
        exact w.injective.apart rLow (by decide) (.inr (by change 0x4177c0 + 8 ≤ _; rw [aAt]; omega))
    · have off := (h.keepOff r hr).1
      exact allocDisjRegion hfp (fun reg hreg => NumDisjoint.within
        (show Within r (keepRange r) from ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_max_right 1 r.2) _⟩)
        (show Within reg.range reg.range from ⟨Nat.le_refl _, Nat.le_refl _⟩)
        (off reg hreg)) rLow sub
  have modelPart : Apart m modelPtr mappingLength x.1 x.2 := by
    have mLow := model.2.2.2.2.1
    rcases hx with ⟨k, _, hhi, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨fp, hfp, sub⟩
    · have xAt := w.at_ (k := k) (by omega)
      have fgn := w.foreignAt layout.stackForeign (k := k) (n := 8) (by omega) (by omega)
      obtain ⟨area, harea, lo, hi⟩ := fgn
      exact w.injective.apart mLow (by rw [xAt]; omega)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ (model.2.2.1 area harea))
    · exact w.injective.apart mLow (by decide)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨by decide, by decide⟩
          (model.2.2.1 _ layout.dataSeg))
    · exact w.injective.apart mLow (by decide)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨by decide, by decide⟩
          (model.2.2.1 _ layout.dataSeg))
    · exact allocDisjRegion hfp model.2.2.2.1 mLow sub
  exact ⟨staticPart, bankPart, framePart, modelPart⟩

private theorem keptBandStep {l : Launch} {s₀ s : KernelState} {H m m' outerRsp modelPtr}
    {allowErrno : Bool} {W : List Range}
    (outerEq : outerRsp = reg s₀ .rsp + 8 + 968)
    (init : H.ctx.initDone ≠ 0)
    (h : HeapHere (heapEnv l) H 0x418078 (frameKeep s₀) m outerRsp 32712 56)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 outerRsp 32712 56)
    (argvHigh : outerRsp.toNat ≤ (memLoad s₀.external (reg s₀ .rsp + 8 + 8) 64).toNat)
    (model : MappedModel l H m modelPtr)
    (shutdown : ExitReads m) (tid : memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    (bc : BeforeChat m) (stdio : Concrete.StdioInv l {s with external := m} H)
    (pr : Pristine l {s with external := m})
    (fr : KeptBytes m m' W)
    (hW : ∀ x ∈ W, FopenWriteKind outerRsp allowErrno false none x) :
    HeapHere (heapEnv l) H 0x418078 (frameKeep s₀) m' outerRsp 32712 56 ∧
    BytesKept m m' [(reg s₀ .rsp - 80, 1112)] ∧
    BytesKept m m' (frameKeep s₀) ∧
    MappedModel l H m' modelPtr ∧
    ExitReads m' ∧ memLoad m' 0x4180a8 32 = BitVec.ofNat 32 l.tid.val ∧
    BeforeChat m' ∧
    Concrete.StdioInv l {s with external := m'} H ∧
    Pristine l {s with external := m'} := by
  have noAlloc : ∀ fp, (none : Option Ptr) = some fp → (fp, allocationBytes) ∈ H.allocs := by
    intro _ hc; cases hc
  have hSafe : ∀ x ∈ W, HeapSafe H 0x418078 x := fun x hx =>
    fopenWrite_heapSafe h layout noAlloc (hW x hx)
  have hApart (x : Range) (hx : x ∈ W) :=
    fopenWrite_apart outerEq h layout argvHigh model noAlloc (hW x hx)
  have h' : HeapHere (heapEnv l) H 0x418078 (frameKeep s₀) m' outerRsp 32712 56 :=
    h.keptSafe init fr hSafe
  have bankKept : BytesKept m m' [(reg s₀ .rsp - 80, 1112)] := by
    intro r hr i hi
    obtain rfl := List.mem_singleton.mp hr
    have w := h.window
    have bankEq : reg s₀ .rsp - 80 = outerRsp - BitVec.ofNat 64 1056 := by rw [outerEq]; bv_omega
    have pos : (reg s₀ .rsp - 80).toNat = outerRsp.toNat - 1056 := by
      rw [bankEq]; exact w.at_ (k := 1056) (by decide)
    have low : (reg s₀ .rsp - 80).toNat + 1112 ≤ Memory.userLimit := by have := w.low; have := w.high; rw [pos]; omega
    have addr := toNat_add_ofNat low hi
    exact fr.bytes _ (by rw [addr]; omega) fun x hx =>
      ((hApart x hx).2.1.symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
  have frameKept : BytesKept m m' (frameKeep s₀) := by
    intro r hr i hi
    have rLow : r.1.toNat + r.2 ≤ Memory.userLimit :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right 1 r.2) _) (h.keepMapped r hr).1
    have addr := toNat_add_ofNat rLow hi
    exact fr.bytes _ (by rw [addr]; omega) fun x hx =>
      (((hApart x hx).2.2.1 r hr).symm.sub rLow (by rw [addr]; omega) (by rw [addr]; omega)).symm
  have model' : MappedModel l H m' modelPtr :=
    ⟨model.1, model.2.1, model.2.2.1, model.2.2.2.1, fr.readable model.2.2.2.2⟩
  have lowData (p : Ptr) (bits : Nat) (lo : 0x416fa0 ≤ p.toNat)
      (hi : p.toNat + bits / 8 ≤ 0x4180ac) : memLoad m' p bits = memLoad m p bits :=
    fr.load (Nat.le_trans hi (by decide)) fun x hx =>
      (hApart x hx).1 (p, bits / 8) (Nat.le_trans hi (by decide))
        (fun _ => .inl hi) (fun hc => by cases hc)
        (.inl ⟨lo, Nat.le_trans hi (by decide)⟩)
  have shutdown' : ExitReads m' :=
    ⟨⟨fr.readable shutdown.fini.1, (lowData _ _ (by decide) (by decide)).trans shutdown.fini.2⟩,
     ⟨fr.readable shutdown.weak.1, (lowData _ _ (by decide) (by decide)).trans shutdown.weak.2⟩,
     ⟨fr.readable shutdown.lock.1, (lowData _ _ (by decide) (by decide)).trans shutdown.lock.2⟩,
     fr.readable shutdown.tid,
     fr.readable shutdown.flag⟩
  have tid' : memLoad m' 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
    (lowData 0x4180a8 32 (by decide) (by decide)).trans tid
  have bc' : BeforeChat m' :=
    bc.ofFields (lowData _ _ (by decide) (by decide)) (lowData _ _ (by decide) (by decide))
      (lowData _ _ (by decide) (by decide))
  have queues (id : PipeId) : Llama2c.pipeBytes {s with external := m'} id =
      Llama2c.pipeBytes {s with external := m} id := by
    obtain ⟨_, eq⟩ := fr.eq; unfold Llama2c.pipeBytes KernelData.pipe?; rw [eq]
  have pipe' : PipeFrame l {s with external := m'} := by
    obtain ⟨b, eq⟩ := fr.eq
    exact pipeFrameBacking stdio.endpoints (by
      have hb : m'.backing = b := congrArg KernelData.backing eq
      rw [hb]; exact eq)
  have rep {p : Ptr} {kind : Musl.Stdio.FileKind} (old : FileRep m p kind)
      (pLo : 0x416fa0 ≤ p.toNat) (pHi : p.toNat + Musl.Stdio.fileBytes ≤ 0x4180ac) :
      FileRep m' p kind :=
    old.words (fr.readable old.readable) (fr.writable old.writable)
      (fr.readable old.bufRead) (fr.writable old.bufWrite) (fun off bits mem => by
        obtain ⟨posB, fit⟩ := repWordsFit _ mem
        have pos := toNat_add_ofNat old.readable.1 (i := off) (by omega)
        exact lowData _ _ (by rw [pos]; omega) (by rw [pos]; omega))
  have head0 : memLoad m' 0x4177c0 64 = 0 := (lowData 0x4177c0 64 (by decide) (by decide)).trans stdio.noFiles
  have ro' : RodataAtLaunch m' :=
    ⟨fun a n lo hi => fr.readable (stdio.rodata.access a n lo hi),
     fun a lo hi => by
       have bEq : memByte m' a = memByte m a :=
         fr.bytes a (Nat.lt_of_lt_of_le hi (by decide)) fun x hx =>
           (hApart x hx).1 (a, 1) (by dsimp only; omega)
             (fun _ => .inl (by dsimp only; change a.toNat + 1 ≤ 0x4180ac; omega))
             (fun hc => by cases hc)
             (.inr ⟨lo, by dsimp only; omega⟩)
       exact bEq.trans (stdio.rodata.byte a lo hi),
     stdio.rodata.inj.of_space fr.space⟩
  have got' : memLoad m' 0x416fd8 64 = 0x40ef2c :=
    (lowData 0x416fd8 64 (by decide) (by decide)).trans stdio.gotFdopen
  have stdio' : Concrete.StdioInv l {s with external := m'} H := by
    refine ⟨rep stdio.staticIn (by decide) (by decide), rep stdio.staticOut (by decide) (by decide),
      rep stdio.staticErr (by decide) (by decide), ?_,
      ⟨fr.readable stdio.threads.1, (lowData 0x417361 8 (by decide) (by decide)).trans stdio.threads.2⟩,
      ⟨fr.readable stdio.locks.1, (lowData 0x417363 8 (by decide) (by decide)).trans stdio.locks.2⟩,
      ⟨fr.readable stdio.listLock.1, (lowData 0x4177b8 32 (by decide) (by decide)).trans stdio.listLock.2⟩,
      ⟨fr.readable stdio.listHead.1, fr.writable stdio.listHead.2⟩,
      ⟨[], head0, by simp, by simp, by decide, by simp, by simp, by simp⟩,
      ?_, ?_, pipe', ?_, head0, ro', got'⟩
    · intro pair hp
      have bounds : 0x416fa0 ≤ pair.1.toNat ∧ pair.1.toNat + 8 ≤ 0x4180ac := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact ⟨fr.readable (stdio.references pair hp).1,
        (lowData _ _ bounds.1 bounds.2).trans (stdio.references pair hp).2⟩
    · rw [queues]; exact stdio.input
    · intro eof
      rw [show field m' stdin 0 32 = field m stdin 0 32 from lowData _ _ (by decide) (by decide)] at eof
      obtain ⟨emp, curs⟩ := stdio.eof eof
      exact ⟨(queues _).trans emp,
        (lowData _ _ (by decide) (by decide)).trans (curs.trans (lowData _ _ (by decide) (by decide)).symm)⟩
    · change (Llama2c.pipeBytes {s with external := m'} l.ports.sink).length +
        ((field m' stdout 40 64).toNat - (field m' stdout 56 64).toNat) +
        ((field m' stderr 40 64).toNat - (field m' stderr 56 64).toNat) ≤ _
      rw [queues, show field m' stdout 40 64 = field m stdout 40 64 from lowData _ _ (by decide) (by decide),
        show field m' stdout 56 64 = field m stdout 56 64 from lowData _ _ (by decide) (by decide),
        show field m' stderr 40 64 = field m stderr 40 64 from lowData _ _ (by decide) (by decide),
        show field m' stderr 56 64 = field m stderr 56 64 from lowData _ _ (by decide) (by decide)]
      exact stdio.budget
  have pr' : Pristine l {s with external := m'} :=
    pr.ofFields (queues _) (queues _) bc'.empty (fun f hf off ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ho
      rcases hf with rfl | rfl <;> rcases ho with rfl | rfl <;> exact lowData _ _ (by decide) (by decide))
  exact ⟨h', bankKept, frameKept, model', shutdown', tid', bc', stdio', pr'⟩

/-- Combine `Fdopen.Finished` (header initialization and list insertion) and
    trailing `TimersExpired` into `HeapHere`, kept caller bytes, `MappedModel`,
    `ExitReads`, `tid`, `BeforeChat`, `Pristine`, and `PipeStdioInv` for the
    single newly opened tokenizer `FILE`. -/
private theorem afterFdopenFinished
    {l : Launch} {s₀ s : KernelState} {a : Fopen.Context} {inner : Call}
    {alloc nominal mid : Fopen.Out} {J' : HeapState} {out : Fopen.Out} {outerRsp modelPtr : Ptr}
    (outerEq : outerRsp = reg s₀ .rsp + 8 + 968)
    (fp : Ptr) (fpEq : fp = Llama2c.word nominal.values 0)
    (aOld : a.old = 0) (aTok : a.token = true) (_aEnv : a.E = heapEnv l)
    (innerSp : inner.rsp = outerRsp - 1104)
    (allocSp : Llama2c.word alloc.values 4 = outerRsp - 1144)
    (argvHigh : outerRsp.toNat ≤ (memLoad s₀.external (reg s₀ .rsp + 8 + 8) 64).toNat)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 outerRsp 32712 56)
    (hAlloc : HeapHere (heapEnv l) J' 0x418078 (frameKeep s₀) alloc.store outerRsp 32712 56)
    (modelAlloc : MappedModel l J' alloc.store modelPtr)
    (shutdownAlloc : ExitReads alloc.store)
    (tidAlloc : memLoad alloc.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    (stdioAlloc : Concrete.StdioInv l {s with external := alloc.store} J')
    (prAlloc : Pristine l {s with external := alloc.store})
    (bcAlloc : BeforeChat alloc.store)
    (fin : Fdopen.Finished (a.wrap inner) alloc J' nominal)
    (fdTimers : TimersExpired nominal.store mid.store)
    (expiry : TimersExpired mid.store out.store)
    (descOut : DescriptorIs out.store 4 (.file l.ports.tokenizer)) :
    HeapHere (heapEnv l) J' 0x418078 (frameKeep s₀) out.store outerRsp 32712 56 ∧
    BytesKept alloc.store out.store [(reg s₀ .rsp - 80, 1112)] ∧
    BytesKept alloc.store out.store (frameKeep s₀) ∧
    MappedModel l J' out.store modelPtr ∧
    ExitReads out.store ∧ memLoad out.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val ∧
    BeforeChat out.store ∧
    PipeStdioInv l (FileHeap.owns J') [⟨fp, .tokenizer⟩] {s with external := out.store} ∧
    Pristine l {s with external := out.store} ∧
    Fdopen.Opened out.store fp 0 .tokenizer := by
  have fpOwned : (fp, allocationBytes) ∈ J'.allocs := fpEq ▸ fin.owned
  have init' : J'.ctx.initDone ≠ 0 := Llama2c.Calls.initOfAlloc hAlloc.inv fpOwned
  have entire : fp.toNat + allocationBytes ≤ Memory.userLimit :=
    (FileHeap.allocationAccess hAlloc.inv fpOwned).1.1
  obtain ⟨ws, frFin, hws⟩ := fin.frame
  have hKind : ∀ x ∈ ws, FopenWriteKind outerRsp false true (some fp) x := by
    intro x hx
    rcases hws x hx with (rfl | ⟨j, rfl⟩) | inserted
    · refine .inr (.inr (.inr ⟨fp, rfl, ?_⟩))
      rw [← fpEq]; exact ⟨Nat.le_refl _, by change fp.toNat + 232 ≤ fp.toNat + 1264; omega⟩
    · refine .inl ⟨1144 + 8 * j.val, by omega, by have := j.isLt; omega, ?_⟩
      unfold StackWords.slot Call.rsp
      rw [allocSp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
    · change x ∈ Fdopen.insertRanges inner (Llama2c.word nominal.values 0) a.old at inserted
      have cs : Fdopen.childSlot inner = outerRsp - 1152 := by
        change inner.rsp - 48 = _; rw [innerSp]; bv_omega
      simp only [Fdopen.insertRanges, aOld, ite_true, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false, cs, ← fpEq] at inserted
      rcases inserted with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl ⟨1152, by decide, by decide, rfl⟩
      · exact .inl ⟨1160, by decide, by decide, congrArg (·, 8) (by bv_omega)⟩
      · exact .inl ⟨1168, by decide, by decide, congrArg (·, 8) (by bv_omega)⟩
      · exact .inl ⟨1184, by decide, by decide, congrArg (·, 8) (by bv_omega)⟩
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · refine .inr (.inr (.inr ⟨fp, rfl, ?_⟩))
        have pos := toNat_add_ofNat entire (i := 112) (by decide)
        change fp.toNat ≤ (fp + BitVec.ofNat 64 112).toNat ∧
          (fp + BitVec.ofNat 64 112).toNat + 8 ≤ fp.toNat + 1264
        rw [pos]; omega
  have hAllocFn : ∀ p, (some fp : Option Ptr) = some p → (p, allocationBytes) ∈ J'.allocs := by
    intro p hp; cases hp; exact fpOwned
  have hSafe : ∀ x ∈ ws, HeapSafe J' 0x418078 x :=
    fun x hx => fopenWrite_heapSafe hAlloc layout hAllocFn (hKind x hx)
  have hApart (x : Range) (hx : x ∈ ws) :=
    fopenWrite_apart outerEq hAlloc layout argvHigh modelAlloc hAllocFn (hKind x hx)
  have hNom : HeapHere (heapEnv l) J' 0x418078 (frameKeep s₀) nominal.store outerRsp 32712 56 :=
    hAlloc.keptSafe init' frFin hSafe
  have bankNom : BytesKept alloc.store nominal.store [(reg s₀ .rsp - 80, 1112)] := by
    intro r hr i hi
    obtain rfl := List.mem_singleton.mp hr
    have w := hAlloc.window
    have bankEq : reg s₀ .rsp - 80 = outerRsp - BitVec.ofNat 64 1056 := by rw [outerEq]; bv_omega
    have pos : (reg s₀ .rsp - 80).toNat = outerRsp.toNat - 1056 := by
      rw [bankEq]; exact w.at_ (k := 1056) (by decide)
    have low : (reg s₀ .rsp - 80).toNat + 1112 ≤ Memory.userLimit := by
      have := w.low; have := w.high; rw [pos]; omega
    have addr := toNat_add_ofNat low hi
    exact frFin.bytes _ (by rw [addr]; omega) fun x hx =>
      ((hApart x hx).2.1.symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
  have frameNom : BytesKept alloc.store nominal.store (frameKeep s₀) := by
    intro r hr i hi
    have rLow : r.1.toNat + r.2 ≤ Memory.userLimit :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right 1 r.2) _) (hAlloc.keepMapped r hr).1
    have addr := toNat_add_ofNat rLow hi
    exact frFin.bytes _ (by rw [addr]; omega) fun x hx =>
      (((hApart x hx).2.2.1 r hr).symm.sub rLow (by rw [addr]; omega) (by rw [addr]; omega)).symm
  have modelNom : MappedModel l J' nominal.store modelPtr :=
    ⟨modelAlloc.1, modelAlloc.2.1, modelAlloc.2.2.1, modelAlloc.2.2.2.1,
      frFin.readable modelAlloc.2.2.2.2⟩
  have lowOffHead (p : Ptr) (bits : Nat) (lo : 0x416fa0 ≤ p.toNat)
      (hi : p.toNat + bits / 8 ≤ 0x416fa0 + 0x1220)
      (noHd : NumDisjoint (p, bits / 8) (ListAdd.head, 8)) :
      memLoad nominal.store p bits = memLoad alloc.store p bits :=
    frFin.load (Nat.le_trans hi (by decide)) fun x hx =>
      (hApart x hx).1 (p, bits / 8) (Nat.le_trans hi (by decide))
        (fun hc => by cases hc) (fun _ => noHd) (.inl ⟨lo, hi⟩)
  have shutdownNom : ExitReads nominal.store :=
    ⟨⟨frFin.readable shutdownAlloc.fini.1, (lowOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide)).trans shutdownAlloc.fini.2⟩,
     ⟨frFin.readable shutdownAlloc.weak.1, (lowOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide)).trans shutdownAlloc.weak.2⟩,
     ⟨frFin.readable shutdownAlloc.lock.1, (lowOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide)).trans shutdownAlloc.lock.2⟩,
     frFin.readable shutdownAlloc.tid,
     frFin.readable shutdownAlloc.flag⟩
  have tidNom : memLoad nominal.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
    (lowOffHead 0x4180a8 32 (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide)).trans tidAlloc
  have bcNom : BeforeChat nominal.store :=
    bcAlloc.ofFields
      (lowOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide))
      (lowOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide))
      (lowOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide))
  have sTimers1 := timersSame fdTimers
  have sTimers2 := timersSame expiry
  have sTimers : SameMem nominal.store out.store := sTimers1.1.trans sTimers2.1
  have rOut : Musl.CallsReady out.store := sTimers2.2.1 (sTimers1.2.1 hNom.sys.ready)
  have procOut : out.store.currentProcess? = nominal.store.currentProcess? :=
    sTimers2.2.2.trans sTimers1.2.2
  have hOut := heapHereSame init' hNom sTimers rOut procOut
  have bankOut := bytesKeptSame sTimers bankNom
  have frameOut := bytesKeptSame sTimers frameNom
  have modelOut := mappedModelSame sTimers modelNom
  have shutdownOut := exitReadsSame sTimers shutdownNom
  have tidOut : memLoad out.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
    (sTimers.load _ _).trans tidNom
  have bcOut := beforeChatSame sTimers bcNom
  have queuesNom (id : PipeId) : Llama2c.pipeBytes {s with external := nominal.store} id =
      Llama2c.pipeBytes {s with external := alloc.store} id := by
    obtain ⟨_, eq⟩ := frFin.eq; unfold Llama2c.pipeBytes KernelData.pipe?; rw [eq]
  have queuesOut (id : PipeId) : Llama2c.pipeBytes {s with external := out.store} id =
      Llama2c.pipeBytes {s with external := alloc.store} id := by
    have p1 : mid.store.pipes = nominal.store.pipes := timersPipes fdTimers
    have p2 : out.store.pipes = mid.store.pipes := timersPipes expiry
    have qEq : Llama2c.pipeBytes {s with external := out.store} id =
        Llama2c.pipeBytes {s with external := nominal.store} id := by
      unfold Llama2c.pipeBytes KernelData.pipe?; rw [p2, p1]
    exact qEq.trans (queuesNom id)
  have pipeNom : PipeFrame l {s with external := nominal.store} := by
    obtain ⟨b, eq⟩ := frFin.eq
    exact pipeFrameBacking stdioAlloc.endpoints (by
      have hb : nominal.store.backing = b := congrArg KernelData.backing eq
      rw [hb]; exact eq)
  have pipeOut : PipeFrame l {s with external := out.store} :=
    pipeFrameTimers expiry (pipeFrameTimers fdTimers pipeNom)
  have loadOutOffHead (p : Ptr) (bits : Nat) (lo : 0x416fa0 ≤ p.toNat)
      (hi : p.toNat + bits / 8 ≤ 0x416fa0 + 0x1220)
      (noHd : NumDisjoint (p, bits / 8) (ListAdd.head, 8)) :
      memLoad out.store p bits = memLoad alloc.store p bits :=
    (sTimers.load _ _).trans (lowOffHead p bits lo hi noHd)
  have repOut {p : Ptr} {kind : Musl.Stdio.FileKind} (old : FileRep alloc.store p kind)
      (pLo : 0x416fa0 ≤ p.toNat) (pHi : p.toNat + Musl.Stdio.fileBytes ≤ 0x4177c0) :
      FileRep out.store p kind :=
    old.words (sTimers.readable (frFin.readable old.readable))
      (sTimers.writable (frFin.writable old.writable))
      (sTimers.readable (frFin.readable old.bufRead))
      (sTimers.writable (frFin.writable old.bufWrite))
      (fun off bits mem => by
        obtain ⟨posB, fit⟩ := repWordsFit _ mem
        have pos := toNat_add_ofNat old.readable.1 (i := off) (by omega)
        exact loadOutOffHead _ _ (by rw [pos]; omega) (by rw [pos]; omega)
          (.inl (by change (p + BitVec.ofNat 64 off).toNat + bits / 8 ≤ 0x4177c0; rw [pos]; omega)))
  have kindTok : (a.wrap inner).kind = .tokenizer := by
    change a.kind = .tokenizer; simp [Fopen.Context.kind, aTok]
  have openedNom : Fdopen.Opened nominal.store fp 0 .tokenizer := by
    have hf := fin.file
    have wrapOld : (a.wrap inner).old = 0 := aOld
    rw [← fpEq, wrapOld, kindTok] at hf
    exact hf
  have openedOut : Fdopen.Opened out.store fp 0 .tokenizer :=
    openedAfterTimers openedNom sTimers.space sTimers.backing
  have staticApartOut : ∀ r ∈ ([(stdin, fileBytes), (stdout, fileBytes), (stderr, fileBytes),
      (0x4177c8, 8), (0x4177e0, 1032), (0x417c00, 1032)] : List Range),
      Apart out.store fp allocationBytes r.1 r.2 := by
    intro r hr
    have bounds : 0x416fa0 ≤ r.1.toNat ∧
        r.1.toNat + r.2 ≤ 0x416fa0 + 0x1220 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have fgn : FileHeap.Foreign (heapEnv l) r.1 r.2 := ⟨_, layout.dataSeg, bounds.1, bounds.2⟩
    exact hOut.window.injective.apart entire (Nat.le_trans bounds.2 (by decide))
      (Llama2c.Calls.alloc_foreign hOut.inv fpOwned fgn)
  have stdioV5 : PipeStdioInv l (FileHeap.owns J') [⟨fp, .tokenizer⟩] {s with external := out.store} := by
    obtain ⟨consumed, _, hInput⟩ := stdioAlloc.input
    refine ⟨repOut stdioAlloc.staticIn (by decide) (by decide),
      repOut stdioAlloc.staticOut (by decide) (by decide),
      repOut stdioAlloc.staticErr (by decide) (by decide), ?_,
      pipeOut, bcOut.lineBuffer,
      ⟨sTimers.readable (frFin.readable stdioAlloc.threads.1),
        (loadOutOffHead 0x417361 8 (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide)).trans stdioAlloc.threads.2⟩,
      ⟨sTimers.readable (frFin.readable stdioAlloc.locks.1),
        (loadOutOffHead 0x417363 8 (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide)).trans stdioAlloc.locks.2⟩,
      ⟨sTimers.readable (frFin.readable stdioAlloc.listLock.1),
        (loadOutOffHead 0x4177b8 32 (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide)).trans stdioAlloc.listLock.2⟩,
      ⟨sTimers.readable (frFin.readable stdioAlloc.listHead.1),
        sTimers.writable (frFin.writable stdioAlloc.listHead.2)⟩,
      ⟨openedOut.head, openedOut.prev, openedOut.next⟩,
      by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro pair hp
      have bounds : 0x416fa0 ≤ pair.1.toNat ∧
          pair.1.toNat + 8 ≤ 0x416fa0 + 0x1220 ∧
          NumDisjoint (pair.1, 8) (ListAdd.head, 8) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold NumDisjoint ListAdd.head <;> decide
      exact ⟨sTimers.readable (frFin.readable (stdioAlloc.references pair hp).1),
        (loadOutOffHead _ _ bounds.1 bounds.2.1 bounds.2.2).trans (stdioAlloc.references pair hp).2⟩
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact ⟨.inr rfl, fpOwned, openedOut.rep, descOut⟩
    · intro f hf g hg hne
      obtain rfl := List.mem_singleton.mp hf
      obtain rfl := List.mem_singleton.mp hg
      exact (hne rfl).elim
    · intro f hf r hr
      obtain rfl := List.mem_singleton.mp hf
      exact staticApartOut r hr
    · exact ⟨consumed, [], ⟨by rw [bcOut.empty]; simp, by simp, by simp⟩,
        by simpa [queuesOut] using hInput⟩
    · change (Llama2c.pipeBytes {s with external := out.store} l.ports.sink).length +
        ((field out.store stdout 40 64).toNat - (field out.store stdout 56 64).toNat) +
        ((field out.store stderr 40 64).toNat - (field out.store stderr 56 64).toNat) ≤ _
      rw [queuesOut,
        show field out.store stdout 40 64 = field alloc.store stdout 40 64 from
          loadOutOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide),
        show field out.store stdout 56 64 = field alloc.store stdout 56 64 from
          loadOutOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide),
        show field out.store stderr 40 64 = field alloc.store stderr 40 64 from
          loadOutOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide),
        show field out.store stderr 56 64 = field alloc.store stderr 56 64 from
          loadOutOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide)]
      exact stdioAlloc.budget
  have prOut : Pristine l {s with external := out.store} :=
    prAlloc.ofFields (queuesOut _) (queuesOut _) bcOut.empty (fun f hf off ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ho
      rcases hf with rfl | rfl <;> rcases ho with rfl | rfl <;>
        exact loadOutOffHead _ _ (by decide) (by decide) (by unfold NumDisjoint ListAdd.head; decide))
  exact ⟨hOut, bankOut, frameOut, modelOut, shutdownOut, tidOut, bcOut, stdioV5, prOut, openedOut⟩

/-! ###Heap outcome, `openPostCore`, `OpenInteriorReceipts`, and `openPostOf` -/

/-- The heap transition produced inside `fopen`: either `open` failed before
    calling `malloc` (`noMalloc`, leaving `J' = J`), or `__fdopen` ran
    `malloc(1264)` producing `J'` with `CallCharge (some 1264) ptr J J'`. -/
inductive OpenOutcomeHeap (l : Launch) (J J' : HeapState) (out : Fopen.Out) : Prop where
  | noMalloc (same : J' = J) (null : Llama2c.word out.values 0 = 0) : OpenOutcomeHeap l J J' out
  | malloced (base : J'.dataBase = J.dataBase)
      (charge : Budget.CallCharge (some allocationBytes) (Llama2c.word out.values 0) J J') :
      OpenOutcomeHeap l J J' out

private theorem freshFromAllocs {l entry H₀ ds J y v w k tables J' m'}
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    {fp : Ptr} (nz : fp ≠ 0) (inv' : HeapInv (heapEnv l) m' J')
    (allocs' : J'.allocs = (fp, allocationBytes) :: J.allocs) :
    ∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
      transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1 := by
  intro r hr hnew j hj
  rw [allocs'] at hr
  rcases List.mem_cons.mp hr with rfl | old
  · have hkeys := pointerKeys inv'
    rw [allocs', List.pairwise_cons] at hkeys
    have eqTf : transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j =
        transformerField y.machine.external (reg (atPrefix l entry) .rsp + 8 + 80) j := by
      let off := if j < 2 then 32 + 8 * j else if j < 9 then 48 + 8 * j else if j = 9 then 128 else 136 + 8 * (j - 10)
      have hoff : 80 + off + 64 / 8 ≤ 368 := by
        dsimp only [off]
        by_cases h1 : j < 2
        · simp [h1]; omega
        · by_cases h2 : j < 9
          · simp [h1, h2]; omega
          · by_cases h3 : j = 9
            · simp [h3]
            · simp [h1, h2, h3]; omega
      have addr : reg (atPrefix l entry) .rsp + 8 + 80 + BitVec.ofNat 64 off =
          (reg (atPrefix l entry) .rsp + 8) + BitVec.ofNat 64 (80 + off) := by
        rw [BitVec.ofNat_add]; bv_omega
      change memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80 + BitVec.ofNat 64 off) 64 =
        memLoad y.machine.external (reg (atPrefix l entry) .rsp + 8 + 80 + BitVec.ofNat 64 off) 64
      rw [addr]
      exact (FileHeap.fieldKept (p := reg (atPrefix l entry) .rsp + 8) (n := 368) (off := 80 + off) (bits := 64)
        e.frame.kept (by simp [frameKeep]) hoff).symm
    rw [eqTf]
    rcases e.frame.built.owns j hj with zero | ⟨n, owned⟩
    · exact fun eq => nz (eq.symm.trans zero)
    · exact (hkeys.1 _ owned).symm
  · exact e.frame.fresh r old hnew j hj

/-- `Fopen.TimerResult` indexed by the concrete post-malloc `HeapState` `J'`,
    so `openPostCoreWith` and `fopenWalkOutcome` share the exact same `J'`. -/
private inductive OpenTimerResultWith (a : Fopen.Context) (tid : Tid) (out : Fopen.Out) :
    HeapState → Prop where
  | denied (ev v m raw nominal)
      (reply : Fopen.TimerReply a tid ev raw m) (err : Musl.ErrorResult raw)
      (ax : Llama2c.word v 0 = raw) (saved : Fopen.Saved a.caller v)
      (zero : Llama2c.word out.values 0 = 0)
      (normFr : KeptBytes m nominal (Fopen.normRanges v m))
      (errno : memLoad nominal (Musl.errnoSlot (Fopen.spilled v m) (Llama2c.word v 53)) 32 = (-raw).setWidth 32)
      (expiry : TimersExpired nominal out.store) :
      OpenTimerResultWith a tid out a.H
  | opened {J'} (ev m v inner) (mid nominal : Fdopen.Out) {fdLog}
      (reply : Fopen.TimerReply a tid ev (Fopen.fd a.token) m)
      (saved : Fopen.Saved a.caller v)
      (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token)
      (actual : Fdopen.Outcome (a.wrap inner) nominal tid fdLog)
      (endAt : Fdopen.EndAt (a.wrap inner) nominal J')
      (fdTimers : TimersExpired nominal.store mid.store)
      (sameMid : mid = { nominal with store := mid.store })
      (nz : Llama2c.word mid.values 0 ≠ 0)
      (valEq : Llama2c.word out.values 0 = Llama2c.word mid.values 0)
      (expiry : TimersExpired mid.store out.store) :
      OpenTimerResultWith a tid out J'
  | failed {J'} (ev m v inner) (mid nominal : Fdopen.Out) {fdLog} (closeEv nomClose)
      (reply : Fopen.TimerReply a tid ev (Fopen.fd a.token) m)
      (saved : Fopen.Saved a.caller v)
      (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token)
      (actual : Fdopen.Outcome (a.wrap inner) nominal tid fdLog)
      (endAt : Fdopen.EndAt (a.wrap inner) nominal J')
      (fdTimers : TimersExpired nominal.store mid.store)
      (sameMid : mid = { nominal with store := mid.store })
      (zMid : Llama2c.word mid.values 0 = 0)
      (closed : Fopen.TimerClosed tid a.token closeEv mid.store nomClose)
      (zero : Llama2c.word out.values 0 = 0)
      (expiry : TimersExpired nomClose out.store) :
      OpenTimerResultWith a tid out J'

private theorem openTimerResultWith_of_timerResult {a tid out rs}
    (h : Fopen.TimerResult a tid out rs) : ∃ J', OpenTimerResultWith a tid out J' := by
  cases h with
  | denied reply err ax saved zero normFr errno expiry =>
    exact ⟨a.H, .denied _ _ _ _ _ reply err ax saved zero normFr errno expiry⟩
  | opened reply saved child childPost nz valEq expiry =>
    obtain ⟨nominal, actual, fdTimers, sameMid⟩ := childPost
    obtain ⟨J', endAt⟩ := actual.allocation
    exact ⟨J', .opened _ _ _ _ _ nominal reply saved child actual endAt fdTimers sameMid nz valEq expiry⟩
  | failed reply saved child childPost zMid closed zero expiry =>
    obtain ⟨nominal, actual, fdTimers, sameMid⟩ := childPost
    obtain ⟨J', endAt⟩ := actual.allocation
    exact ⟨J', .failed _ _ _ _ _ nominal _ _ reply saved child actual endAt fdTimers sameMid zMid closed zero expiry⟩

/-- A successful fopen returns a key minted by the nested FILE malloc. -/
theorem fopenResultFresh {a tid out rs}
    (post : (Fopen.timerSpec tid).post a out rs) (nz : Llama2c.word out.values 0 ≠ 0) :
    ∀ n, (Llama2c.word out.values 0, n) ∉ a.H.allocs := by
  obtain ⟨J', res⟩ := openTimerResultWith_of_timerResult post.2.2
  cases res with
  | denied => exact (nz (by assumption)).elim
  | failed => exact (nz (by assumption)).elim
  | opened ev m v inner mid nominal reply saved child actual endAt fdTimers sameMid nonzero valEq expiry =>
    have ptr : Llama2c.word out.values 0 = Llama2c.word nominal.values 0 := by rw [valEq, sameMid]
    obtain ⟨z, alloc, paid, retEq, failed | fin⟩ := endAt
    · exact (nz (ptr.trans failed.1)).elim
    have keys := pointerKeys paid.heap.inv
    rw [fin.allocs, List.pairwise_cons] at keys
    intro n old
    rw [ptr] at old
    exact (keys.1 _ old) rfl

private theorem openTimerResultWith_of_walkOutcome {l ds finish a out rs J'}
    (h : FopenWalkOutcome l ds finish a out rs J') : OpenTimerResultWith a l.tid out J' := by
  match J', h with
  | _, .denied (reply := reply) (bad := bad) (ax := ax) (saved := saved) (zero := zero)
      (normFr := normFr) (errno := errno) (expiry := expiry) .. =>
    exact .denied _ _ _ _ _ reply bad ax saved zero normFr errno expiry
  | _, .opened (reply := reply) (saved := saved) (child := child) (fdOutcome := fdOut)
      (endAt := endAt) (fdTimers := fdTimers) (sameMid := sameMid) (nz := nz)
      (valEq := valEq) (expiry := expiry) .. =>
    exact .opened _ _ _ _ _ _ reply saved child fdOut endAt fdTimers sameMid nz valEq expiry
  | _, .failed (reply := reply) (saved := saved) (child := child) (fdOutcome := fdOut)
      (endAt := endAt) (fdTimers := fdTimers) (sameMid := sameMid) (zMid := zMid)
      (closed := closed) (zero := zero) (expiry := expiry) .. =>
    exact .failed _ _ _ _ _ _ _ _ reply saved child fdOut endAt fdTimers sameMid zMid closed zero expiry

/-- Core postcondition of `fopen` indexed by the concrete post-malloc `HeapState` `J'`. -/
private theorem openPostCoreWith
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J J' : HeapState} {y : State image} {v w : Regs}
    {k : KernelData} {tables : Tables} {a : Fopen.Context}
    {y1 : State image} {out : Fopen.Out} (K : List Range)
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (shape : OpenContextShape l entry J y v w a)
    (hK : ∀ r ∈ K, InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r)
    (res : OpenTimerResultWith a l.tid out J') :
    OpenOutcomeHeap l J J' out ∧
      TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧
      (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 →
        Concrete.StdioInv l {y1.machine with external := out.store} J' ∧
        Pristine l {y1.machine with external := out.store} ∧
        ProvableZdr.Llama2c.CString out.store (reg (atPrefix l entry) .rsi) (Musl.Stdio.Formats.ascii "/t")) := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let outerRsp := S + 8 + 968
  let modelPtr := modelBase y.machine.external base
  let pPath := reg s₀ .rsi
  have outerEq : outerRsp = reg s₀ .rsp + 8 + 968 := rfl
  have cRsp : a.caller.rsp = outerRsp - 1056 := by
    rw [shape.rsp]; dsimp [outerRsp, S, s₀]; bv_omega
  have v4 : Llama2c.word v 4 = S - 72 := by
    have hsp : a.caller.rsp = Build.slot v := by
      rw [shape.caller]; exact e.args.stack
    have h1 : Build.slot v = Llama2c.word v 4 - 8 := rfl
    rw [h1] at hsp
    have h2 : Llama2c.word v 4 - 8 = S - 80 := hsp.symm.trans shape.rsp
    bv_omega
  have cMem : a.caller.mem = y.machine.external := congrArg Call.mem shape.caller
  have own0 := (e.frame.built.owns 9 (by decide)).resolve_left e.frame.built.classifier
  obtain ⟨n9, owned9⟩ := own0
  have initJ : J.ctx.initDone ≠ 0 := Llama2c.Calls.initOfAlloc e.frame.heap.inv owned9
  obtain ⟨stdioY0, prY0⟩ := stdioAndPristineOnY e v4 shape.obj
  have pathY : ProvableZdr.Llama2c.CString y.machine.external pPath (Musl.Stdio.Formats.ascii "/t") :=
    pathOnY e v4 shape.obj
  have pipeY1 : PipeFrame l {y1.machine with external := y.machine.external} :=
    pipeFrameBacking stdioY0.endpoints rfl
  have stdioY : Concrete.StdioInv l {y1.machine with external := y.machine.external} J :=
    stdioSame (SameMem.refl y.machine.external) pipeY1 (fun _ _ => rfl) stdioY0
  have prY : Pristine l {y1.machine with external := y.machine.external} :=
    pristineSame (SameMem.refl y.machine.external) (fun _ _ => rfl) prY0
  have reqFr : KeptBytes y.machine.external (Fopen.input a.caller)
      (StackWords.ranges a.caller (OpenEntry.requestSpills a.caller)) :=
    cMem ▸ StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  have reqKind : ∀ x ∈ StackWords.ranges a.caller (OpenEntry.requestSpills a.caller),
      FopenWriteKind outerRsp false false none x := by
    intro x hx
    obtain ⟨j, hlo, hhi, rfl⟩ := requestSpills_slots a.caller x hx
    exact .inl ⟨1056 + j, by omega, by omega, by rw [cRsp, BitVec.sub_sub, BitVec.ofNat_add]; rfl⟩
  obtain ⟨hIn, bankIn, frameIn, modelIn, shutIn, tidIn, bcIn, stdioIn, prIn⟩ :=
    keptBandStep (s := y1.machine) outerEq initJ e.frame.heap e.frame.layout shape.argvHigh
      e.frame.built.mapping e.frame.shutdown e.frame.tid e.frame.beforeChat
      stdioY prY reqFr reqKind
  have pathIn : ProvableZdr.Llama2c.CString (Fopen.input a.caller) pPath (Musl.Stdio.Formats.ascii "/t") :=
    pathBandStep e.frame.heap.window e.frame.layout.stackBase e.files.path.2.2.2.2.1 pathY reqFr reqKind
  cases res with
  | denied ev v_ m _ nominal reply _ _ saved zero normFr _ expiry =>
    have sRep := timerReplySame reply
    have pRep : PipeFrame l {y1.machine with external := m} :=
      pipeFrameTimerReply shape.token reply (cMem.symm ▸ stdioY.endpoints)
    have qRep : ∀ id, id ∈ [l.ports.source, l.ports.sink] →
        Llama2c.pipeBytes {y1.machine with external := m} id =
        Llama2c.pipeBytes {y1.machine with external := Fopen.input a.caller} id := by
      intro id _
      obtain ⟨start, exp_, ph1⟩ := reply.before
      obtain ⟨k_, ret_, ph2⟩ := reply.result
      have pExp : start.pipes = (Fopen.input a.caller).pipes := timersPipes exp_
      have p1 : ev.1.external.pipes = start.pipes := phasePipes ph1
      have pRet : k_.pipes = ev.1.external.pipes := by
        rcases ret_ with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl
      have p2 : m.pipes = k_.pipes := phasePipes ph2
      unfold Llama2c.pipeBytes KernelData.pipe?; rw [p2, pRet, p1, pExp]
    have hM := heapHereSame initJ hIn sRep.1 (sRep.2.1 hIn.sys.ready) sRep.2.2
    have bankM := bytesKeptSame sRep.1 bankIn
    have frameM := bytesKeptSame sRep.1 frameIn
    have modelM := mappedModelSame sRep.1 modelIn
    have shutM := exitReadsSame sRep.1 shutIn
    have tidM : memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := (sRep.1.load _ _).trans tidIn
    have bcM := beforeChatSame sRep.1 bcIn
    have stdioM := stdioSame sRep.1 pRep qRep stdioIn
    have prM := pristineSame sRep.1 qRep prIn
    have vSp : Llama2c.word v_ 4 = outerRsp - 1096 := by
      rw [saved.sp]; unfold StackWords.slot; rw [cRsp]
      change (outerRsp - 1056) - BitVec.ofNat 64 (8 * 5) = outerRsp - 1096; bv_omega
    have vFs : Llama2c.word v_ 53 = 0x418078 := by
      have hfs : Llama2c.word v_ 53 = Llama2c.word a.caller.args 53 := by
        have := congrArg Prod.fst saved.ctrl
        exact this
      rw [hfs, shape.caller]; exact shape.fs
    have errnoEq : Musl.errnoSlot (Fopen.spilled v_ m) (Llama2c.word v_ 53) = errnoAddr 0x418078 := by
      unfold Musl.errnoSlot errnoAddr
      rw [vFs]
      have spLoad : memLoad (Fopen.spilled v_ m) 0x418078 64 = memLoad m 0x418078 64 := by
        apply (KeptBytes.store m (Llama2c.word v_ 4 - 8) Fopen.normPC).load (by decide)
        intro x hx; obtain rfl := List.mem_singleton.mp hx
        have eq1 : Llama2c.word v_ 4 - 8 = outerRsp - 1104 := by rw [vSp]; bv_omega
        have at1 : (Llama2c.word v_ 4 - 8).toNat = outerRsp.toNat - 1104 := by
          rw [eq1]; exact hM.window.at_ (k := 1104) (by decide)
        have floor : 0x419000 ≤ outerRsp.toNat - 32712 := e.frame.layout.stackBase
        have := hM.window.low; have := hM.window.high
        exact hM.window.injective.apart (by decide) (by rw [at1]; omega)
          (.inl (by change 0x418078 + 8 ≤ (Llama2c.word v_ 4 - 8).toNat; rw [at1]; omega))
      rw [spLoad, hM.errno.2.1]
    have normKind : ∀ x ∈ Fopen.normRanges v_ m, FopenWriteKind outerRsp true false none x := by
      intro x hx
      simp only [Fopen.normRanges, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact .inl ⟨1104, by decide, by decide, congrArg (·, 8) (by rw [vSp]; bv_omega)⟩
      · exact .inl ⟨1120, by decide, by decide, congrArg (·, 8) (by rw [vSp]; bv_omega)⟩
      · exact .inl ⟨1136, by decide, by decide, congrArg (·, 8) (by rw [vSp]; bv_omega)⟩
      · exact .inr (.inl ⟨rfl, by rw [errnoEq]⟩)
    obtain ⟨hNom, bankNom, frameNom, modelNom, shutNom, tidNom, bcNom, stdioNom, prNom⟩ :=
      keptBandStep (s := y1.machine) outerEq initJ hM e.frame.layout shape.argvHigh
        modelM shutM tidM bcM stdioM prM normFr normKind
    have sExp := timersSame expiry
    have pOut := pipeFrameTimers expiry stdioNom.endpoints
    have qOut : ∀ id, id ∈ [l.ports.source, l.ports.sink] →
        Llama2c.pipeBytes {y1.machine with external := out.store} id =
        Llama2c.pipeBytes {y1.machine with external := nominal} id := by
      intro id _
      have pEq : out.store.pipes = nominal.pipes := timersPipes expiry
      unfold Llama2c.pipeBytes KernelData.pipe?; rw [pEq]
    have hOut := heapHereSame initJ hNom sExp.1 (sExp.2.1 hNom.sys.ready) sExp.2.2
    have bankOut := bytesKeptSame sExp.1 (fun r hr i hi => (bankNom r hr i hi).trans (bankM r hr i hi))
    have frameOut := bytesKeptSame sExp.1 (fun r hr i hi => (frameNom r hr i hi).trans (frameM r hr i hi))
    have modelOut := mappedModelSame sExp.1 modelNom
    have shutOut := exitReadsSame sExp.1 shutNom
    have tidOut : memLoad out.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := (sExp.1.load _ _).trans tidNom
    have bcOut := beforeChatSame sExp.1 bcNom
    have stdioOut := stdioSame sExp.1 pOut qOut stdioNom
    have prOut := pristineSame sExp.1 qOut prNom
    have pathOut := pathSame sExp.1 (pathBandStep hM.window e.frame.layout.stackBase e.files.path.2.2.2.2.1
      (pathSame sRep.1 pathIn) normFr normKind)
    have desc3M : DescriptorIs m 3 (.file l.ports.model) :=
      descriptorAfterTimerReply reply (.inl ⟨l.ports.model, rfl⟩) (cMem ▸ e.frame.built.descriptor)
    have desc3Nom : DescriptorIs nominal 3 (.file l.ports.model) := by
      obtain ⟨_, eq⟩ := normFr.eq; rw [eq]; exact desc3M
    have desc3Out : DescriptorIs out.store 3 (.file l.ports.model) := by
      obtain ⟨tbl, ent, f_, sel, atFd, found, targ⟩ := desc3Nom
      exact ⟨tbl, ent, f_, (expiredSelection expiry).1.trans sel, atFd,
        expiredRegular expiry found targ, targ⟩
    obtain ⟨tokMem, keptK⟩ := tokMemFromKept e shape.top hK hOut bankOut frameOut modelOut
      desc3Out (fun _ hr => hr) shutOut tidOut bcOut
    rw [shape.heap]
    exact ⟨.noMalloc rfl zero, tokMem, keptK, fun _ hr => hr, e.frame.fresh, initJ,
      fun nz => (nz zero).elim, fun _ => ⟨stdioOut, prOut, pathOut⟩⟩
  | opened ev m v_ inner mid nominal reply saved child actual endAt fdTimers sameMid nz valEq expiry =>
    have sRep := timerReplySame reply
    have pRep : PipeFrame l {y1.machine with external := m} :=
      pipeFrameTimerReply shape.token reply (cMem.symm ▸ stdioY.endpoints)
    have qRep : ∀ id, id ∈ [l.ports.source, l.ports.sink] →
        Llama2c.pipeBytes {y1.machine with external := m} id =
        Llama2c.pipeBytes {y1.machine with external := Fopen.input a.caller} id := by
      intro id _
      obtain ⟨start, exp_, ph1⟩ := reply.before
      obtain ⟨k_, ret_, ph2⟩ := reply.result
      have pExp : start.pipes = (Fopen.input a.caller).pipes := timersPipes exp_
      have p1 : ev.1.external.pipes = start.pipes := phasePipes ph1
      have pRet : k_.pipes = ev.1.external.pipes := by
        rcases ret_ with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl
      have p2 : m.pipes = k_.pipes := phasePipes ph2
      unfold Llama2c.pipeBytes KernelData.pipe?; rw [p2, pRet, p1, pExp]
    have hM := heapHereSame initJ hIn sRep.1 (sRep.2.1 hIn.sys.ready) sRep.2.2
    have bankM := bytesKeptSame sRep.1 bankIn
    have frameM := bytesKeptSame sRep.1 frameIn
    have modelM := mappedModelSame sRep.1 modelIn
    have shutM := exitReadsSame sRep.1 shutIn
    have tidM : memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := (sRep.1.load _ _).trans tidIn
    have bcM := beforeChatSame sRep.1 bcIn
    have stdioM := stdioSame sRep.1 pRep qRep stdioIn
    have prM := pristineSame sRep.1 qRep prIn
    have vSp : Llama2c.word v_ 4 = outerRsp - 1096 := by
      rw [saved.sp]; unfold StackWords.slot; rw [cRsp]
      change (outerRsp - 1056) - BitVec.ofNat 64 (8 * 5) = outerRsp - 1096; bv_omega
    have childFr : KeptBytes m inner.mem (Fopen.childWrites a.caller v_) := child.frame
    have childKind : ∀ x ∈ Fopen.childWrites a.caller v_, FopenWriteKind outerRsp false false none x := by
      intro x hx
      simp only [Fopen.childWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .inl ⟨1104, by decide, by decide, congrArg (·, 8) (by rw [vSp]; bv_omega)⟩
      · exact .inl ⟨1104, by decide, by decide, congrArg (·, 8) (by
          unfold StackWords.slot; rw [cRsp]
          change (outerRsp - 1056) - BitVec.ofNat 64 (8 * 6) = outerRsp - 1104; bv_omega)⟩
    obtain ⟨hCh, bankCh, frameCh, modelCh, shutCh, tidCh, bcCh, stdioCh, prCh⟩ :=
      keptBandStep (s := y1.machine) outerEq initJ hM e.frame.layout shape.argvHigh
        modelM shutM tidM bcM stdioM prM childFr childKind
    have innerSp : inner.rsp = outerRsp - 1104 := by
      rw [child.sp]; unfold StackWords.slot; rw [cRsp]
      change (outerRsp - 1056) - BitVec.ofNat 64 (8 * 6) = outerRsp - 1104; bv_omega
    have preFr : KeptBytes inner.mem (OpenEntry.callMem inner true)
        (StackWords.ranges inner (OpenEntry.callSpills inner true)) := Fdopen.prefixFrame inner
    have preKind : ∀ x ∈ StackWords.ranges inner (OpenEntry.callSpills inner true),
        FopenWriteKind outerRsp false false none x := by
      intro x hx
      obtain ⟨j, hlo, hhi, rfl⟩ := callSpills_slots inner x hx
      exact .inl ⟨1104 + j, by omega, by omega, by rw [innerSp, BitVec.sub_sub, BitVec.ofNat_add]; rfl⟩
    obtain ⟨hPre, bankPre, framePre, modelPre, shutPre, tidPre, bcPre, stdioPre, prPre⟩ :=
      keptBandStep (s := y1.machine) outerEq initJ hCh e.frame.layout shape.argvHigh
        modelCh shutCh tidCh bcCh stdioCh prCh preFr preKind
    obtain ⟨z, alloc, A, retEq, failedAlloc | fin⟩ := endAt
    · have midAx : Llama2c.word mid.values 0 = Llama2c.word nominal.values 0 := by rw [sameMid]
      exact (nz (midAx.trans failedAlloc.1)).elim
    let hc := (a.wrap inner).heap z
    have hcMem : hc.call.mem = OpenEntry.callMem inner true := rfl
    have hcE : hc.E = heapEnv l := shape.env
    have hcH : hc.H = J := shape.heap
    have hcTp : hc.tp = 0x418078 := shape.tp
    have hcKeep : hc.keep = a.keep := rfl
    have hWrapH : (a.wrap inner).H = J := shape.heap
    have fpEqVal : Llama2c.word out.values 0 = Llama2c.word nominal.values 0 := by rw [valEq, sameMid]
    have fpNz : Llama2c.word nominal.values 0 ≠ 0 := fpEqVal ▸ (valEq ▸ nz)
    have own9' : (ProvableZdr.Llama2c.Main.Cleanup.transformerField y.machine.external (base + 80) 9, n9) ∈ J'.allocs := by
      rw [fin.allocs, hWrapH]; exact List.mem_cons_of_mem _ owned9
    have invPreHc : HeapInv hc.E hc.call.mem hc.H := by rw [hcE, hcH, hcMem]; exact hPre.inv
    have invAlloc : HeapInv (heapEnv l) alloc.store J' := hcE ▸ A.heap.inv
    have tpForeign : FileHeap.Foreign (heapEnv l) 0x418078 8 := ⟨_, e.frame.layout.dataSeg, by decide, by decide⟩
    have errnoForeign : FileHeap.Foreign (heapEnv l) (errnoAddr 0x418078) 4 := ⟨_, e.frame.layout.dataSeg, by decide, by decide⟩
    have hAlloc : HeapHere (heapEnv l) J' 0x418078 (frameKeep s₀) alloc.store outerRsp 32712 56 :=
      ⟨Llama2c.Calls.windowAfter A.heap invPreHc
          (hcE.symm ▸ e.frame.layout.codeEq) (hcE.symm ▸ e.frame.layout.instructions)
          (hcMem.symm ▸ hPre.window) (hcE.symm ▸ e.frame.layout.stackForeign),
       invAlloc, A.heap.sys, hcE ▸ hcTp ▸ A.heap.errno, hPre.tpOut,
       Llama2c.ReadCheckpoint.foreignOff hPre.stackOff invAlloc e.frame.layout.stackForeign,
       Llama2c.ReadCheckpoint.foreignOff hPre.tpOff invAlloc tpForeign,
       Llama2c.ReadCheckpoint.foreignOff hPre.errnoOff invAlloc errnoForeign,
       fun cold => (Llama2c.Calls.initOfAlloc invAlloc own9' cold).elim,
       fun x hx => ⟨(A.heap.keepAfterAtLeastOne x (shape.frame x hx)).1, (hPre.keepOff x hx).2⟩,
       fun x hx => (A.heap.keepAfterAtLeastOne x (shape.frame x hx)).2⟩
    have hcSp : hc.call.rsp = outerRsp - 1152 := by
      have atCall : hc.call.rsp = Fdopen.childSlot inner := A.live.stack
      rw [atCall]; change inner.rsp - 48 = _; rw [innerSp]; bv_omega
    have scratchFloor : 0x4180ac ≤ (scratchBase hc).toNat := by
      have eqSc : scratchBase hc = outerRsp - 2176 := by
        unfold scratchBase stackScratch; rw [hcSp]; bv_omega
      have atSc : (outerRsp - 2176).toNat = outerRsp.toNat - 2176 := hPre.window.at_ (k := 2176) (by decide)
      rw [eqSc, atSc]
      have fl : 0x419000 ≤ outerRsp.toNat - 32712 := e.frame.layout.stackBase
      omega
    have hcCur : hc.call.mem.current = some l.tid := by
      obtain ⟨k_, ret_, ph2⟩ := reply.result
      have mCur : m.current = some l.tid := ph2.current.trans ((Fopen.memory ret_).1.trans reply.current)
      obtain ⟨_, eq1⟩ := childFr.eq; obtain ⟨_, eq2⟩ := preFr.eq
      rw [hcMem, eq2, eq1]; exact mCur
    have pipeAlloc : PipeFrame l {y1.machine with external := alloc.store} :=
      pipeFrameHeap hcCur A.heap (hcMem.symm ▸ stdioPre.endpoints)
    obtain ⟨stdioAlloc, prAlloc, bcAlloc⟩ := tableStdio (s := {y1.machine with external := hc.call.mem})
      (z := {y1.machine with external := alloc.store})
      (hcH ▸ hcMem ▸ stdioPre) (hcMem ▸ prPre) (hcMem ▸ bcPre) invPreHc A.heap
      hcE hcTp rfl rfl (Nat.le_trans (by decide) scratchFloor) shape.statics pipeAlloc
    have layoutHc : Llama2c.ReadCheckpoint.StdioLayout hc.E hc.tp outerRsp 32712 56 := by
      rw [hcE, hcTp]; exact e.frame.layout
    obtain ⟨shutAlloc, tidAlloc⟩ := tableExitAfter invPreHc A.heap layoutHc scratchFloor
      (hcMem ▸ shutPre) (hcMem ▸ tidPre)
    have modelAlloc : MappedModel l J' alloc.store modelPtr :=
      mappingAfterTable (hcH ▸ hcMem ▸ modelPre) shape.model A.heap
    have bankAlloc : BytesKept y.machine.external alloc.store [(S - 80, 1112)] := fun r hr i hi => by
      obtain rfl := List.mem_singleton.mp hr
      have s1 := A.heap.keep (S - 80, 1112) shape.bank i hi
      rw [hcMem] at s1
      exact s1.trans ((bankPre _ List.mem_cons_self i hi).trans
        ((bankCh _ List.mem_cons_self i hi).trans (bankM _ List.mem_cons_self i hi)))
    have frameAlloc : BytesKept y.machine.external alloc.store (frameKeep s₀) := fun r hr i hi => by
      have s1 := A.heap.keep r (shape.frame r hr) i hi
      rw [hcMem] at s1
      exact s1.trans ((framePre r hr i hi).trans ((frameCh r hr i hi).trans (frameM r hr i hi)))
    have allocSp : Llama2c.word alloc.values 4 = outerRsp - 1144 := by
      rw [A.heap.returns.2.1, hcSp]; bv_omega
    obtain ⟨tbl0, htbl0⟩ : ∃ tbl0, a.caller.mem.currentFileTable? = some tbl0 := by
      obtain ⟨tbl0, _, _, hsel, _, _, _⟩ := e.frame.built.descriptor
      exact ⟨tbl0, cMem.symm ▸ hsel⟩
    have atM : File.At m l.ports.tokenizer 0 := shape.tokenizer ▸ fileAtAfterTimerReply shape.token reply htbl0
    have atAlloc : File.At alloc.store l.ports.tokenizer 0 :=
      ((atM.kept childFr).kept preFr).afterHeap A.heap.frame
    have desc4Out : DescriptorIs out.store 4 (.file l.ports.tokenizer) := by
      obtain ⟨tbl, entry_, opened_, selected, atFd, found, target⟩ := actual.2.2.1
      have fdEq : (a.wrap inner).kind.fd = 4 := by
        change a.kind.fd = 4; simp [Fopen.Context.kind, shape.token, Musl.Stdio.FileKind.fd]
      have inoEq : (a.wrap inner).inode = l.ports.tokenizer := by
        change a.inode = l.ports.tokenizer; simp [Fopen.Context.inode, shape.token, shape.tokenizer]
      rw [fdEq] at atFd; rw [inoEq] at target
      exact ⟨tbl, entry_, opened_,
        (expiredSelection expiry).1.trans ((expiredSelection fdTimers).1.trans selected),
        atFd, expiredRegular expiry (expiredRegular fdTimers found target) target, target⟩
    obtain ⟨hOut, bankFin, frameFin, modelOut, shutOut, tidOut, bcOut, stdioV5Out, prOut, openedOut⟩ :=
      afterFdopenFinished (s := y1.machine) outerEq (Llama2c.word out.values 0) fpEqVal
        shape.old shape.token shape.env innerSp allocSp shape.argvHigh e.frame.layout
        hAlloc modelAlloc shutAlloc tidAlloc stdioAlloc prAlloc bcAlloc fin fdTimers expiry desc4Out
    have atOut : File.At out.store l.ports.tokenizer 0 := by
      obtain ⟨_, frFin, _⟩ := fin.frame
      exact fileAtTimers expiry (fileAtTimers fdTimers (atAlloc.kept frFin))
    have bankOut : BytesKept y.machine.external out.store [(S - 80, 1112)] :=
      fun r hr i hi => (bankFin r hr i hi).trans (bankAlloc r hr i hi)
    have frameOut : BytesKept y.machine.external out.store (frameKeep s₀) :=
      fun r hr i hi => (frameFin r hr i hi).trans (frameAlloc r hr i hi)
    have desc3M : DescriptorIs m 3 (.file l.ports.model) :=
      descriptorAfterTimerReply reply (.inl ⟨l.ports.model, rfl⟩) (cMem ▸ e.frame.built.descriptor)
    have desc3Pre : DescriptorIs hc.call.mem 3 (.file l.ports.model) := by
      obtain ⟨_, eq1⟩ := childFr.eq
      obtain ⟨_, eq2⟩ := preFr.eq
      rw [hcMem, eq2, eq1]; exact desc3M
    have desc3Alloc : DescriptorIs alloc.store 3 (.file l.ports.model) :=
      FileHeap.descriptors A.heap.frame 3 (.inl ⟨l.ports.model, rfl⟩) desc3Pre
    have desc3Nom : DescriptorIs nominal.store 3 (.file l.ports.model) := by
      obtain ⟨_, frFin, _⟩ := fin.frame
      obtain ⟨_, eq⟩ := frFin.eq
      rw [eq]; exact desc3Alloc
    have desc3Out : DescriptorIs out.store 3 (.file l.ports.model) := by
      obtain ⟨tbl, ent, f_, sel, atFd, found, targ⟩ := desc3Nom
      exact ⟨tbl, ent, f_,
        (expiredSelection expiry).1.trans ((expiredSelection fdTimers).1.trans sel),
        atFd, expiredRegular expiry (expiredRegular fdTimers found targ) targ, targ⟩
    have subAllocs : ∀ r ∈ J.allocs, r ∈ J'.allocs := by
      intro r hr; rw [fin.allocs, hWrapH]; exact List.mem_cons_of_mem _ hr
    have charge : Budget.CallCharge (some allocationBytes) (Llama2c.word out.values 0) J J' := by
      have ch := A.heap.charge
      have sz : (Llama2c.word z 7).toNat = allocationBytes := by rw [A.live.di]; rfl
      change Budget.CallCharge (some (Llama2c.word z 7).toNat) (Llama2c.word alloc.values 0) hc.H J' at ch
      rw [sz, hcH, retEq, ← fpEqVal] at ch
      exact ch
    have dataBaseEq : J'.dataBase = J.dataBase := hcH ▸ A.heap.dataBase
    obtain ⟨tokMem, keptK⟩ := tokMemFromKept e shape.top hK hOut bankOut frameOut modelOut
      desc3Out subAllocs shutOut tidOut bcOut
    have fresh' := freshFromAllocs e (fpEqVal.symm ▸ fpNz) hOut.inv (fpEqVal ▸ hWrapH ▸ fin.allocs)
    have init' : J'.ctx.initDone ≠ 0 := Llama2c.Calls.initOfAlloc hOut.inv (fpEqVal ▸ fin.owned)
    have acct3 : FrontAccount l J' 3 := e.account.step (by decide) charge dataBaseEq
    have cursor0 : File.Cursor out.store (Llama2c.word out.values 0) l.ports.tokenizer Spec.Llama2c.tokBytes.toList 0 0 :=
      ⟨atOut, Nat.zero_le _, by decide, by rw [openedOut.rpos]; decide,
        by rw [openedOut.rpos, openedOut.rend]; rfl, fun i hi => by omega⟩
    exact ⟨.malloced dataBaseEq charge, tokMem, keptK, subAllocs, fresh', init',
      fun _ => ⟨acct3, ⟨stdioV5Out, ⟨0, cursor0⟩, prOut⟩⟩,
      fun hz => (fpNz (fpEqVal.symm.trans hz)).elim⟩
  | failed ev m v_ inner mid nominal closeEv nomClose reply saved child actual endAt fdTimers sameMid zMid closed zero expiry =>
    have sRep := timerReplySame reply
    have pRep : PipeFrame l {y1.machine with external := m} :=
      pipeFrameTimerReply shape.token reply (cMem.symm ▸ stdioY.endpoints)
    have qRep : ∀ id, id ∈ [l.ports.source, l.ports.sink] →
        Llama2c.pipeBytes {y1.machine with external := m} id =
        Llama2c.pipeBytes {y1.machine with external := Fopen.input a.caller} id := by
      intro id _
      obtain ⟨start, exp_, ph1⟩ := reply.before
      obtain ⟨k_, ret_, ph2⟩ := reply.result
      have pExp : start.pipes = (Fopen.input a.caller).pipes := timersPipes exp_
      have p1 : ev.1.external.pipes = start.pipes := phasePipes ph1
      have pRet : k_.pipes = ev.1.external.pipes := by
        rcases ret_ with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl
      have p2 : m.pipes = k_.pipes := phasePipes ph2
      unfold Llama2c.pipeBytes KernelData.pipe?; rw [p2, pRet, p1, pExp]
    have hM := heapHereSame initJ hIn sRep.1 (sRep.2.1 hIn.sys.ready) sRep.2.2
    have bankM := bytesKeptSame sRep.1 bankIn
    have frameM := bytesKeptSame sRep.1 frameIn
    have modelM := mappedModelSame sRep.1 modelIn
    have shutM := exitReadsSame sRep.1 shutIn
    have tidM : memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := (sRep.1.load _ _).trans tidIn
    have bcM := beforeChatSame sRep.1 bcIn
    have stdioM := stdioSame sRep.1 pRep qRep stdioIn
    have prM := pristineSame sRep.1 qRep prIn
    have vSp : Llama2c.word v_ 4 = outerRsp - 1096 := by
      rw [saved.sp]; unfold StackWords.slot; rw [cRsp]
      change (outerRsp - 1056) - BitVec.ofNat 64 (8 * 5) = outerRsp - 1096; bv_omega
    have childFr : KeptBytes m inner.mem (Fopen.childWrites a.caller v_) := child.frame
    have childKind : ∀ x ∈ Fopen.childWrites a.caller v_, FopenWriteKind outerRsp false false none x := by
      intro x hx
      simp only [Fopen.childWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .inl ⟨1104, by decide, by decide, congrArg (·, 8) (by rw [vSp]; bv_omega)⟩
      · exact .inl ⟨1104, by decide, by decide, congrArg (·, 8) (by
          unfold StackWords.slot; rw [cRsp]
          change (outerRsp - 1056) - BitVec.ofNat 64 (8 * 6) = outerRsp - 1104; bv_omega)⟩
    obtain ⟨hCh, bankCh, frameCh, modelCh, shutCh, tidCh, bcCh, stdioCh, prCh⟩ :=
      keptBandStep (s := y1.machine) outerEq initJ hM e.frame.layout shape.argvHigh
        modelM shutM tidM bcM stdioM prM childFr childKind
    have innerSp : inner.rsp = outerRsp - 1104 := by
      rw [child.sp]; unfold StackWords.slot; rw [cRsp]
      change (outerRsp - 1056) - BitVec.ofNat 64 (8 * 6) = outerRsp - 1104; bv_omega
    have preFr : KeptBytes inner.mem (OpenEntry.callMem inner true)
        (StackWords.ranges inner (OpenEntry.callSpills inner true)) := Fdopen.prefixFrame inner
    have preKind : ∀ x ∈ StackWords.ranges inner (OpenEntry.callSpills inner true),
        FopenWriteKind outerRsp false false none x := by
      intro x hx
      obtain ⟨j, hlo, hhi, rfl⟩ := callSpills_slots inner x hx
      exact .inl ⟨1104 + j, by omega, by omega, by rw [innerSp, BitVec.sub_sub, BitVec.ofNat_add]; rfl⟩
    obtain ⟨hPre, bankPre, framePre, modelPre, shutPre, tidPre, bcPre, stdioPre, prPre⟩ :=
      keptBandStep (s := y1.machine) outerEq initJ hCh e.frame.layout shape.argvHigh
        modelCh shutCh tidCh bcCh stdioCh prCh preFr preKind
    obtain ⟨z, alloc, A, retEq, failedAlloc | fin⟩ := endAt
    · let hc := (a.wrap inner).heap z
      have hcMem : hc.call.mem = OpenEntry.callMem inner true := rfl
      have hcE : hc.E = heapEnv l := shape.env
      have hcH : hc.H = J := shape.heap
      have hcTp : hc.tp = 0x418078 := shape.tp
      have allocsEq : J'.allocs = J.allocs := hcH ▸ failedAlloc.2.1
      have own9' : (ProvableZdr.Llama2c.Main.Cleanup.transformerField y.machine.external (base + 80) 9, n9) ∈ J'.allocs :=
        allocsEq ▸ owned9
      have invPreHc : HeapInv hc.E hc.call.mem hc.H := by rw [hcE, hcH, hcMem]; exact hPre.inv
      have invAlloc : HeapInv (heapEnv l) alloc.store J' := hcE ▸ A.heap.inv
      have tpForeign : FileHeap.Foreign (heapEnv l) 0x418078 8 := ⟨_, e.frame.layout.dataSeg, by decide, by decide⟩
      have errnoForeign : FileHeap.Foreign (heapEnv l) (errnoAddr 0x418078) 4 := ⟨_, e.frame.layout.dataSeg, by decide, by decide⟩
      have hAlloc : HeapHere (heapEnv l) J' 0x418078 (frameKeep s₀) alloc.store outerRsp 32712 56 :=
        ⟨Llama2c.Calls.windowAfter A.heap invPreHc
            (hcE.symm ▸ e.frame.layout.codeEq) (hcE.symm ▸ e.frame.layout.instructions)
            (hcMem.symm ▸ hPre.window) (hcE.symm ▸ e.frame.layout.stackForeign),
         invAlloc, A.heap.sys, hcE ▸ hcTp ▸ A.heap.errno, hPre.tpOut,
         Llama2c.ReadCheckpoint.foreignOff hPre.stackOff invAlloc e.frame.layout.stackForeign,
         Llama2c.ReadCheckpoint.foreignOff hPre.tpOff invAlloc tpForeign,
         Llama2c.ReadCheckpoint.foreignOff hPre.errnoOff invAlloc errnoForeign,
         fun cold => (Llama2c.Calls.initOfAlloc invAlloc own9' cold).elim,
         fun x hx => ⟨(A.heap.keepAfterAtLeastOne x (shape.frame x hx)).1, (hPre.keepOff x hx).2⟩,
         fun x hx => (A.heap.keepAfterAtLeastOne x (shape.frame x hx)).2⟩
      have hcSp : hc.call.rsp = outerRsp - 1152 := by
        have atCall : hc.call.rsp = Fdopen.childSlot inner := A.live.stack
        rw [atCall]; change inner.rsp - 48 = _; rw [innerSp]; bv_omega
      have scratchFloor : 0x4180ac ≤ (scratchBase hc).toNat := by
        have eqSc : scratchBase hc = outerRsp - 2176 := by unfold scratchBase stackScratch; rw [hcSp]; bv_omega
        have atSc : (outerRsp - 2176).toNat = outerRsp.toNat - 2176 := hPre.window.at_ (k := 2176) (by decide)
        rw [eqSc, atSc]; have fl : 0x419000 ≤ outerRsp.toNat - 32712 := e.frame.layout.stackBase; omega
      have hcCur : hc.call.mem.current = some l.tid := by
        obtain ⟨k_, ret_, ph2⟩ := reply.result
        have mCur : m.current = some l.tid := ph2.current.trans ((Fopen.memory ret_).1.trans reply.current)
        obtain ⟨_, eq1⟩ := childFr.eq; obtain ⟨_, eq2⟩ := preFr.eq
        rw [hcMem, eq2, eq1]; exact mCur
      have pipeAlloc : PipeFrame l {y1.machine with external := alloc.store} :=
        pipeFrameHeap hcCur A.heap (hcMem.symm ▸ stdioPre.endpoints)
      obtain ⟨stdioAlloc, prAlloc, bcAlloc⟩ := tableStdio (s := {y1.machine with external := hc.call.mem})
        (z := {y1.machine with external := alloc.store})
        (hcH ▸ hcMem ▸ stdioPre) (hcMem ▸ prPre) (hcMem ▸ bcPre) invPreHc A.heap
        hcE hcTp rfl rfl (Nat.le_trans (by decide) scratchFloor) shape.statics pipeAlloc
      have layoutHc : Llama2c.ReadCheckpoint.StdioLayout hc.E hc.tp outerRsp 32712 56 := by
        rw [hcE, hcTp]; exact e.frame.layout
      obtain ⟨shutAlloc, tidAlloc⟩ := tableExitAfter invPreHc A.heap layoutHc scratchFloor
        (hcMem ▸ shutPre) (hcMem ▸ tidPre)
      have modelAlloc : MappedModel l J' alloc.store modelPtr :=
        mappingAfterTable (hcH ▸ hcMem ▸ modelPre) shape.model A.heap
      have bankAlloc : BytesKept y.machine.external alloc.store [(S - 80, 1112)] := fun r hr i hi => by
        obtain rfl := List.mem_singleton.mp hr
        have s1 := A.heap.keep (S - 80, 1112) shape.bank i hi
        rw [hcMem] at s1
        exact s1.trans ((bankPre _ List.mem_cons_self i hi).trans
          ((bankCh _ List.mem_cons_self i hi).trans (bankM _ List.mem_cons_self i hi)))
      have frameAlloc : BytesKept y.machine.external alloc.store (frameKeep s₀) := fun r hr i hi => by
        have s1 := A.heap.keep r (shape.frame r hr) i hi
        rw [hcMem] at s1
        exact s1.trans ((framePre r hr i hi).trans ((frameCh r hr i hi).trans (frameM r hr i hi)))
      have fdTimers' : TimersExpired alloc.store mid.store := failedAlloc.2.2 ▸ fdTimers
      have sFd := timersSame fdTimers'
      have rMid : Musl.CallsReady mid.store := sFd.2.1 hAlloc.sys.ready
      have pipeMid : PipeFrame l {y1.machine with external := mid.store} :=
        pipeFrameTimers fdTimers' stdioAlloc.endpoints
      have desc4Mid : DescriptorIs mid.store 4 (.file l.ports.tokenizer) := by
        obtain ⟨tbl, ent, opened_, sel, atFd, found, targ⟩ := actual.2.2.1
        have fdEq : (a.wrap inner).kind.fd = 4 := by
          change a.kind.fd = 4; simp [Fopen.Context.kind, shape.token, Musl.Stdio.FileKind.fd]
        have inoEq : (a.wrap inner).inode = l.ports.tokenizer := by
          change a.inode = l.ports.tokenizer; simp [Fopen.Context.inode, shape.token, shape.tokenizer]
        rw [fdEq] at atFd; rw [inoEq] at targ
        exact ⟨tbl, ent, opened_, (expiredSelection fdTimers).1.trans sel, atFd,
          expiredRegular fdTimers found targ, targ⟩
      have closedTok : Fopen.TimerClosed l.tid true closeEv mid.store nomClose :=
        shape.token ▸ closed
      have sCl := timerClosedSame closedTok rMid
      obtain ⟨pipeCl, qCl⟩ := pipeFrameTimerClosed closedTok rMid desc4Mid pipeMid
      have sExp := timersSame expiry
      have sAll : SameMem alloc.store out.store := (sFd.1.trans sCl.1).trans sExp.1
      have rOut : Musl.CallsReady out.store := sExp.2.1 sCl.2.1
      have procOut : out.store.currentProcess? = alloc.store.currentProcess? :=
        sExp.2.2.trans (sCl.2.2.trans sFd.2.2)
      have pipeOut : PipeFrame l {y1.machine with external := out.store} :=
        pipeFrameTimers expiry pipeCl
      have qAll : ∀ id, id ∈ [l.ports.source, l.ports.sink] →
          Llama2c.pipeBytes {y1.machine with external := out.store} id =
          Llama2c.pipeBytes {y1.machine with external := alloc.store} id := by
        intro id hid
        have pFd : mid.store.pipes = alloc.store.pipes := timersPipes fdTimers'
        have pExp : out.store.pipes = nomClose.pipes := timersPipes expiry
        have q1 : Llama2c.pipeBytes {y1.machine with external := out.store} id =
            Llama2c.pipeBytes {y1.machine with external := nomClose} id := by
          unfold Llama2c.pipeBytes KernelData.pipe?; rw [pExp]
        have q3 : Llama2c.pipeBytes {y1.machine with external := mid.store} id =
            Llama2c.pipeBytes {y1.machine with external := alloc.store} id := by
          unfold Llama2c.pipeBytes KernelData.pipe?; rw [pFd]
        exact q1.trans ((qCl id hid).trans q3)
      have initAlloc : J'.ctx.initDone ≠ 0 := Llama2c.Calls.initOfAlloc hAlloc.inv own9'
      have hOut := heapHereSame initAlloc hAlloc sAll rOut procOut
      have bankOut := bytesKeptSame sAll bankAlloc
      have frameOut := bytesKeptSame sAll frameAlloc
      have modelOut := mappedModelSame sAll modelAlloc
      have shutOut := exitReadsSame sAll shutAlloc
      have tidOut : memLoad out.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := (sAll.load _ _).trans tidAlloc
      have bcOut := beforeChatSame sAll bcAlloc
      have stdioOut := stdioSame sAll pipeOut qAll stdioAlloc
      have desc3M : DescriptorIs m 3 (.file l.ports.model) :=
        descriptorAfterTimerReply reply (.inl ⟨l.ports.model, rfl⟩) (cMem ▸ e.frame.built.descriptor)
      have desc3Pre : DescriptorIs hc.call.mem 3 (.file l.ports.model) := by
        obtain ⟨_, eq1⟩ := childFr.eq; obtain ⟨_, eq2⟩ := preFr.eq; rw [hcMem, eq2, eq1]; exact desc3M
      have desc3Alloc : DescriptorIs alloc.store 3 (.file l.ports.model) :=
        FileHeap.descriptors A.heap.frame 3 (.inl ⟨l.ports.model, rfl⟩) desc3Pre
      have desc3Mid : DescriptorIs mid.store 3 (.file l.ports.model) := by
        obtain ⟨tbl, ent, f_, sel, atFd, found, targ⟩ := desc3Alloc
        exact ⟨tbl, ent, f_, (expiredSelection fdTimers').1.trans sel, atFd,
          expiredRegular fdTimers' found targ, targ⟩
      have desc3Cl : DescriptorIs nomClose 3 (.file l.ports.model) := by
        obtain ⟨start, exp_, ph1⟩ := closedTok.before
        obtain ⟨args, k_, argEq, eff, ph2⟩ := closedTok.effect
        have cur := closeCurrent closedTok
        have rStart := Musl.CallsReady.expiryKeeps.along exp_ rMid
        have rEv := Musl.CallsReady.phase ph1 rStart
        have dStart : DescriptorIs start 3 (.file l.ports.model) := by
          obtain ⟨tbl, ent, f_, sel, atFd, found, targ⟩ := desc3Mid
          exact ⟨tbl, ent, f_, (expiredSelection exp_).1.trans sel, atFd,
            expiredRegular exp_ found targ, targ⟩
        have dEv := phaseDescriptor ph1 (ph1.current.symm.trans cur) dStart
        have live4Start : DescriptorIs start 4 (.file l.ports.tokenizer) := by
          obtain ⟨tbl, ent, f_, sel, atFd, found, targ⟩ := desc4Mid
          exact ⟨tbl, ent, f_, (expiredSelection exp_).1.trans sel, atFd,
            expiredRegular exp_ found targ, targ⟩
        have live4Ev := phaseDescriptor ph1 (ph1.current.symm.trans cur) live4Start
        have fd4 : (args.arg1.setWidth 32).toNat = 4 := by rw [argEq]; decide
        have dK : DescriptorIs k_ 3 (.file l.ports.model) :=
          Fclose.descriptorAfterClose eff rEv.kvm
            (Musl.Stdio.Close.readyOfFile (fd4.symm ▸ live4Ev) rEv.kvm)
            (fd4.symm ▸ live4Ev) dEv (by rw [fd4]; decide) (.inl ⟨l.ports.model, rfl⟩)
        exact phaseDescriptor ph2 ((eff.kept rEv.kvm).1.trans cur) dK
      have desc3Out : DescriptorIs out.store 3 (.file l.ports.model) := by
        obtain ⟨tbl, ent, f_, sel, atFd, found, targ⟩ := desc3Cl
        exact ⟨tbl, ent, f_, (expiredSelection expiry).1.trans sel, atFd,
          expiredRegular expiry found targ, targ⟩
      have charge : Budget.CallCharge (some allocationBytes) (Llama2c.word out.values 0) J J' := by
        have ch := A.heap.charge
        have sz : (Llama2c.word z 7).toNat = allocationBytes := by rw [A.live.di]; rfl
        change Budget.CallCharge (some (Llama2c.word z 7).toNat) (Llama2c.word alloc.values 0) hc.H J' at ch
        have ax0 : Llama2c.word alloc.values 0 = 0 := retEq.trans failedAlloc.1
        rw [sz, hcH, ax0, ← zero] at ch
        exact ch
      have dataBaseEq : J'.dataBase = J.dataBase := hcH ▸ A.heap.dataBase
      obtain ⟨tokMem, keptK⟩ := tokMemFromKept e shape.top hK hOut bankOut frameOut modelOut
        desc3Out (fun _ hr => allocsEq ▸ hr) shutOut tidOut bcOut
      have fresh' : ∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
          transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1 :=
        fun r hr => e.frame.fresh r (allocsEq ▸ hr)
      have init' : J'.ctx.initDone ≠ 0 := Llama2c.Calls.initOfAlloc hOut.inv own9'
      have prOut := pristineSame sAll qAll prAlloc
      have pathPre : ProvableZdr.Llama2c.CString hc.call.mem pPath (Musl.Stdio.Formats.ascii "/t") :=
        pathBandStep hCh.window e.frame.layout.stackBase e.files.path.2.2.2.2.1
          (pathBandStep hM.window e.frame.layout.stackBase e.files.path.2.2.2.2.1
            (pathSame sRep.1 pathIn) childFr childKind) preFr preKind
      have pathAlloc : ProvableZdr.Llama2c.CString alloc.store pPath (Musl.Stdio.Formats.ascii "/t") := by
        have len : (Musl.Stdio.Formats.ascii "/t").length = 2 := by decide +kernel
        have rd8 : Readable alloc.store pPath 8 := (A.heap.keepAfterAtLeastOne (pPath, 8) shape.path).2
        refine ⟨pathPre.1, rd8.sub (Nat.le_refl _) (by rw [len]; omega), fun i hi => ?_⟩
        have ilt : i < 3 := by simp only [List.length_append, len, List.length_singleton] at hi; omega
        have hload : memLoad alloc.store (pPath + BitVec.ofNat 64 i) 8 =
            memLoad hc.call.mem (pPath + BitVec.ofNat 64 i) 8 :=
          FileHeap.fieldKept (p := pPath) (n := 8) (off := i) (bits := 8) A.heap.keep shape.path (by omega)
        exact hload.trans (pathPre.2.2 i hi)
      have pathOut := pathSame sAll pathAlloc
      exact ⟨.malloced dataBaseEq charge, tokMem, keptK, fun _ hr => allocsEq ▸ hr, fresh', init',
        fun nz => (nz zero).elim, fun _ => ⟨stdioOut, prOut, pathOut⟩⟩
    · have midAx : Llama2c.word mid.values 0 = Llama2c.word nominal.values 0 := by rw [sameMid]
      exact (fin.file.rep.nonnull (midAx.symm.trans zMid)).elim

/-- Core postcondition of `fopen` across all three `Fopen.TimerResult` arms
    (`.denied`, `.opened`, `.failed`), producing every non-receipt field of
    `OpenPost` together with `OpenOutcomeHeap`. -/
theorem openPostCore
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J : HeapState} {y : State image} {v w : Regs}
    {k : KernelData} {tables : Tables} {a : Fopen.Context}
    {y1 : State image} {out : Fopen.Out} {rs : List (KernelState × Decision)} (K : List Range)
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (shape : OpenContextShape l entry J y v w a)
    (hK : ∀ r ∈ K, InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r)
    (post : (Fopen.timerSpec l.tid).post a out rs) :
    ∃ J', OpenOutcomeHeap l J J' out ∧
      TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧
      (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 →
        Concrete.StdioInv l {y1.machine with external := out.store} J') := by
  obtain ⟨J', res⟩ := openTimerResultWith_of_timerResult post.2.2
  have core := openPostCoreWith (y1 := y1) K e shape hK res
  exact ⟨J', core.1, core.2.1, core.2.2.1, core.2.2.2.1, core.2.2.2.2.1, core.2.2.2.2.2.1,
    core.2.2.2.2.2.2.1, fun z => (core.2.2.2.2.2.2.2 z).1⟩

/-- Physical receipt witness for the nested `malloc(1264)` inside `fopen`,
    carrying `HeapAt` and `FrontBound` across `ds → (ds ++ q) ++ [.run i]`. -/
inductive OpenInteriorReceipts (l : Launch) (ds finish : List Decision)
    (J J' : HeapState) (out : Fopen.Out) : Prop where
  | denied (same : J' = J) (null : Llama2c.word out.values 0 = 0)
      (noRet : ∃ turns, finish = ds ++ turns ∧ NoReturn l ds turns) :
      OpenInteriorReceipts l ds finish J J' out
  | malloced (mStart mEnd : List Decision)
      (before : ∃ turns, mStart = ds ++ turns ∧ NoReturn l ds turns)
      (ret : ReturnedCall l mStart mEnd (some allocationBytes))
      (after : ∃ turns, finish = mEnd ++ turns ∧ NoReturn l mEnd turns)
      (invStart : HeapInv (heapEnv l) (atPrefix l mStart).external J)
      (invEnd : HeapInv (heapEnv l) (atPrefix l mEnd).external J')
      (raxEq : Llama2c.word out.values 0 = reg (atPrefix l mEnd) .rax)
      (pays : Llama2c.word out.values 0 ≠ 0 → ProvableZdr.Llama2c.MapWeights.MapperPops l ds finish [Build.frontRequest 2]) :
      OpenInteriorReceipts l ds finish J J' out

/-- Discharge `OpenInteriorReceipts` directly from `FopenWalkOutcome` for the
    exact same post-malloc `HeapState` `J'`. -/
theorem openInteriorReceipts {l ds finish J J' a out rs}
    (hH : a.H = J) (h : FopenWalkOutcome l ds finish a out rs J') :
    OpenInteriorReceipts l ds finish J J' out := by
  match J', h with
  | _, .denied (noRet := noRet) (zero := zero) .. =>
    exact .denied hH zero noRet
  | _, .opened (mStart := mStart) (mEnd := mEnd) (before := before) (retCall := retCall)
      (after := after) (invStart := invStart) (invEnd := invEnd) (raxEq := raxEq) (pays := pays) .. =>
    exact .malloced mStart mEnd before retCall after (hH ▸ invStart) invEnd raxEq (fun _ => pays)
  | _, .failed (mStart := mStart) (mEnd := mEnd) (before := before) (retCall := retCall)
      (after := after) (invStart := invStart) (invEnd := invEnd) (raxEq := raxEq) (pays := pays) .. =>
    exact .malloced mStart mEnd before retCall after (hH ▸ invStart) invEnd raxEq (fun _ => pays)

private theorem openPostAssemble
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J J' : HeapState} {y : State image} {v w : Regs}
    {k : KernelData} {tables : Tables} {q : List Decision} {i : StepInputs}
    {y1 : State image} {out : Fopen.Out} {K : List Range} {NullPost : Prop}
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (atEnd : atPrefix l ((ds ++ q) ++ [.run i]) = y1.machine)
    (storeEq : out.store = y1.machine.external)
    (core : OpenOutcomeHeap l J J' out ∧
      TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧
      (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 → NullPost))
    (rec_ : OpenInteriorReceipts l ds ((ds ++ q) ++ [.run i]) J J' out) :
    HeapAt l ((ds ++ q) ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧ (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧ FrontBound l ((ds ++ q) ++ [.run i]) 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 → NullPost) := by
  obtain ⟨outcome, tokMem, keptK, subAllocs, fresh', init', onNz, onZero⟩ := core
  have invEnd : HeapInv (heapEnv l) (atPrefix l ((ds ++ q) ++ [.run i])).external J' := by
    rw [atEnd, ← storeEq]; exact tokMem.heap.inv
  have heapEnd : HeapAt l ((ds ++ q) ++ [.run i]) J' := by
    cases rec_ with
    | denied hJ _ hno =>
      subst hJ
      obtain ⟨turns, hfin, hnr⟩ := hno
      obtain ⟨ns, k_, hist⟩ := e.heap.history
      exact ⟨invEnd, e.heap.base, ns, k_, hfin ▸ hist.travel turns hnr⟩
    | malloced mStart mEnd hbef hret haft hinvS hinvE hrax _ =>
      obtain ⟨t1, rfl, nr1⟩ := hbef
      obtain ⟨t2, hfin, nr2⟩ := haft
      obtain ⟨ns, k_, hist0⟩ := e.heap.history
      have hist1 := hist0.travel t1 nr1
      have ⟨hbase, hcharge⟩ : J'.dataBase = J.dataBase ∧
          Budget.CallCharge (some allocationBytes) (reg (atPrefix l mEnd) .rax) J J' := by
        cases outcome with
        | noMalloc same null =>
          subst same
          exact ⟨rfl, by rw [← hrax, null]; exact ⟨Nat.le_add_right _ _, fun _ nz => (nz rfl).elim⟩⟩
        | malloced base charge =>
          exact ⟨base, hrax ▸ charge⟩
      have hist2 := hist1.fixed hret hinvS hinvE hcharge
      exact ⟨invEnd, hbase.trans e.heap.base, _, _, hfin ▸ hist2.travel t2 nr2⟩
  refine ⟨heapEnd, tokMem, keptK, subAllocs, fresh', init', fun nz => ?_, onZero⟩
  obtain ⟨acct3, fileSt⟩ := onNz nz
  have fb3 : FrontBound l ((ds ++ q) ++ [.run i]) 3 := by
    cases rec_ with
    | denied _ null _ => exact (nz null).elim
    | malloced _ _ _ _ _ _ _ _ pays =>
      exact e.receipts.paid (by decide) (pays nz)
  exact ⟨acct3, fb3, fileSt⟩

/-- Full `OpenPost` conclusion for one `fopen` activation, combining
    `openPostCore` with the nested-malloc receipt witness `OpenInteriorReceipts`. -/
theorem openPostOf
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J : HeapState} {y : State image} {v w : Regs}
    {k : KernelData} {tables : Tables} {a : Fopen.Context} {q : List Decision} {i : StepInputs}
    {y1 : State image} {out : Fopen.Out} {rs : List (KernelState × Decision)} (K : List Range)
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (shape : OpenContextShape l entry J y v w a)
    (hK : ∀ r ∈ K, InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r)
    (atEnd : atPrefix l ((ds ++ q) ++ [.run i]) = y1.machine)
    (storeEq : out.store = y1.machine.external)
    (post : (Fopen.timerSpec l.tid).post a out rs)
    (receipts : ∀ J', OpenOutcomeHeap l J J' out →
      OpenInteriorReceipts l ds ((ds ++ q) ++ [.run i]) J J' out) :
    ∃ J', HeapAt l ((ds ++ q) ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧ (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧ FrontBound l ((ds ++ q) ++ [.run i]) 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 → Concrete.StdioInv l {y1.machine with external := out.store} J') := by
  obtain ⟨J', core⟩ := openPostCore (y1 := y1) K e shape hK post
  exact ⟨J', openPostAssemble e atEnd storeEq core (receipts J' core.1)⟩

/-- Full `OpenPost` conclusion plus `Pristine` and `CString` on the null-return
    branch (feeding `FailedOpenExit` directly). -/
theorem openPostOfFailed
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J : HeapState} {y : State image} {v w : Regs}
    {k : KernelData} {tables : Tables} {a : Fopen.Context} {q : List Decision} {i : StepInputs}
    {y1 : State image} {out : Fopen.Out} {rs : List (KernelState × Decision)} (K : List Range)
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (shape : OpenContextShape l entry J y v w a)
    (hK : ∀ r ∈ K, InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r)
    (atEnd : atPrefix l ((ds ++ q) ++ [.run i]) = y1.machine)
    (storeEq : out.store = y1.machine.external)
    (post : (Fopen.timerSpec l.tid).post a out rs)
    (receipts : ∀ J', OpenOutcomeHeap l J J' out →
      OpenInteriorReceipts l ds ((ds ++ q) ++ [.run i]) J J' out) :
    ∃ J', HeapAt l ((ds ++ q) ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧ (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧ FrontBound l ((ds ++ q) ++ [.run i]) 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 →
        Concrete.StdioInv l {y1.machine with external := out.store} J' ∧
        Pristine l {y1.machine with external := out.store} ∧
        ProvableZdr.Llama2c.CString out.store (reg (atPrefix l entry) .rsi) (Musl.Stdio.Formats.ascii "/t")) := by
  obtain ⟨J', res⟩ := openTimerResultWith_of_timerResult post.2.2
  have core := openPostCoreWith (y1 := y1) K e shape hK res
  exact ⟨J', openPostAssemble e atEnd storeEq core (receipts J' core.1)⟩

/-- Full `OpenPost` conclusion discharged directly from `fopen`'s physical walk
    (`AllocatorInterior` + `NativeReplies` + first matching outer RET), with
    zero `OpenInteriorReceipts`, `WalkReceipts`, or `post` hypotheses. Also
    delivers `WalkReceipts`, `heapCallsClosed`, and `Pristine`+`CString` on
    null return. -/
theorem openPostFailed
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J : HeapState} {y z y1 : State image} {v w : Regs}
    {k : KernelData} {tables : Tables} {a : Fopen.Context}
    {outer : List (Frame KernelData)} {t0 uRet : Thread KernelData}
    {q : List Decision} {i : StepInputs} {out : Fopen.Out} {rs : List (KernelState × Decision)}
    (K : List Range)
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (shape : OpenContextShape l entry J y v w a)
    (ready : Fopen.TimerReady a)
    (hK : ∀ r ∈ K, InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r)
    (closed0 : heapCallsClosed l ds)
    (enter0 : Thread.enterFn image "fopen" w y.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting y) (run0 : Running y l.tid t0)
    (only0 : OnlyTask y.machine l.tid)
    (inside : AllocatorInterior l instrs ds y outer (ds ++ q) z)
    (log : NativeReplies l ds (ds ++ q) rs)
    (runZ : Running z l.tid uRet)
    (retZ : ReturnThread image outer out uRet)
    (go : (linuxUserVM image instrs.knows).step z (.run i) = .next y1 [])
    (atEnd : atPrefix l ((ds ++ q) ++ [.run i]) = y1.machine)
    (storeEq : out.store = y1.machine.external) :
    CallLegs.WalkReceipts l ((ds ++ q) ++ [.run i]) ds ((ds ++ q) ++ [.run i]) ∧
    heapCallsClosed l ((ds ++ q) ++ [.run i]) ∧
    ∃ J', HeapAt l ((ds ++ q) ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧ (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧ FrontBound l ((ds ++ q) ++ [.run i]) 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 →
        Concrete.StdioInv l {y1.machine with external := out.store} J' ∧
        Pristine l {y1.machine with external := out.store} ∧
        ProvableZdr.Llama2c.CString out.store (reg (atPrefix l entry) .rsi) (Musl.Stdio.Formats.ascii "/t")) := by
  have pre : (Fopen.timerSpec l.tid).pre a w y.machine.external :=
    ⟨⟨congrArg Call.args shape.caller.symm, congrArg Call.mem shape.caller.symm⟩,
     (congrArg (fun c : Call => c.mem.current) shape.caller).trans run0.current, ready⟩
  have rspAt : (reg y.machine .rsp).toNat = (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 1056 := by
    have hsp : reg y.machine .rsp = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by
      rw [e.frame.rsp]; bv_omega
    rw [hsp]; exact e.frame.heap.window.at_ (k := 1056) (by decide)
  have floor : 0x401100 + 96 ≤ (reg y.machine .rsp).toNat := by
    have fl : 0x419000 ≤ (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 32712 := e.frame.layout.stackBase
    omega
  have top : (reg y.machine .rsp).toNat ≤ AddressSpace.userAddressLimit := by
    have htop : (reg (atPrefix l entry) .rsp + 8 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit := shape.top
    omega
  have zombies : NoExternalZombie y.machine.external := by
    obtain ⟨_, _, staged, _, _⟩ := e.frame.kernel.staged
    exact staged.zombies
  obtain ⟨J', hwalk⟩ := fopenWalkOutcome pre enter0 ag0 run0 only0 shape.env closed0 floor top
    e.frame.kernel.socketAbsent zombies inside log runZ retZ go
  have ⟨walkRec, closedEnd⟩ :
      CallLegs.WalkReceipts l ((ds ++ q) ++ [.run i]) ds ((ds ++ q) ++ [.run i]) ∧
      heapCallsClosed l ((ds ++ q) ++ [.run i]) := by
    match hwalk with
    | .denied (walkRec := walkRec) (closedEnd := closedEnd) .. => exact ⟨walkRec, closedEnd⟩
    | .opened (walkRec := walkRec) (closedEnd := closedEnd) .. => exact ⟨walkRec, closedEnd⟩
    | .failed (walkRec := walkRec) (closedEnd := closedEnd) .. => exact ⟨walkRec, closedEnd⟩
  have core := openPostCoreWith (y1 := y1) K e shape hK (openTimerResultWith_of_walkOutcome hwalk)
  have rec_ := openInteriorReceipts shape.heap hwalk
  exact ⟨walkRec, closedEnd, J', openPostAssemble e atEnd storeEq core rec_⟩

/-- Full `OpenPost` conclusion discharged directly from `fopen`'s physical walk
    (`AllocatorInterior` + `NativeReplies` + first matching outer RET), with
    zero `OpenInteriorReceipts`, `WalkReceipts`, or `post` hypotheses. Also
    delivers `WalkReceipts` and `heapCallsClosed` across the `fopen` call. -/
theorem openPostOfShape
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J : HeapState} {y z y1 : State image} {v w : Regs}
    {k : KernelData} {tables : Tables} {a : Fopen.Context}
    {outer : List (Frame KernelData)} {t0 uRet : Thread KernelData}
    {q : List Decision} {i : StepInputs} {out : Fopen.Out} {rs : List (KernelState × Decision)}
    (K : List Range)
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (shape : OpenContextShape l entry J y v w a)
    (ready : Fopen.TimerReady a)
    (hK : ∀ r ∈ K, InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r)
    (closed0 : heapCallsClosed l ds)
    (enter0 : Thread.enterFn image "fopen" w y.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting y) (run0 : Running y l.tid t0)
    (only0 : OnlyTask y.machine l.tid)
    (inside : AllocatorInterior l instrs ds y outer (ds ++ q) z)
    (log : NativeReplies l ds (ds ++ q) rs)
    (runZ : Running z l.tid uRet)
    (retZ : ReturnThread image outer out uRet)
    (go : (linuxUserVM image instrs.knows).step z (.run i) = .next y1 [])
    (atEnd : atPrefix l ((ds ++ q) ++ [.run i]) = y1.machine)
    (storeEq : out.store = y1.machine.external) :
    CallLegs.WalkReceipts l ((ds ++ q) ++ [.run i]) ds ((ds ++ q) ++ [.run i]) ∧
    heapCallsClosed l ((ds ++ q) ++ [.run i]) ∧
    ∃ J', HeapAt l ((ds ++ q) ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧ (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧ FrontBound l ((ds ++ q) ++ [.run i]) 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 → Concrete.StdioInv l {y1.machine with external := out.store} J') := by
  obtain ⟨walkRec, closedEnd, J', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    openPostFailed K e shape ready hK closed0 enter0 ag0 run0 only0 inside log runZ retZ go atEnd storeEq
  exact ⟨walkRec, closedEnd, J', h1, h2, h3, h4, h5, h6, h7, fun z => (h8 z).1⟩

/-- End-to-end `fopen` postcondition specialized to `TokenizerSlot` +
    `OpenEntryFacts` + `Build.AtScores`, constructing the canonical context via
    `openReadyAt` internally and discharging all receipt and postcondition
    obligations directly from `fopen`'s physical walk. -/
theorem openPost
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J : HeapState} {y z y1 : State image} {v w : Regs}
    {k : KernelData} {tables : Tables}
    {outer : List (Frame KernelData)} {t0 uRet : Thread KernelData}
    {q : List Decision} {i : StepInputs} {out : Fopen.Out} {rs : List (KernelState × Decision)}
    (K : List Range)
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (hK : ∀ r ∈ K, InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r)
    (closed0 : heapCallsClosed l ds)
    (enter0 : Thread.enterFn image "fopen" w y.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting y) (run0 : Running y l.tid t0)
    (only0 : OnlyTask y.machine l.tid)
    (inside : AllocatorInterior l instrs ds y outer (ds ++ q) z)
    (log : NativeReplies l ds (ds ++ q) rs)
    (runZ : Running z l.tid uRet)
    (retZ : ReturnThread image outer out uRet)
    (go : (linuxUserVM image instrs.knows).step z (.run i) = .next y1 [])
    (atEnd : atPrefix l ((ds ++ q) ++ [.run i]) = y1.machine)
    (storeEq : out.store = y1.machine.external) :
    CallLegs.WalkReceipts l ((ds ++ q) ++ [.run i]) ds ((ds ++ q) ++ [.run i]) ∧
    heapCallsClosed l ((ds ++ q) ++ [.run i]) ∧
    ∃ J', HeapAt l ((ds ++ q) ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧ (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧ FrontBound l ((ds ++ q) ++ [.run i]) 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 → Concrete.StdioInv l {y1.machine with external := out.store} J') := by
  obtain ⟨shape, _, ready⟩ := openReadyAt slot e regs
  exact openPostOfShape K e shape ready hK closed0 enter0 ag0 run0 only0 inside log runZ retZ go atEnd storeEq

end ProvableZdr.Llama2c.BuildTokenizer.Machine

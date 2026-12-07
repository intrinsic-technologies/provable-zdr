import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointB16CloseSite
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFopenTimer
import ProvableZdr.Llama2c.ReadCheckpoint.OpenPrologue
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSites
import ProvableZdr.Llama2c.Launch.Foreign.Segments

/-! Construct the checkpoint reader's `Fopen.Context` (with the model pathname
    in the keep list), prove its `HeapHere`, `StdioLayout`, `FopenCaller`,
    `FopenStatics`, and `(Fopen.timerSpec l.tid).pre` from `CutState l .checkpoint`,
    and package the `FileOrigin` + `B16CloseSite` witness for any reached
    `FileMalloc l` anchored at that context. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Img Musl.Stdio Llama2c.Calls Mallocng Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

/-- The checkpoint `fopen` context anchored at `atFopen reader`, keeping both
    `openKeep (atFopen reader) 488` and the model pathname word `(path, 8)`. -/
noncomputable def checkpointFopenContext (l : Launch) (H : HeapState) (reader : Call) (path : Ptr) :
    Fopen.Context :=
  ⟨atFopen reader, l.initial, l.tid, l.body, l.ports.model, l.ports.tokenizer, false,
    heapEnv l, H, 0x418078, checkpointOpenKeep (atFopen reader) path, 0⟩

private theorem readPtrReadable {m : KernelData} (h : Readable m 0x416fd0 8) :
    Readable m Fdopen.readPtr 8 := by
  refine ⟨by decide, ?_⟩
  obtain ⟨mp, found, perm⟩ := h.2 0 (by decide)
  intro i hi
  refine ⟨mp, ?_, perm⟩
  change (Memory.space m).mapping? ((0x416fd8 + i) / 4096) = some mp
  change (Memory.space m).mapping? (0x416fd0 / 4096) = some mp at found
  rw [show (0x416fd8 + i) / 4096 = 0x416fd0 / 4096 by omega]
  exact found

private theorem gsReadable {m : KernelData} (h : Readable m 0x417361 1) :
    Readable m 0x417324 4 := by
  refine ⟨by decide, ?_⟩
  obtain ⟨mp, found, perm⟩ := h.2 0 (by decide)
  intro i hi
  refine ⟨mp, ?_, perm⟩
  change (Memory.space m).mapping? ((0x417324 + i) / 4096) = some mp
  change (Memory.space m).mapping? (0x417361 / 4096) = some mp at found
  rw [show (0x417324 + i) / 4096 = 0x417361 / 4096 by omega]
  exact found

private theorem checkpointOpenKeptRange {reader : Call} {top path : Ptr}
    (sp : reader.rsp = top - 992) {x : Range}
    (member : x ∈ checkpointOpenKeep (atFopen reader) path) :
    x = (path, 8) ∨ x ∈ openStaticKeep ∨ InWindow top 32712 56 (keepRange x) := by
  have fsp : (atFopen reader).rsp = top - 1088 := by
    change reader.rsp - 96 = _
    rw [sp]; bv_omega
  rcases List.mem_cons.mp member with rfl | hx
  · exact .inl rfl
  · rcases List.mem_append.mp hx with older | inner
    · rcases List.mem_append.mp older with both | words
      · rcases List.mem_append.mp both with fixed | win
        · exact .inr (.inl fixed)
        · obtain rfl := List.mem_singleton.mp win
          exact .inr (.inr ⟨1088, by decide, by change 488 ≤ 1088 + 56; decide, fsp⟩)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp words
        have small := List.mem_range.mp hi
        refine .inr (.inr ⟨1088 + 8 * i, by omega, by change 8 ≤ _; omega, ?_⟩)
        change (atFopen reader).rsp - BitVec.ofNat 64 (8 * i) = _
        rw [fsp, BitVec.ofNat_add]; bv_omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp inner
      have small := List.mem_range.mp hi
      refine .inr (.inr ⟨1088 + (48 + 8 * i), by omega, by change 8 ≤ _; omega, ?_⟩)
      change (atFopen reader).rsp - BitVec.ofNat 64 (48 + 8 * i) = _
      rw [fsp, BitVec.ofNat_add 1088]; bv_omega

private theorem openStaticOff {E : HeapEnv} {H : HeapState} {m : KernelData}
    (inv : HeapInv E m H) (ro : (0x413000, 0x2de8) ∈ E.foreign)
    (dataSeg : (0x416fa0, 0x1220) ∈ E.foreign) {k : Range} (hk : k ∈ openStaticKeep) :
    (∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧ NumDisjoint k (errnoAddr 0x418078, 4) := by
  have checked : openStaticKeep.all (fun r =>
      let kr := keepRange r
      ((0x413000 ≤ kr.1.toNat && kr.1.toNat + kr.2 ≤ 0x413000 + 0x2de8) ||
       (0x416fa0 ≤ kr.1.toNat && kr.1.toNat + kr.2 ≤ 0x416fa0 + 0x1220)) &&
      (r.1.toNat + r.2 ≤ ctxAddr.toNat || ctxAddr.toNat + ctxSize ≤ r.1.toNat) &&
      (r.1.toNat + r.2 ≤ (errnoAddr 0x418078).toNat || (errnoAddr 0x418078).toNat + 4 ≤ r.1.toNat)) = true := by
    decide +kernel
  have hok := List.all_eq_true.mp checked k hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨seg, ctx⟩, err⟩ := hok
  refine ⟨fun r hr => ?_, ctx, err⟩
  rcases seg with hro | hda
  · have hroW : Within (keepRange k) (0x413000, 0x2de8) := hro
    exact (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hroW (inv.1.regionsForeign r hr _ ro)).symm
  · have hdaW : Within (keepRange k) (0x416fa0, 0x1220) := hda
    exact (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hdaW (inv.1.regionsForeign r hr _ dataSeg)).symm

private theorem openStaticReadable {l ds H s} (slot : CheckpointSlot l ds H s)
    (files : Concrete.StdioInv l s H) {k : Range} (hk : k ∈ openStaticKeep) :
    Readable s.external k.1 (max 1 k.2) := by
  unfold openStaticKeep at hk
  rcases List.mem_append.mp hk with front | extra
  · rcases List.mem_append.mp front with statics | globs
    · exact slot.locals.heap.keepMapped k (List.mem_append_right _ statics)
    · unfold fdopenGlobals at globs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at globs
      rcases globs with rfl | rfl | rfl | rfl | rfl
      · exact files.threads.1
      · exact readPtrReadable (files.references (0x416fd0, stdout) (by decide)).1
      · exact files.listHead.1
      · exact files.locks.1
      · exact files.listLock.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at extra
    rcases extra with rfl | rfl | rfl
    · exact slot.openLiterals.mode.tableRead
    · exact slot.openLiterals.mode.modeRead
    · exact gsReadable files.threads.1

private theorem checkpointReaderHeapHere {l ds H s} (slot : CheckpointSlot l ds H s)
    (files : Concrete.StdioInv l s H) {reader : Call}
    (rsp : reader.rsp = reg s .rsp) (mem : reader.mem = s.external) :
    StdioLayout (heapEnv l) 0x418078 reader.rsp 1216 392 ∧
      HeapHere (heapEnv l) H 0x418078 (checkpointOpenKeep (atFopen reader) (reg s .rdi))
        reader.mem reader.rsp 1216 392 := by
  let top := (reg s .rsp + 24) + 968
  have sp : reader.rsp = top - 992 := by rw [rsp]; dsimp [top]; bv_omega
  have here := slot.locals.heap
  have layout := slot.locals.layout
  have win := here.window
  have low := win.low
  have high := win.high
  have rAt : reader.rsp.toNat = top.toNat - 992 := by rw [sp]; exact win.at_ (by decide : 992 ≤ 32712)
  have baseEq : reader.rsp - BitVec.ofNat 64 1216 = top - BitVec.ofNat 64 2208 := by
    rw [sp]; bv_omega
  have withinWin : InWindow top 32712 56 (windowRange reader.rsp 1216 392) :=
    ⟨2208, by decide, by change 1216 + 392 ≤ 2208 + 56; decide, baseEq⟩
  have sub := HeapHere.within win withinWin
  have foreign : FileHeap.Foreign (heapEnv l) (reader.rsp - BitVec.ofNat 64 1216) (1216 + 392) := by
    obtain ⟨x, hx, lo, hi⟩ := layout.stackForeign
    exact ⟨x, hx, Nat.le_trans lo sub.1, Nat.le_trans sub.2 hi⟩
  have geo : StdioLayout (heapEnv l) 0x418078 reader.rsp 1216 392 := by
    refine ⟨layout.codeEq, layout.text, layout.rodata, layout.dataSeg, layout.tpEq, foreign, ?_⟩
    rw [rAt, Nat.sub_sub]
    exact Nat.le_trans layout.stackBase (Nat.sub_le_sub_left (by decide : 992 + 1216 ≤ 32712) _)
  have childWin : Window reader.mem reader.rsp 1216 392 := by
    rw [mem, sp]
    exact (win.lower (by decide : 992 ≤ 32712)).shrink (by decide) (by decide)
  have tpOut : Outside reader.rsp 1216 392 0x418078 8 := by
    have rAt' : reader.rsp.toNat = (reg s .rsp + 24 + 968).toNat - 992 := rAt
    unfold Outside at *
    obtain ⟨lim, lo | hi⟩ := here.tpOut
    · exact ⟨lim, .inl (by rw [rAt']; omega)⟩
    · exact ⟨lim, .inr (by rw [rAt']; omega)⟩
  have keepOff : ∀ k ∈ checkpointOpenKeep (atFopen reader) (reg s .rdi),
      (∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧ NumDisjoint k (errnoAddr 0x418078, 4) := by
    intro k hk
    rcases checkpointOpenKeptRange sp hk with rfl | fixed | local_
    · have mp := slot.modelPath
      have ctxPath : NumDisjoint (reg s .rdi, 8) (ctxAddr, ctxSize) :=
        mp.2.2.2.2.2.2 _ List.mem_cons_self
      have regsPath : ∀ r ∈ H.regions, NumDisjoint (keepRange (reg s .rdi, 8)) r.range := by
        intro r hr
        exact mp.2.2.2.2.2.2 r.range (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))
      have errPath : NumDisjoint (reg s .rdi, 8) (errnoAddr 0x418078, 4) := by
        have sb := layout.stackBase
        have pa := mp.2.2.2.2.1
        change (reg s .rsp + 24 + 968).toNat ≤ (reg s .rdi).toNat at pa
        have eb : (errnoAddr (0x418078 : Ptr)).toNat + 4 ≤ 0x419000 := by decide
        exact .inr (by dsimp only; omega)
      exact ⟨regsPath, ctxPath, errPath⟩
    · exact openStaticOff here.inv layout.rodata layout.dataSeg fixed
    · have off := HeapHere.offWindow here.stackOff win local_
      have errno := layout.errnoOut
      have subx := HeapHere.within win local_
      have num : NumDisjoint (errnoAddr 0x418078, 4) (windowRange top 32712 56) := by
        unfold NumDisjoint; dsimp only; rw [win.base]; rcases errno.2 with lo | hi <;> omega
      exact ⟨fun r hr => (off.regions r hr).symm, keepRange_apart off.ctx.symm,
        keepRange_apart (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subx num).symm⟩
  have keepMapped : ∀ k ∈ checkpointOpenKeep (atFopen reader) (reg s .rdi),
      Readable reader.mem k.1 (max 1 k.2) := by
    rw [mem]
    intro k hk
    rcases checkpointOpenKeptRange sp hk with rfl | fixed | local_
    · exact slot.modelPath.1
    · exact openStaticReadable slot files fixed
    · obtain ⟨j, hj, hn, eq⟩ := local_
      change k.1 = _ at eq
      rw [eq]
      exact win.readAt hj hn
  refine ⟨geo, childWin, mem ▸ here.inv, mem ▸ here.sys, mem ▸ here.errno, tpOut,
    HeapHere.offWindow here.stackOff win withinWin, here.tpOff, here.errnoOff,
    fun z => mem ▸ AuxvOutside.window (here.auxv z) sub, keepOff, keepMapped⟩

theorem checkpointFopenDataRoom {l ds H} (heap : HeapAt l ds H)
    (ordinary : CallLegs.OrdinaryTravel.NoEntry l [] ds)
    (limit : CurrentDataLimit (atPrefix l ds).external) :
    DataRoom (atPrefix l ds).external H (Budget.need allocationBytes) := by
  intro proc lim current selected
  have soft := limit.soft current selected
  change 5368709120 ≤ lim.soft.toNat at soft
  obtain ⟨_, _, hist⟩ := heap.history
  have first : H = firstHeap l := firstHeapOfNoEntry hist ordinary
  have base : H.dataBase ≤ 3 := heap.base ▸ Launch.Foreign.dataPagesAtLaunch l.ok.loaded
  have zero : H.dataPages = 0 := by rw [first]; rfl
  have need : Budget.need allocationBytes = 264 := by decide
  change H.dataBase + H.dataPages + Budget.need allocationBytes ≤ lim.soft.toNat / 4096
  omega

/-- Construct `FopenCaller` and `FopenStatics` at `atFopen reader` from the
    checkpoint slot, stdio invariant, and data room at any machine state `s`. -/
theorem checkpointFopenCallerAndStatics_of_parts {l ds H s}
    (slot : CheckpointSlot l ds H s)
    (files : Concrete.StdioInv l s H)
    (dataRoom : DataRoom s.external H (Budget.need allocationBytes))
    (reader : Call) (rsp : reader.rsp = reg s .rsp)
    (mem : reader.mem = s.external)
    (fs : word reader.args 53 = 0x418078) :
    let a := checkpointFopenContext l H reader (reg s .rdi)
    FopenCaller a 1120 488 ∧ FopenStatics a 1120 488 ∧
      a.caller.Returnable ∧ a.caller.ret = 0x401f8c := by
  let a := checkpointFopenContext l H reader (reg s .rdi)
  obtain ⟨geo0, heap0⟩ := checkpointReaderHeapHere slot files rsp mem
  have geo : StdioLayout (heapEnv l) 0x418078 (atFopen reader).rsp 1120 488 :=
    openLayout geo0 heap0.window
  have heap : HeapHere (heapEnv l) H 0x418078 (checkpointOpenKeep (atFopen reader) (reg s .rdi))
      (entryStore reader) (atFopen reader).rsp 1120 488 :=
    openHeap heap0
  have lit : OpenLiterals (entryStore reader) :=
    openLiterals geo0 heap0.window (mem ▸ slot.openLiterals)
  have keptData (addr : Ptr) (bits : Nat) (bound : addr.toNat + bits / 8 ≤ dataBase + dataLen) :
      memLoad (entryStore reader) addr bits = memLoad reader.mem addr bits := by
    have out := geo0.dataOut bound
    exact (entryFrame reader).load out.1 (fun _ hx => heap0.window.outApart out (entryWithin hx))
  have w : Window a.caller.mem a.caller.rsp 1120 488 := heap.window
  have low := w.low
  have topAlign : ((reg s .rsp + 24) + 968).toNat % 16 = 8 := slot.locals.abi
  have rAlign : reader.rsp.toNat % 16 = 8 := by
    have spEq : reader.rsp = (reg s .rsp + 24 + 968) - BitVec.ofNat 64 992 := by rw [rsp]; bv_omega
    rw [spEq, slot.locals.heap.window.at_ (k := 992) (by decide)]
    have := slot.locals.heap.window.low
    omega
  have childAlign : (a.caller.rsp - BitVec.ofNat 64 96).toNat % 16 = 8 := by
    change ((reader.rsp - 96) - 96 : Ptr).toNat % 16 = 8
    rw [BitVec.sub_sub]
    change (reader.rsp - 192 : Ptr).toNat % 16 = 8
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
    change (2 ^ 64 - 192 + reader.rsp.toNat) % 16 = 8
    omega
  have mallocRoom : DataRoom (entryStore reader) H (Budget.need allocationBytes) := by
    obtain ⟨_, eq⟩ := (entryFrame reader).eq
    change DataRoom (entryStore reader) H _
    rw [eq, mem]
    exact dataRoom
  have keepScratch : ∀ x ∈ a.keep, NumDisjoint x (a.caller.rsp - BitVec.ofNat 64 1120, stackScratch) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have spEq : a.caller.rsp = (reg s .rsp + 24 + 968) - BitVec.ofNat 64 1088 := by
        change reader.rsp - 96 = _; rw [rsp]; bv_omega
      have w0 := slot.locals.heap.window
      have low0 := w0.low
      have spNat : a.caller.rsp.toNat = (reg s .rsp + 24 + 968).toNat - 1088 :=
        spEq ▸ w0.at_ (k := 1088) (by decide)
      have pa := slot.modelPath.2.2.2.2.1
      unfold NumDisjoint stackScratch
      dsimp only
      rw [w.base, spNat]
      exact .inr (by omega)
    · exact openKeepScratch w geo.stackBase hx
  have staticKept {x : Range} (hx : x ∈ openStaticKeep) : x ∈ a.keep :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  have caller : FopenCaller a 1120 488 := by
    refine ⟨w, Nat.le_refl _, by decide, heap, geo.codeEq, fs, geo.errnoOut, geo.stackForeign,
      lit.mode, geo.dataOut (by decide), geo.dataOut (by decide : readMode.toNat + 10 ≤ dataBase + dataLen),
      ?_, ?_, childAlign, mallocRoom, keepScratch⟩
    · intro i hi
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), rfl⟩
    · intro i hi
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
  have statics : FopenStatics a 1120 488 := by
    have lim : ∀ r ∈ fdopenGlobals, r.1.toNat + r.2 ≤ dataBase + dataLen := by decide +kernel
    exact ⟨geo.instructions, fun x hx => geo.dataOut (lim x hx),
      staticKept (by decide), staticKept (by decide : (readMode, 10) ∈ openStaticKeep),
      fun x hx => staticKept (List.mem_append_left _ (List.mem_append_right _ hx)),
      dataForeign geo.data (by decide) (by decide),
      (entryFrame reader).writable (mem ▸ files.listHead.2),
      (keptData Fdopen.threaded 8 (by decide)).trans (mem ▸ files.threads.2),
      lit.reader,
      (keptData ListAdd.head 64 (by decide)).trans (mem ▸ files.noFiles),
      (keptData ListAdd.need 8 (by decide)).trans (mem ▸ files.locks.2),
      (keptData ListAdd.lock 32 (by decide)).trans (mem ▸ files.listLock.2)⟩
  obtain ⟨ret, retEq⟩ := openReturn heap0.window
  exact ⟨caller, statics, ret, retEq⟩

/-- From `CutState l .checkpoint ds H`, construct `FopenCaller` and `FopenStatics`
    at `atFopen reader` for `checkpointFopenContext l H reader (reg s .rdi)`. -/
theorem checkpointFopenCallerAndStatics {l ds H} (cut : CutState l .checkpoint ds H)
    (reader : Call) (rsp : reader.rsp = reg (atPrefix l ds) .rsp)
    (mem : reader.mem = (atPrefix l ds).external)
    (fs : word reader.args 53 = 0x418078) :
    let s := atPrefix l ds
    let a := checkpointFopenContext l H reader (reg s .rdi)
    FopenCaller a 1120 488 ∧ FopenStatics a 1120 488 ∧
      a.caller.Returnable ∧ a.caller.ret = 0x401f8c :=
  checkpointFopenCallerAndStatics_of_parts cut.extra cut.files
    (checkpointFopenDataRoom cut.heap cut.extra.noHeapSinceLaunch cut.kernel.dataLimit)
    reader rsp mem fs

/-- Timer-aware `fopen` precondition from checkpoint slot, stdio invariant,
    kernel facts, and data room at any machine state `s`. -/
theorem checkpointFopenTimerPreAt_of_parts {l ds H s}
    (slot : CheckpointSlot l ds H s)
    (files : Concrete.StdioInv l s H)
    (kernel : Concrete.KernelFacts l s)
    (dataRoom : DataRoom s.external H (Budget.need allocationBytes))
    (current : s.external.current = some l.tid)
    (reader : Call) (rsp : reader.rsp = reg s .rsp)
    (mem : reader.mem = s.external)
    (path : word reader.args 7 = reg s .rdi)
    (fs : word reader.args 53 = 0x418078)
    (df : reader.args[22].get 1 = 0) :
    (Fopen.timerSpec l.tid).pre
      (checkpointFopenContext l H reader (reg s .rdi))
      (fopenArgs reader.args) (entryStore reader) := by
  obtain ⟨geo, statics, ret, _⟩ := checkpointFopenCallerAndStatics_of_parts slot files dataRoom reader rsp mem fs
  exact checkpointFopenTimerPre slot kernel files.endpoints current
    reader rsp mem path rfl rfl rfl rfl geo statics ret df

/-- The full timer-aware `fopen` precondition at the checkpoint reader's call
    site, with `(reg s .rdi, 8)` included in `a.keep`. -/
theorem checkpointFopenTimerPreAt {l ds H} (cut : CutState l .checkpoint ds H)
    (current : (atPrefix l ds).external.current = some l.tid)
    (reader : Call) (rsp : reader.rsp = reg (atPrefix l ds) .rsp)
    (mem : reader.mem = (atPrefix l ds).external)
    (path : word reader.args 7 = reg (atPrefix l ds) .rdi)
    (fs : word reader.args 53 = 0x418078)
    (df : reader.args[22].get 1 = 0) :
    (Fopen.timerSpec l.tid).pre
      (checkpointFopenContext l H reader (reg (atPrefix l ds) .rdi))
      (fopenArgs reader.args) (entryStore reader) :=
  checkpointFopenTimerPreAt_of_parts cut.extra cut.files cut.kernel
    (checkpointFopenDataRoom cut.heap cut.extra.noHeapSinceLaunch cut.kernel.dataLimit)
    current reader rsp mem path fs df

/-- The canonical lifted `Call` at the physical checkpoint cut `s`. -/
def checkpointReaderCall (s : KernelState) : Call :=
  ⟨argsOf (Machine.ThreadContext.capture s), s.external⟩

theorem checkpointReaderCall_regs {l ds H} (cut : CutState l .checkpoint ds H) :
    let s := atPrefix l ds
    let c := checkpointReaderCall s
    c.rsp = reg s .rsp ∧ c.mem = s.external ∧
      word c.args 6 = c.rsp + 104 ∧ word c.args 7 = reg s .rdi ∧
      word c.args 9 = reg s .r9 ∧ word c.args 8 = reg s .r8 ∧
      word c.args 1 = reg s .rcx ∧ word c.args 53 = 0x418078 ∧
      c.args[22].get 1 = 0 := by
  let s := atPrefix l ds
  let c := checkpointReaderCall s
  obtain ⟨_, _, _, _, inner, depth, _, _⟩ := cut.saved
  obtain ⟨_, _, rsiEq, _, _, _, _⟩ := inner
  have hRsp : c.rsp = reg s .rsp := by simp only [c, checkpointReaderCall, Call.rsp, word, argsOf_get]; rfl
  have hRsi : word c.args 6 = reg s .rsi := by simp only [c, checkpointReaderCall, word, argsOf_get]; rfl
  have hRdi : word c.args 7 = reg s .rdi := by simp only [c, checkpointReaderCall, word, argsOf_get]; rfl
  have hR9 : word c.args 9 = reg s .r9 := by simp only [c, checkpointReaderCall, word, argsOf_get]; rfl
  have hR8 : word c.args 8 = reg s .r8 := by simp only [c, checkpointReaderCall, word, argsOf_get]; rfl
  have hRcx : word c.args 1 = reg s .rcx := by simp only [c, checkpointReaderCall, word, argsOf_get]; rfl
  have hCfg : word c.args 6 = c.rsp + 104 := by
    rw [hRsi, hRsp, rsiEq]
    change (reg _ .rsp - 968) + 80 = reg s .rsp + 104
    rw [← depth]
    change (reg s .rsp + BitVec.ofNat 64 24) + 80 = reg s .rsp + 104
    bv_omega
  exact ⟨hRsp, rfl, hCfg, hRdi, hR9, hR8, hRcx, cut.extra.locals.fs, cut.extra.locals.df⟩

/-- Parts-based version of `checkpointFileOriginAndCloseSite` working at any
    machine state `s` (including `withNofile5 s`). -/
theorem checkpointFileOriginAndCloseSite_of_parts {l ds H s}
    (slot : CheckpointSlot l ds H s)
    (files : Concrete.StdioInv l s H)
    (kernel : Concrete.KernelFacts l s)
    (reentry : Concrete.Reentry s)
    (dataRoom : DataRoom s.external H (Budget.need allocationBytes))
    (safe : Spec.Llama2c.Safe l.initial s l.tid l.ports)
    (current : s.external.current = some l.tid)
    (reader : Call) (rsp : reader.rsp = reg s .rsp)
    (mem : reader.mem = s.external)
    (cfg : word reader.args 6 = reader.rsp + 104)
    (path : word reader.args 7 = reg s .rdi)
    (dest : Destinations (atFopen reader).args (atFopen reader).rsp)
    (fs : word reader.args 53 = 0x418078)
    (p : FileMalloc l)
    (ctxEq : p.a = checkpointFopenContext l H reader (reg s .rdi)) :
    ∃ pages₀, FileOrigin p pages₀ ∧ B16CloseSite l p := by
  have hCaller : p.a.caller = atFopen reader := by rw [ctxEq]; rfl
  have hEnv : p.a.E = heapEnv l := by rw [ctxEq]; rfl
  have hTp : p.a.tp = 0x418078 := by rw [ctxEq]; rfl
  have hModel : p.a.checkpoint = l.ports.model := by rw [ctxEq]; rfl
  have hOld : p.a.old = 0 := by rw [ctxEq]; rfl
  have hKeep : ∀ x ∈ checkpointCloseKeep p.a.caller.rsp (reg s .rdi), x ∈ p.a.keep := by
    rw [ctxEq]
    exact checkpointCloseKeep_sub_open
  obtain ⟨geo, _, _, _⟩ := checkpointFopenCallerAndStatics_of_parts slot files dataRoom reader rsp mem fs
  have hStart : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488 := by
    rw [ctxEq]; exact geo.heap
  have hDest : Destinations p.a.caller.args p.a.caller.rsp := hCaller ▸ dest
  obtain ⟨pages₀, origin⟩ :=
    p.atCheckpoint slot files safe reader rsp mem cfg fs hCaller hEnv hTp hModel hOld
  refine ⟨pages₀, origin, ?_⟩
  exact checkpointB16CloseSite_of_parts slot kernel files reentry current reader rsp mem path origin hCaller hStart hKeep hDest

/-- `checkpointFileOriginAndCloseSite_of_parts` with the canonical `fclose`
    context of the b16 close site (`B16CloseContext`). -/
theorem checkpointFileOriginAndCloseContext_of_parts {l ds H s}
    (slot : CheckpointSlot l ds H s)
    (files : Concrete.StdioInv l s H)
    (kernel : Concrete.KernelFacts l s)
    (reentry : Concrete.Reentry s)
    (dataRoom : DataRoom s.external H (Budget.need allocationBytes))
    (safe : Spec.Llama2c.Safe l.initial s l.tid l.ports)
    (current : s.external.current = some l.tid)
    (reader : Call) (rsp : reader.rsp = reg s .rsp)
    (mem : reader.mem = s.external)
    (cfg : word reader.args 6 = reader.rsp + 104)
    (path : word reader.args 7 = reg s .rdi)
    (dest : Destinations (atFopen reader).args (atFopen reader).rsp)
    (fs : word reader.args 53 = 0x418078)
    (p : FileMalloc l)
    (ctxEq : p.a = checkpointFopenContext l H reader (reg s .rdi)) :
    ∃ pages₀, FileOrigin p pages₀ ∧ B16CloseContext l p (reg s .rdi) := by
  have hCaller : p.a.caller = atFopen reader := by rw [ctxEq]; rfl
  have hEnv : p.a.E = heapEnv l := by rw [ctxEq]; rfl
  have hTp : p.a.tp = 0x418078 := by rw [ctxEq]; rfl
  have hModel : p.a.checkpoint = l.ports.model := by rw [ctxEq]; rfl
  have hOld : p.a.old = 0 := by rw [ctxEq]; rfl
  have hKeep : ∀ x ∈ checkpointCloseKeep p.a.caller.rsp (reg s .rdi), x ∈ p.a.keep := by
    rw [ctxEq]
    exact checkpointCloseKeep_sub_open
  obtain ⟨geo, _, _, _⟩ := checkpointFopenCallerAndStatics_of_parts slot files dataRoom reader rsp mem fs
  have hStart : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488 := by
    rw [ctxEq]; exact geo.heap
  have hDest : Destinations p.a.caller.args p.a.caller.rsp := hCaller ▸ dest
  obtain ⟨pages₀, origin⟩ :=
    p.atCheckpoint slot files safe reader rsp mem cfg fs hCaller hEnv hTp hModel hOld
  refine ⟨pages₀, origin, ?_⟩
  exact checkpointB16CloseContext_of_parts slot kernel files reentry current reader rsp mem path origin hCaller hStart hKeep hDest

/-- Any `FileMalloc l` anchored at `checkpointFopenContext` automatically
    carries both `FileOrigin p pages₀` and `B16CloseSite l p`. -/
theorem checkpointFileOriginAndCloseSite {l ds H} (cut : CutState l .checkpoint ds H)
    (safe : Spec.Llama2c.Safe l.initial (atPrefix l ds) l.tid l.ports)
    (current : (atPrefix l ds).external.current = some l.tid)
    (reader : Call) (rsp : reader.rsp = reg (atPrefix l ds) .rsp)
    (mem : reader.mem = (atPrefix l ds).external)
    (cfg : word reader.args 6 = reader.rsp + 104)
    (path : word reader.args 7 = reg (atPrefix l ds) .rdi)
    (sizeReg : word reader.args 9 = reg (atPrefix l ds) .r9)
    (dataReg : word reader.args 8 = reg (atPrefix l ds) .r8)
    (fdReg : word reader.args 1 = reg (atPrefix l ds) .rcx)
    (fs : word reader.args 53 = 0x418078)
    (p : FileMalloc l)
    (ctxEq : p.a = checkpointFopenContext l H reader (reg (atPrefix l ds) .rdi)) :
    ∃ pages₀, FileOrigin p pages₀ ∧ B16CloseSite l p :=
  checkpointFileOriginAndCloseSite_of_parts cut.extra cut.files cut.kernel cut.reentry
    (checkpointFopenDataRoom cut.heap cut.extra.noHeapSinceLaunch cut.kernel.dataLimit)
    safe current reader rsp mem cfg path
    (Destinations.atCheckpoint cut reader rsp sizeReg dataReg fdReg) fs p ctxEq

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader

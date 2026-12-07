import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFacts
import ProvableZdr.Llama2c.BuildTokenizer.Machine.NulStoreStage

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio

open Llama2c.BuildTokenizer.Machine.BackFacts

open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Llama2c.BuildTokenizer Llama2c.Calls Img
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem pushStaticLoad {l entry H₀ ds J} {s y : KernelState} {val : BitVec 64}
    (frame : TokFrame l entry H₀ ds J s 72)
    (stored : y.external = memStore s.external (reg (atPrefix l entry) .rsp - 80) val)
    {p : Ptr} {bits : Nat} (hi : p.toNat + bits / 8 ≤ 0x419000) :
    memLoad y.external p bits = memLoad s.external p bits := by
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  have fr : KeptBytes s.external y.external [(S - 80, 8)] := stored ▸ KeptBytes.store _ _ _
  have w := frame.heap.window
  have floorW : 0x419000 ≤ root.toNat - 32712 := frame.layout.stackBase
  have pos80 : (root - BitVec.ofNat 64 1056).toNat = root.toNat - 1056 := w.at_ (k := 1056) (by decide)
  have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root]; bv_omega
  have rd80 := w.readAt (k := 1056) (n := 8) (by decide) (by decide)
  apply fr.load (Nat.le_trans hi (by decide))
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  rw [eq80]
  exact w.injective.apart (Nat.le_trans hi (by decide)) rd80.1 (.inl (by dsimp only; rw [pos80]; have := w.low; omega))

private theorem pushAllocBytes {l entry H₀ ds J} {s y : KernelState} {val : BitVec 64}
    (frame : TokFrame l entry H₀ ds J s 72)
    (stored : y.external = memStore s.external (reg (atPrefix l entry) .rsp - 80) val)
    {q : Ptr} {m : Nat} (ownQ : (q, m) ∈ J.allocs) :
    BytesKept s.external y.external [(q, m)] := by
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  have fr : KeptBytes s.external y.external [(S - 80, 8)] := stored ▸ KeptBytes.store _ _ _
  have inv := frame.heap.inv
  have w := frame.heap.window
  have rdQ := (FileHeap.allocationAccess inv ownQ).1
  have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root]; bv_omega
  have rd80 := w.readAt (k := 1056) (n := 8) (by decide) (by decide)
  have sub80 : Within (S - 80, 8) (root - 32712, 32712 + 56) := Llama2c.Calls.HeapHere.within w ⟨1056, by decide, by change 8 ≤ 1056 + 56; decide, eq80⟩
  have dj : NumDisjoint (q, m) (S - 80, 8) :=
    NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub80 (alloc_foreign inv ownQ frame.layout.stackForeign)
  intro r hr idx hidx
  obtain rfl := List.mem_singleton.mp hr
  have posB := toNat_add_ofNat rdQ.1 hidx
  have subB : Within (q + BitVec.ofNat 64 idx, 1) (q, m) := by unfold Within; dsimp only at posB ⊢; rw [posB]; omega
  apply fr.bytes _ (by rw [posB]; have := rdQ.1; omega)
  intro w' hw'; obtain rfl := List.mem_singleton.mp hw'
  exact w.injective.apart (by rw [posB]; have := rdQ.1; omega) (eq80 ▸ rd80.1)
    (NumDisjoint.within subB ⟨Nat.le_refl _, Nat.le_refl _⟩ dj)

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

private abbrev fixedRanges : List Range := FileHeap.staticRanges ++ [(0x417324,4)]

private theorem fixedReadable {l s J fp} (files : PipeStdioInv l (FileHeap.owns J) [⟨fp,.tokenizer⟩] s)
    (tidRead : Readable s.external 0x4180a8 4) {x : Range} (hx : x ∈ fixedRanges) :
    Readable s.external x.1 (max 1 x.2) := by
  have p416 : Readable s.external 0x416fc0 8 := (files.references (0x416fc0, stderr) (by decide)).1
  have p417 : Readable s.external 0x417361 1 := files.noThreads.1
  rcases List.mem_append.mp hx with statics | groupSize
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
    · exact files.noThreads.1
    · exact files.needLocks.1
    · exact files.listLock.1
    · exact files.listHead.1
  · obtain rfl := List.mem_singleton.mp groupSize
    exact samePageReadable p417 (by decide) (by decide) (fun i hi => by change (0x417324 + i) / 4096 = 0x417361 / 4096; omega)

private theorem fixedOff {E H m} (inv : HeapInv E m H)
    (dataSeg : (0x416fa0, 0x1220) ∈ E.foreign) {x : Range} (hx : x ∈ fixedRanges) :
    (∀ r ∈ H.regions, NumDisjoint (keepRange x) r.range) ∧
      NumDisjoint x (ctxAddr, ctxSize) ∧ NumDisjoint x (errnoAddr 0x418078, 4) := by
  have bounds : ∀ r ∈ fixedRanges, Within (keepRange r) (0x416fa0, 0x1220) ∧
      NumDisjoint r (ctxAddr, ctxSize) ∧ NumDisjoint r (errnoAddr 0x418078, 4) := by
    unfold Within NumDisjoint
    decide +kernel
  obtain ⟨withinData,ctx,err⟩ := bounds x hx
  exact ⟨fun r hr => (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ withinData
    (inv.1.regionsForeign r hr _ dataSeg)).symm, ctx, err⟩

private theorem closeKeptRange {d : Call} {R : Ptr} (sp : d.rsp=R-1056) {x}
    (member : x∈Llama2c.ReadCheckpoint.closeKeep d.rsp 1112) : x∈fixedRanges ∨ InWindow R 32712 56 (keepRange x) := by
  rcases List.mem_append.mp member with earlier | words
  · rcases List.mem_append.mp earlier with fixed | top
    · exact .inl (List.mem_append_left _ fixed)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at top
    rcases top with rfl | rfl
    · exact .inl (by decide)
    · exact .inr ⟨1056,by decide,by change 1112≤1056+56; decide,sp⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp words
  have bound := List.mem_range.mp hi
  right; refine ⟨1056+8*i,by omega,by dsimp only; omega,?_⟩
  rw [sp,BitVec.ofNat_add]; bv_omega

/-- Build the fclose entry facts at the block-20 landing. -/
theorem backPrepare {l entry H₀ ds J fp}
    (cut : CutState l .tokenizer entry H₀)
    (head : LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp)
    (extra : LoopExtra l entry H₀ ds J (atPrefix l ds) fp 32000)
    (consumed : Fflush.consumed (atPrefix l ds).external fp)
    (closed : heapCallsClosed l ds) :
    Prepare l ds J := by
  -- The terminal cursor also discharges consumption inside tokFcloseTimerReady.
  clear consumed
  intro p k w y land
  let s := atPrefix l ds
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  let g : KernelState := {s with external := k}
  let c : Call := ⟨w, y.machine.external⟩
  have v4 : word (regs l ds) 4 = S - 72 :=
    (argsOf_get64 _ 4 (by decide)).trans head.frame.rsp
  have slotEq : Build.slot (regs l ds) = S - 80 := by
    unfold Build.slot
    rw [v4]; bv_omega
  have sp : c.rsp = root - 1056 := by
    change word w 4 = _
    rw [land.args.stack, slotEq]
    dsimp [root]; bv_omega
  have fpEq : Fclose.fp c = fp := land.args.file.trans
    ((argsOf_get64 _ 12 (by decide)).trans head.registers.2.2.1)
  have stored : y.machine.external = memStore k (S - 80) (0x4044db#64) := by
    rw [land.store]; unfold Build.pushed; rw [slotEq]; rfl
  obtain ⟨moved,_⟩ := head.frame.timers extra.physical.safe land.timers
  have physG : AllocatorReplies.PhysicalFacts l g := PhysicalFacts.timers extra.physical land.timers
  have fileK : FileStateAt l J g fp (Build.filePos 32000) := head.file.timers land.timers
  obtain ⟨_,own,_,_⟩ := fileK.stdio.heapFiles ⟨fp,.tokenizer⟩ List.mem_cons_self
  have win := moved.heap.window
  have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root]; bv_omega
  have wr : Writable code k (S - 80) 8 := eq80 ▸ win.writeAt (k := 1056) (by decide) (by decide)
  have fr : KeptBytes k y.machine.external [(S - 80, 8)] := stored ▸ KeptBytes.store _ _ _
  have ret : c.ret = 0x4044db := by
    change memLoad y.machine.external c.rsp 64 = _
    have cslot : c.rsp = S - 80 := land.args.stack.trans slotEq
    rw [stored, cslot]
    exact memLoad_memStore_kernel code k _ (by decide) (by decide) _ wr
  obtain ⟨b,eqb⟩ := fr.eq
  have backing : y.machine.external = {g.external with backing := y.machine.external.backing} := by
    change y.machine.external = {k with backing := y.machine.external.backing}
    rw [eqb]
  have kernel := kernelOnMain (z := y.machine) moved.kernel backing fr.nextPage
  have files : Files k (memStore k (S - 80) (0x4044db#64)) :=
    Files.store ⟨physG.apart,rfl,fun _ _ _ _ => rfl⟩ wr
  rw [← stored] at files
  have phys : AllocatorReplies.PhysicalFacts l y.machine := physG.backing backing ⟨files.2.1,files.2.2⟩
    ⟨fun q hq => fr.nextPage ▸ physG.space.allocated.files q (files.2.1 ▸ hq),
     fun a q off found => fr.nextPage ▸ physG.space.allocated.mapped a q off (fr.space ▸ found)⟩ files.1
  have fileY := fileStateAt_of_kept (s := s) (y := y.machine) moved.heap.inv fr
    (fun _ hi => pushStaticLoad moved stored (Nat.le_trans hi (by decide)))
    (pushAllocBytes moved stored own) phys.pipe fileK
  have wide := moved.heap.kept fr (fun x hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨1056, by decide, by change 8 ≤ 1056 + 56; decide, eq80⟩)
  have fixedHeap : HeapHere (heapEnv l) J 0x418078 fixedRanges c.mem root 32712 56 :=
    { wide with
      keepOff := fun _ hx => fixedOff wide.inv moved.layout.dataSeg hx
      keepMapped := fun _ hx => fixedReadable fileY.stdio (fr.readable moved.shutdown.tid) hx }
  have spOuter : c.rsp = (mainCaller (atPrefix l entry)).rsp - 1056 := by
    rw [mainCaller_rsp]; exact sp
  obtain ⟨geo, here⟩ := Build.mainNestedHeap (outer := mainCaller (atPrefix l entry)) (d := c)
    (newKeep := Llama2c.ReadCheckpoint.closeKeep c.rsp 1112) (tp := 0x418078) (keep := fixedRanges)
    (E := heapEnv l) (H := J) spOuter
    (by rw [mainCaller_rsp]; exact moved.layout) (by rw [mainCaller_rsp]; exact fixedHeap)
    (by decide : 1056 + 2208 ≤ 32712) (fun _ hx => closeKeptRange spOuter hx) own
  have pos : c.rsp.toNat = root.toNat - 1056 := by rw [sp]; exact win.at_ (by decide)
  have align : c.rsp.toNat % 16 = 8 := by
    have abi : root.toNat % 16 = 8 := cut.extra.1.abi
    have low : 32712 ≤ root.toNat := win.low
    omega
  have fs := (congrArg (Value.get 64) (land.args.kept.get 53 (by decide) (by decide))).trans head.frame.fs
  have df := (congrArg (Value.get 1) (land.args.kept.get 22 (by decide) (by decide))).trans head.frame.df
  have ready := tokFcloseTimerReady (c := c) (s := y.machine) geo here
    (by rw [fpEq]; exact fileY.stdio) rfl (by rw [fpEq]; exact fileY.cursor)
    (show c.Returnable from ⟨by simpa using here.window.readAt (k := 0) (n := 8) (by decide) (by decide),
      ret ▸ (by decide)⟩) align fs df
  have live : (4,4) ∈ entryMap (Fn.fclose.live 0) := by decide +kernel
  have val : (argsOf (Machine.ThreadContext.capture y.machine))[4] = w[4] := by
    rw [argsOf_get, Reg.ofContext_capture]
    exact (land.active.relation.boundary.at_knows 4 4 live).2.symm
  have rspY : reg y.machine .rsp = c.rsp :=
    (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) val)
  have outside : OrdinaryTravel.OutsideHeap l ds := closed
  exact {
    ready := ready
    returnPC := ret
    floor := by rw [rspY]; have := geo.stackBase; omega
    room := ⟨Nat.le_trans (by decide : 56 ≤ 2208) here.window.low, by
      apply Nat.le_trans _ cut.extra.1.top
      change c.rsp.toNat + 8 ≤ root.toNat + 56
      omega⟩
    stack := here.window.foreignAt (k := 56) geo.stackForeign (by decide) (by decide)
    global := dataForeign geo.data (by decide) (by decide)
    child := HeapHere.offWindow here.stackOff here.window ⟨32,by decide,by change 8 ≤ 32 + 1112; decide,rfl⟩
    injective := here.window.injective
    closed := outside.travel ⟨p,rfl⟩ land.outside.noEntry
    heap := heapOnMain head.heap (OrdinaryTravel.noReturn land.outside.noEntry outside.noCrossing)
      (by rw [land.state]; exact here.inv)
    physical := phys
    kernel := kernel }

end ProvableZdr.Llama2c.Parts.Tokenizer

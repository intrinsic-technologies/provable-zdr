import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeaderReadProof
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadCall
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortReadExit

/-! Discharged `headerRead`: from `HeaderEntry` at block 8 (`0x40440b`)
    through header `fread` (`FreadCurrent.regularReadSpec` +
    `headerReadReady`, `headerReadPost`, and `FreadCall.tokFreadToCut` over
    `freadClosure`) and block 9 (`guardWalk .header`) to `HeaderDone` at block 10
    (`0x40442e`), routing short reads directly to `shortReadExitOfCut` at
    block 22 (`0x4044ee`). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.Calls

set_option maxRecDepth 16000

private theorem liveRetV5 : ∀ i ∈ ([4, 5, 12, 13, 15, 22, 53] : List Nat),
    (i, i) ∈ entryMap (Fn.build_tokenizer.live 9) := by decide +kernel

private theorem liveDoneV5 : ∀ i ∈ ([4, 5, 12, 13, 15, 22, 53] : List Nat),
    (i, i) ∈ entryMap (Fn.build_tokenizer.live 10) := by decide +kernel

private theorem liveShortV5 : ∀ i ∈ ([4, 5, 22, 53] : List Nat),
    (i, i) ∈ entryMap (Fn.build_tokenizer.live 22) := by decide +kernel

private theorem liveRaxV5 : (0, 0) ∈ entryMap (Fn.build_tokenizer.live 8) := by decide +kernel

private theorem blockValV5 {label : Nat} {body} {y : State image} {tid v m}
    (active : AtThread tid y (Build.block label body v m entryStack)) (i : Nat) (hi : i < Reg.count)
    (live : (i, i) ∈ instrs.knows (Build.block label body v m entryStack)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = v[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i live).2.symm

private theorem objectAddrV5 (S : BitVec 64) (off : Nat) (h : off ≤ 600) :
    S + 8 + 368 + BitVec.ofNat 64 off = (S + 8 + 968) - BitVec.ofNat 64 (600 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]; bv_omega

private theorem tableAddrV5 (S : BitVec 64) (off : Nat) (h : off ≤ 568) :
    S + 8 + 368 + 32 + BitVec.ofNat 64 off = (S + 8 + 968) - BitVec.ofNat 64 (568 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]; bv_omega

private theorem byteAddrV5 (S : BitVec 64) (u : Nat) :
    S + 8 + 368 + BitVec.ofNat 64 (2 * u) + 32 = (S + 8 + 368 + 32) + BitVec.ofNat 64 (2 * u) := by
  bv_omega

private theorem byteAddr1V5 (S : BitVec 64) (u : Nat) :
    S + 8 + 368 + BitVec.ofNat 64 (2 * u) + 32 + 1 = (S + 8 + 368 + 32) + BitVec.ofNat 64 (2 * u + 1) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem timersPipesV5 {a b : KernelData} (t : TimersExpired a b) : b.pipes = a.pipes := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem keptPipesV5 {a b : KernelData} {W : List Range} (h : KeptBytes a b W) : b.pipes = a.pipes := by
  obtain ⟨_, rfl⟩ := h.eq; rfl

private theorem dataPipesV5 {c k buf size pages raw out} {f : ReadFileVector.File c k}
    (d : ReadFile.Data f buf size pages raw out) : out.pipes = k.pipes := by
  cases d with
  | error _ => rfl
  | copied _ _ _ _ _ fr _ _ => obtain ⟨_, rfl⟩ := fr.eq; rfl

private theorem readFileCurrent_pipes {a o rs}
    (p : ReadFileCurrent.timerSpec.post a o rs) (r : ReadFileCurrent.TimerReady a) :
    o.store.pipes = a.caller.mem.pipes := by
  obtain ⟨start, nominal, prior, core, finalTimes, _⟩ := p
  obtain ⟨_, _, before, _, tid, raw, out, m, v, file, _, _, cur, inc, _, _, _, _, _, _, _, _, data, back, actual⟩ := core
  obtain ⟨_, stores, _⟩ := actual.writes r.scratch (ReadFile.Across.of_dataAfter prior inc cur data back)
  exact (timersPipesV5 finalTimes).trans
    ((keptPipesV5 stores).trans
      ((congrArg KernelData.pipes back.eq_tasks).trans
        ((dataPipesV5 data).trans
          ((congrArg KernelData.pipes inc.eq_tasks).trans
            ((timersPipesV5 prior).trans (keptPipesV5 (ReadRequest.frame a.caller a.buf)))))))

private theorem freadCurrent_pipes {c o log} (post : FreadCurrent.regularSpec.post c o log) :
    o.store.pipes = c.mem.pipes := by
  obtain ⟨nominal, _, res, _, finalTimes, _⟩ := post
  have histPipes : ∀ {n m rs}, FreadCurrent.History c n m rs → m.pipes = c.mem.pipes := by
    intro n m rs past
    induction past with
    | start init => exact keptPipesV5 init.frame
    | next _ step _ ih =>
      obtain ⟨u, mode, _, _, child⟩ := step.oriented
      exact (readFileCurrent_pipes step.result step.ready).trans
        ((keptPipesV5 (child.memory ▸ KeptBytes.store u.store (Fread.childSlot c) Fread.dataPC)).trans
          ((keptPipesV5 mode.frame).trans ih))
  have nomPipes : nominal.store.pipes = c.mem.pipes := by
    cases res with
    | full past _ => exact histPipes past
    | sticky past _ stopped _ =>
      obtain ⟨_, mode, _, store⟩ := stopped
      rw [store]; exact (keptPipesV5 mode.frame).trans (histPipes past)
    | stopped past _ step _ store _ =>
      obtain ⟨u, mode, _, _, child⟩ := step.oriented
      rw [store]
      exact (readFileCurrent_pipes step.result step.ready).trans
        ((keptPipesV5 (child.memory ▸ KeptBytes.store u.store (Fread.childSlot c) Fread.dataPC)).trans
          ((keptPipesV5 mode.frame).trans (histPipes past)))
  exact (timersPipesV5 finalTimes).trans nomPipes

private theorem popHeaderCurrent {c : Call} {o rs}
    (post : FreadCurrent.regularReadSpec.post c o rs) (returnPC : c.ret = Build.Field.header.pc) :
    Thread.ret image (Build.frames 9 0x404424 entryStack) o =
      .next (Build.block 9 Build.Field.header.afterBody o.values o.store entryStack) := by
  obtain ⟨nominal, abi, _, _, _, same⟩ := post
  have tag : o.tag = nominal.tag := by rw [same]
  unfold Build.frames
  rw [Thread.ret_call, tag, abi.1, returnPC, ite_eq_left (by decide), Thread.enter_of_func Build.lookup]
  rfl

/-- Discharged B3 launch-uniform cost on `FreadCurrent.regularReadSpec` +
    `ShortReadExit` (zero external `readBudget`). -/
noncomputable def headerCost (l : Launch) : Nat :=
  ((shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external)) +
    (callsBudget image "fread" FreadCurrent.regularReadSpec 4 + 1 + armedCount l.initial.external) +
    (callLength .header + armedCount l.initial.external)

/-- The tokenizer front invariants at entry to the header fread. -/
structure FrontPreserved (l : Launch) (entry : List Decision) (H₀ J : HeapState)
    (x : State image) (fp : Ptr) : Prop where
  zero : (Memory.space x.machine.external).mappingAt? 0 = none
  fresh : ∀ n, (fp, n) ∉ H₀.allocs
  stdioImage : StdioImageFacts l x.machine
  controls : FrontControls (atPrefix l entry) (argsOf (Machine.ThreadContext.capture x.machine))
  retained : ∀ r ∈ H₀.allocs, r ∈ J.allocs
  memory : FrontMemory (atPrefix l entry) H₀ x.machine.external

/-- The successful header call, with its actual arguments, result and timer
    transitions from block 8 through the guard at block 10. -/
def HeaderReadTrace (source : State image → Prop) (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (z : State image) (tables : Tables) (fp : Ptr) : Prop :=
  ∃ start x v k w out rs,
    start <+: ds ∧ source x ∧ HeaderEntry l entry H₀ start J x tables fp ∧
    Running x l.tid (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack) ∧
    TimersExpired x.machine.external k ∧ Build.ReadArgs .header v w k ∧
    FreadCurrent.RegularReady (Build.readCtx .header v w k) ∧
    FreadCurrent.regularReadSpec.post (Build.readCtx .header v w k) out rs ∧
    Llama2c.word out.values 0 = 1 ∧ TimersExpired out.store z.machine.external ∧
    (argsOf (Machine.ThreadContext.capture z.machine))[39] = out.values[39]

abbrev HeaderReadHandoff (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (z : State image) (tables : Tables) (fp : Ptr) : Prop :=
  HeaderReadTrace (fun x => FrontPreserved l entry H₀ J x fp) l entry H₀ ds J z tables fp

set_option maxHeartbeats 2400000 in
private theorem headerAfterReadV5 {source : State image → Prop} {l entry H₀ start J x tables fp b v p k w} {y y1 : State image} {p' i out rs}
    (cut : CutState l .tokenizer entry H₀)
    (h : HeaderEntry l entry H₀ start J x tables fp)
    (preserved : source x)
    (run₀ : Running x l.tid (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack))
    (scores : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (init : J.ctx.initDone ≠ 0)
    (times : TimersExpired x.machine.external k) (args : Build.ReadArgs .header v w k)
    (outside : OutsidePrefix l start p)
    (stored : y.machine.external = Build.pushed v (Build.Field.header.store v k) Build.Field.header.pc)
    (frame80 : TokFrame l entry H₀ (start ++ p) J y.machine 80) (heapY : HeapAt l (start ++ p) J)
    (physY : AllocatorReplies.PhysicalFacts l y.machine)
    (fileK : FileStateAt l J { y.machine with external := k } fp 0)
    (ready : FreadCurrent.RegularReady (Build.readCtx .header v w k))
    (phys1 : AllocatorReplies.PhysicalFacts l y1.machine) (kernel1 : KernelFacts l y1.machine)
    (walk1 : CallLegs.WalkReceipts l ((start ++ p) ++ (p' ++ [.run i])) (start ++ p) ((start ++ p) ++ (p' ++ [.run i])))
    (noE : OrdinaryTravel.NoEntry l (start ++ p) ((start ++ p) ++ (p' ++ [.run i])))
    (ag1 : Agrees instrs.lifting y1)
    (run1 : Running y1 l.tid (Build.block 9 Build.Field.header.afterBody out.values out.store entryStack))
    (only1 : OnlyTask y1.machine l.tid)
    (ex1 : (Ladder.trace P l.initial (((start ++ p) ++ p') ++ [.run i])).ending = .exhausted)
    (at1 : atPrefix l (((start ++ p) ++ p') ++ [.run i]) = y1.machine)
    (store1 : out.store = y1.machine.external)
    (postC : FreadCurrent.regularReadSpec.post (Build.readCtx .header v w k) out rs)
    (next : ∀ {ds' x'}, HeaderDone l entry H₀ ds' J x' tables fp →
      HeaderReadTrace source l entry H₀ ds' J x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) (((start ++ p) ++ p') ++ [.run i]) y1.machine
      ((b + (shortReadBudget + armedCount l.initial.external)) + (2 + armedCount l.initial.external)) := by
  let S := reg (atPrefix l entry) .rsp
  have act0 : AtThread l.tid x (readThread .header v x.machine.external) := ⟨h.agrees, run₀⟩
  have x4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72 :=
    ((argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (readVal act0 4 (by decide) (by decide)))).symm.trans
      h.frame.rsp
  have x5 : Llama2c.word v 5 = S + 8 + 368 :=
    ((argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (readVal act0 5 (by decide) (by decide)))).symm.trans
      h.frame.rbp
  have x53 : Llama2c.word v 53 = 0x418078 :=
    (congrArg (Value.get 64) (readVal act0 53 (by decide) (by decide))).symm.trans h.frame.fs
  have dstEq : Build.Field.header.dst v k = S + 8 + 368 + 28 := by change Llama2c.word v 5 + 28 = _; rw [x5]
  have sizeEq : (Build.Field.header.size v).toNat = 4 := rfl
  obtain ⟨mem, keptK, stdio1, short_, full⟩ := headerReadPost (objectKeep l entry) cut h run₀ times args stored
    (by rw [dstEq, sizeEq]; exact objectKeepIn frame80.heap.window) frame80 physY fileK postC
  obtain ⟨nominal, ret, result, df0, _, eqo⟩ := id postC
  have vals : out.values = nominal.values := by rw [eqo]
  have act1 : AtThread l.tid y1 (Build.block 9 Build.Field.header.afterBody out.values out.store entryStack) := ⟨ag1, run1⟩
  have r1 (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 12, 13, 15, 22, 53] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture y1.machine))[j] = out.values[j] := blockValV5 act1 j hj (liveRetV5 j m)
  obtain ⟨_, retSp, cs⟩ := ret
  have rsp1 : reg y1.machine .rsp = S - BitVec.ofNat 64 72 := by
    have e := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (r1 4 (by decide) (by decide)))
    change _ = Llama2c.word out.values 4 at e
    refine e.trans ?_
    rw [vals, retSp]
    change Llama2c.word w 4 + 8 = _
    rw [args.stack]; change Llama2c.word v 4 - 8 + 8 = _; rw [x4]; bv_omega
  have rbp1 : reg y1.machine .rbp = S + 8 + 368 := by
    have e := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (r1 5 (by decide) (by decide)))
    change _ = Llama2c.word out.values 5 at e
    refine e.trans ?_
    rw [vals, cs.2.1]
    change Value.get 64 w[5] = _
    rw [args.bp]; exact x5
  have fs1 : Llama2c.word (argsOf (Machine.ThreadContext.capture y1.machine)) 53 = 0x418078 := by
    change Value.get 64 _ = _
    rw [r1 53 (by decide) (by decide), vals]
    have c1 := congrArg Prod.fst cs.2.2.2.2.2.2
    have c2 := congrArg Prod.fst args.controls
    simp only [savedControls] at c1 c2
    rw [c1, c2]; exact x53
  have df1 : (argsOf (Machine.ThreadContext.capture y1.machine))[22].get 1 = 0 := by
    rw [r1 22 (by decide) (by decide), vals]; exact df0
  have pc1 : Thread.pc image (Build.block 9 Build.Field.header.afterBody out.values out.store entryStack) = some 0x404424 := by
    rw [builderPc rfl, show (Build.block 9 Build.Field.header.afterBody out.values out.store entryStack).label = 9 from rfl,
      show (Build.block 9 Build.Field.header.afterBody out.values out.store entryStack).index = 0 from rfl]
    decide +kernel
  have re1 := FrontPC.reentry .freadBack ag1 run1 (ripOfPc ag1 run1 pc1)
  have pre : (start ++ p) ++ (p' ++ [.run i]) = ((start ++ p) ++ p') ++ [.run i] := by simp only [List.append_assoc]
  have frame1 : TokFrame l entry H₀ (((start ++ p) ++ p') ++ [.run i]) J y1.machine := by
    rw [← pre]
    exact (TokFrame.ofMem frame80 (store1 ▸ mem) rsp1 rbp1 fs1 df1 kernel1 re1 init).travel walk1
  have closedC := frame80.outside cut.closed
  have gap1 := OrdinaryTravel.noReturn noE closedC.noCrossing
  have heap1 : HeapAt l (((start ++ p) ++ p') ++ [.run i]) J := by
    rw [← pre]; exact heapOnMain heapY gap1 (by rw [pre, at1]; exact frame1.heap.inv)
  have census1 : FrontBound l (((start ++ p) ++ p') ++ [.run i]) 3 := by
    rw [← pre]
    exact Llama2c.MapWeights.PageAllowance.travel (Llama2c.MapWeights.PageAllowance.travel h.receipts
      (OrdinaryTravel.noReturn outside.noEntry (h.frame.outside cut.closed).noCrossing)) gap1
  have src1 : GuardSource l y1 := ⟨kernel1, phys1⟩
  have run1' : Running y1 l.tid (guardThread .header out.values y1.machine.external) := by
    rw [← store1]; exact run1
  have actX : AtThread l.tid x (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack) := ⟨h.agrees, run₀⟩
  have rax : Llama2c.word v 0 = fp :=
    ((argsOf_get64 _ 0 (by decide)).symm.trans (congrArg (Value.get 64) (blockValV5 actX 0 (by decide) liveRaxV5))).symm.trans
      h.fpAt
  have walked := guardWalk (f := .header) (entry := entry) src1 ex1 at1 ag1 run1' only1
    (b := b + (shortReadBudget + armedCount l.initial.external))
    (fun {now z th} gpos ag2 run2 only2 pc2 => by
      obtain ⟨q, k2, w2, rfl, outside2, state2, times2, kept2, storeZ, rfl, active2, onlyZ⟩ := gpos.atTarget src1 run2 pc2
      obtain ⟨frameG, _⟩ := frame1.timers phys1.safe times2
      have physZ := physicalSameStore (PhysicalFacts.timers phys1 times2) (s' := z.machine) storeZ
      have keptR (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat))
          (zv : (argsOf (Machine.ThreadContext.capture z.machine))[j] = w2[j]) :
          (argsOf (Machine.ThreadContext.capture z.machine))[j] = (argsOf (Machine.ThreadContext.capture y1.machine))[j] := by
        rw [zv, kept2.get j hj (by intro h19; simp at m h19; omega), r1 j hj (by simp at m ⊢; omega)]
      have closedR := frame1.outside cut.closed
      have gapZ := OrdinaryTravel.noReturn outside2.noEntry closedR.noCrossing
      have censusZ : FrontBound l ((((start ++ p) ++ p') ++ [.run i]) ++ q) 3 := Llama2c.MapWeights.PageAllowance.travel census1 gapZ
      have assemble (zv : ∀ j (hj : j < Reg.count), j ∈ ([4, 5, 22, 53] : List Nat) →
          (argsOf (Machine.ThreadContext.capture z.machine))[j] = w2[j]) (reZ : Reentry z.machine) :
          TokFrame l entry H₀ ((((start ++ p) ++ p') ++ [.run i]) ++ q) J z.machine ∧
            HeapAt l ((((start ++ p) ++ p') ++ [.run i]) ++ q) J := by
        have k4 := keptR 4 (by decide) (by decide) (zv 4 (by decide) (by decide))
        have k5 := keptR 5 (by decide) (by decide) (zv 5 (by decide) (by decide))
        have k22 := keptR 22 (by decide) (by decide) (zv 22 (by decide) (by decide))
        have k53 := keptR 53 (by decide) (by decide) (zv 53 (by decide) (by decide))
        have frameZ := (frameG.reframe (s' := z.machine) storeZ
          ((argsOf_get64 _ 4 (by decide)).symm.trans ((congrArg (Value.get 64) k4).trans (argsOf_get64 _ 4 (by decide))))
          ((argsOf_get64 _ 5 (by decide)).symm.trans ((congrArg (Value.get 64) k5).trans (argsOf_get64 _ 5 (by decide))))
          (congrArg (Value.get 64) k53) (congrArg (Value.get 1) k22) reZ).travel (outsideGap outside2)
        exact ⟨frameZ, heapOnMain heap1 gapZ (by rw [state2]; exact frameZ.heap.inv)⟩
      by_cases one : Llama2c.word out.values 0 = 1
      · have thread : guardNextThread .header out.values w2 k2 = Build.block 10 Fn.build_tokenizer.b10 w2 k2 entryStack := by
          unfold guardNextThread; simp only [one, ↓reduceIte]; rfl
        rw [thread] at active2
        have zv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 12, 13, 15, 22, 53] : List Nat)) :=
          blockValV5 active2 j hj (liveDoneV5 j m)
        have pcD : Thread.pc image (Build.block 10 Fn.build_tokenizer.b10 w2 k2 entryStack) = some 0x40442e := by
          rw [builderPc rfl, show (Build.block 10 Fn.build_tokenizer.b10 w2 k2 entryStack).label = 10 from rfl,
            show (Build.block 10 Fn.build_tokenizer.b10 w2 k2 entryStack).index = 0 from rfl]
          decide +kernel
        have reZ := FrontPC.reentry .headerDone ag2 active2.running (ripOfPc ag2 active2.running pcD)
        obtain ⟨frameZ, heapZ⟩ := assemble (fun j hj m => zv j hj (by simp at m ⊢; omega)) reZ
        have regZ (j : Nat) (hj : j < 16) (m : j ∈ ([12, 13, 15] : List Nat)) :
            (Machine.ThreadContext.capture z.machine).GPR[j]'(by omega) = Llama2c.word nominal.values j (by unfold Reg.count; omega) := by
          have e := zv j (by unfold Reg.count; omega) (by simp at m ⊢; omega)
          rw [kept2.get j (by unfold Reg.count; omega) (by intro h19; simp at m h19; omega), vals] at e
          exact (argsOf_get64 _ j hj).symm.trans (congrArg (Value.get 64) e)
        have fpZ : reg z.machine .r12 = fp := by
          refine (regZ 12 (by decide) (by decide)).trans ?_
          rw [cs.2.2.1]; change Llama2c.word w 12 = fp; rw [args.savedFile]; exact rax
        have bytesZ : reg z.machine .r13 = 128000 := by
          refine (regZ 13 (by decide) (by decide)).trans ?_
          rw [cs.2.2.2.1]; change Value.get 64 w[13] = _; rw [args.r13]; exact scores.bytes
        have countZ : (reg z.machine .r15).setWidth 32 = 32000 := by
          rw [show reg z.machine .r15 = 32000 from (regZ 15 (by decide) (by decide)).trans (by
            rw [cs.2.2.2.2.2.1]; change Value.get 64 w[15] = _; rw [args.r15]; exact scores.count)]
          rfl
        have fileZ : FileStateAt l J z.machine fp 4 :=
          (((full one).1.timers (store1 ▸ times2)).reframe (s' := z.machine) storeZ)
        have objZ : Build.Object z.machine.external (reg z.machine .rbp) tables := by
          have gK := (h.frame.timers h.physical.safe times).1
          have wK := gK.heap.window
          have slotR : Build.slot v = (S + 8 + 968) - BitVec.ofNat 64 1056 := by
            change Llama2c.word v 4 - 8 = _; rw [x4]; bv_omega
          have chain (r : Range) (hr : r ∈ objectKeep l entry) (off bits : Nat) (fits : off + bits / 8 ≤ r.2) (d : Nat)
              (addr : r.1 + BitVec.ofNat 64 off = (S + 8 + 968) - BitVec.ofNat 64 d) (dlo : bits / 8 ≤ d + 56) (dhi : d ≤ 1048 - bits / 8) :
              memLoad z.machine.external (r.1 + BitVec.ofNat 64 off) bits = memLoad x.machine.external (r.1 + BitVec.ofNat 64 off) bits := by
            rw [storeZ, loadTimers times2, ← store1]
            have kept := Musl.Stdio.FileHeap.fieldKept (p := r.1) (n := r.2) (off := off) (bits := bits) keptK hr fits
            refine kept.trans ?_
            change memLoad y.machine.external (r.1 + BitVec.ofNat 64 off) bits = _
            rw [stored, addr]
            change memLoad (memStore k (Build.slot v) _) _ bits = _
            rw [(KeptBytes.store k (Build.slot v) Build.Field.header.pc).load (wK.readAt (k := d) (n := bits / 8) (by omega) dlo).1
              (fun q hq => by
                obtain rfl := List.mem_singleton.mp hq
                rw [slotR]
                exact wK.apartAt (by omega) (by decide) dlo (by change 64 / 8 ≤ 1056 + 56; decide) (.inr (by omega))),
              ← addr, loadTimers times]
          have r1m : (S + 8 + 368, 28) ∈ objectKeep l entry := List.mem_cons_self
          have r2m : (S + 8 + 368 + 32, 512) ∈ objectKeep l entry := List.mem_cons_of_mem _ List.mem_cons_self
          have rbpX : reg x.machine .rbp = S + 8 + 368 := h.frame.rbp
          have at0 (off : Nat) (bits : Nat) (fits : off + bits / 8 ≤ 28) :
              memLoad z.machine.external (S + 8 + 368 + BitVec.ofNat 64 off) bits = memLoad x.machine.external (S + 8 + 368 + BitVec.ofNat 64 off) bits :=
            chain (S + 8 + 368, 28) r1m off bits fits (600 - off) (objectAddrV5 S off (by omega)) (by omega) (by omega)
          rw [frameZ.rbp]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [show S + 8 + 368 = (S + 8 + 968) - BitVec.ofNat 64 600 by bv_omega]
            exact frameZ.heap.window.readAt (by decide) (by decide)
          · have e : memLoad z.machine.external (S + 8 + 368) 64 = memLoad x.machine.external (S + 8 + 368) 64 := by
              simpa using at0 0 64 (by decide)
            rw [e, ← rbpX]; exact h.vocab
          · exact (at0 8 64 (by decide)).trans (by rw [← rbpX]; exact h.scores)
          · exact (at0 16 64 (by decide)).trans (by rw [← rbpX]; exact h.sorted)
          · exact (at0 24 32 (by decide)).trans (by rw [← rbpX]; exact h.count)
          · rw [storeZ, loadTimers times2, ← store1]
            have dest := (full one).2
            rw [dstEq] at dest
            have word := File.loadedWord (d := Spec.Llama2c.tokBytes) (p := 0) (by decide +kernel)
              (fun j hj => by simpa using dest j hj)
            exact word.trans (by rw [Calls.Tokenizer.Frozen.header]; rfl)
          · intro u
            have hu := u.toNat_lt
            have c0 := chain (S + 8 + 368 + 32, 512) r2m (2 * u.toNat) 8 (by change _ ≤ 512; omega) (568 - 2 * u.toNat)
              (tableAddrV5 S _ (by omega)) (by omega) (by omega)
            have c1 := chain (S + 8 + 368 + 32, 512) r2m (2 * u.toNat + 1) 8 (by change _ ≤ 512; omega) (568 - (2 * u.toNat + 1))
              (tableAddrV5 S _ (by omega)) (by omega) (by omega)
            obtain ⟨b0, b1⟩ := h.bytes u
            rw [rbpX] at b0 b1
            change memLoad z.machine.external (S + 8 + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32) 8 = u.toBitVec ∧
              memLoad z.machine.external (S + 8 + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32 + 1) 8 = 0
            change memLoad x.machine.external (S + 8 + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32) 8 = u.toBitVec at b0
            change memLoad x.machine.external (S + 8 + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32 + 1) 8 = 0 at b1
            rw [byteAddr1V5 S] at b1 ⊢; rw [byteAddrV5 S] at b0 ⊢
            exact ⟨c0.trans b0, c1.trans b1⟩
        exact indexedToCutWeaken (next ⟨⟨outside2.exhausted, state2, ag2, onlyZ, physZ, heapZ, frameZ, h.account, censusZ⟩,
          ⟨w2, by rw [storeZ]; exact active2.running⟩, h.ownership, objZ, fileZ, fpZ, bytesZ, countZ⟩
          ⟨start, x, v, k, w, out, rs, ⟨p ++ p' ++ [.run i] ++ q, by simp only [List.append_assoc]⟩,
            preserved, h, run₀, times, args, ready, postC, one, (by rw [storeZ, store1]; exact times2),
            (blockValV5 active2 39 (by decide) (by change (39, 39) ∈ entryMap (Fn.build_tokenizer.live 10); decide)).trans (kept2.get 39 (by decide) (by decide))⟩) (by omega)
      · have thread : guardNextThread .header out.values w2 k2 = Build.block 22 Fn.build_tokenizer.b22 w2 k2 entryStack := by
          unfold guardNextThread; simp only [one, ↓reduceIte]
        rw [thread] at active2
        have zv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat)) :=
          blockValV5 active2 j hj (liveShortV5 j m)
        have pcS : Thread.pc image (Build.block 22 Fn.build_tokenizer.b22 w2 k2 entryStack) = some shortPc := by
          rw [builderPc rfl]
        have reZ := shortReentry ag2 active2.running (ripOfPc ag2 active2.running pcS)
        obtain ⟨frameZ, heapZ⟩ := assemble zv reZ
        have stdioZ := (stdioTimers stdio1 (store1 ▸ times2)).sameStore (s' := z.machine) storeZ
        have zero : Llama2c.word out.values 0 = 0 := by
          cases result with
          | full _ isOne => exact (one (vals.symm ▸ isOne)).elim
          | sticky _ _ _ isZero | stopped _ _ _ _ _ isZero => exact vals.symm ▸ isZero
        have consumedZ : ExitFile.consumed z.machine.external fp := by
          unfold ExitFile.consumed Musl.Stdio.field at short_ ⊢
          rw [storeZ, loadTimers times2, loadTimers times2, ← store1]
          exact short_ zero
        have pristineZ : Pristine l z.machine := by
          let outerRsp := S + 8 + 968
          let d := Build.readCtx .header v w k
          have memEq : d.mem = y.machine.external := stored.symm
          have winD : Window d.mem outerRsp 32712 56 := memEq ▸ frame80.heap.window
          have invD : HeapInv (heapEnv l) d.mem J := memEq ▸ frame80.heap.inv
          have lowD := winD.low
          have highD := winD.high
          have baseLo : 0x419000 ≤ outerRsp.toNat - 32712 := frame80.layout.stackBase
          have spEqD : d.rsp = outerRsp - BitVec.ofNat 64 1056 := by
            change Llama2c.word w 4 = _; rw [args.stack]; change Llama2c.word v 4 - 8 = _; rw [x4]; dsimp [outerRsp]; bv_omega
          have spNat : d.rsp.toNat = outerRsp.toNat - 1056 := spEqD ▸ winD.at_ (k := 1056) (by decide)
          have sp256Nat : (d.rsp - 256).toNat = outerRsp.toNat - 1312 := by
            have e : d.rsp - 256 = outerRsp - 1312 := by rw [spEqD, BitVec.sub_sub]; rfl
            rw [e]; exact winD.at_ (k := 1312) (by decide)
          have dstEqD : Fread.dst d = outerRsp - BitVec.ofNat 64 572 := by
            change Llama2c.word w 7 = _; rw [args.dst, dstEq]; dsimp [outerRsp]; bv_omega
          have dstNat : (Fread.dst d).toNat = outerRsp.toNat - 572 := dstEqD ▸ winD.at_ (k := 572) (by decide)
          have size4 : (Fread.size d).toNat = 4 := by change (Llama2c.word w 6).toNat = 4; rw [args.size]; rfl
          have fpEqD : Fread.fp d = fp := by
            change Llama2c.word w 1 = fp; rw [args.file]; exact rax
          have fsEqD : Llama2c.word d.args 53 = 0x418078 := by
            change Value.get 64 w[53] = 0x418078
            have c2 := congrArg Prod.fst args.controls; simp only [savedControls] at c2
            rw [c2]; exact x53
          have errnoEqD : Musl.errnoSlotOf d.args d.mem = 0x4180ac := by
            unfold Musl.errnoSlotOf Musl.errnoSlot
            change memLoad d.mem (Llama2c.word d.args 53) 64 + 52 = _
            rw [fsEqD, memEq, frame80.heap.errno.2.1]; decide
          obtain ⟨_, ownFp, _, _⟩ := fileK.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
          have fpLow : fp.toNat + allocationBytes ≤ Memory.userLimit := (FileHeap.allocationAccess invD ownFp).1.1
          have fpDataGap : NumDisjoint (fp, allocationBytes) (0x416fa0, 0x1220) :=
            alloc_foreign invD ownFp ⟨_, frame80.layout.dataSeg, Nat.le_refl _, Nat.le_refl _⟩
          have wLow : ∀ r ∈ Basic.Frame.freadWrites d, r.1.toNat + r.2 ≤ Memory.userLimit := by
            intro r hr
            simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · rw [sp256Nat]; omega
            · rw [fpEqD]; exact fpLow
            · rw [dstNat, size4]; omega
            · rw [errnoEqD]; decide
          have apartData {a_ : Ptr} {len : Nat} (hLo : 0x416fa0 ≤ a_.toNat) (hHi : a_.toNat + len ≤ 0x4180ac) :
              ∀ r ∈ Basic.Frame.freadWrites d, Apart d.mem a_ len r.1 r.2 := by
            intro r hr
            have limA : a_.toNat + len ≤ Memory.userLimit := Nat.le_trans hHi (by decide)
            apply winD.injective.apart limA (wLow r hr)
            simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact .inl (by dsimp only; rw [sp256Nat]; omega)
            · rw [fpEqD]
              have part : Within (a_, len) (0x416fa0, 0x1220) := ⟨hLo, by change a_.toNat + len ≤ 0x416fa0 + 0x1220; omega⟩
              exact NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ fpDataGap.symm
            · rw [size4]; exact .inl (by dsimp only; rw [dstNat]; omega)
            · rw [errnoEqD]; exact .inl hHi
          have hFsApart : ∀ r ∈ Basic.Frame.freadWrites d, Apart d.mem (Llama2c.word d.args 53) 8 r.1 r.2 := by
            rw [fsEqD]; exact apartData (by decide) (by decide)
          obtain ⟨frOut, _⟩ := FreadCurrent.freadCurrent_frame ready (by rw [spNat]; omega)
            (by rw [spNat]; omega) (fpEqD ▸ fpLow) (by rw [dstNat, size4]; omega) hFsApart postC
          have frPush : KeptBytes k d.mem [(Build.slot v, 8)] := by
            change KeptBytes k (Build.pushed v (Build.Field.header.store v k) Build.Field.header.pc) _
            exact KeptBytes.store k (Build.slot v) Build.Field.header.pc
          have slotR : Build.slot v = outerRsp - BitVec.ofNat 64 1056 := by
            change Llama2c.word v 4 - 8 = _; rw [x4]; dsimp [outerRsp]; bv_omega
          have slotNat : (Build.slot v).toNat = outerRsp.toNat - 1056 := by
            rw [slotR]; exact winD.at_ (k := 1056) (by decide)
          have pipesZ : z.machine.external.pipes = k.pipes := by
            rw [storeZ, timersPipesV5 times2, ← store1, freadCurrent_pipes postC, keptPipesV5 frPush]
          have pipeEq (id : PipeId) : Spec.Llama2c.pipeBytes z.machine id =
              Spec.Llama2c.pipeBytes { y.machine with external := k } id := by
            simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesZ]
          have staticLoad {a_ : Ptr} (rdK : Readable k a_ 8) (hLo : 0x416fa0 ≤ a_.toNat) (hHi : a_.toNat + 8 ≤ 0x4180ac) :
              memLoad z.machine.external a_ 64 = memLoad k a_ 64 := by
            rw [storeZ, loadTimers times2, ← store1]
            have rdD : Readable d.mem a_ 8 := frPush.readable rdK
            have h1 := frOut.load (n := 64) (Basic.Frame.Mapped.of_readable rdD) (apartData hLo hHi)
            have h2 := frPush.load (n := 64) rdK.1 (fun q hq => by
              obtain rfl := List.mem_singleton.mp hq
              have wK := winD.of_space frPush.space.symm
              exact wK.injective.apart rdK.1 (by rw [slotNat]; omega) (.inl (by dsimp only; rw [slotNat]; omega)))
            exact h1.trans h2
          refine fileK.pristine.ofFields (pipeEq _) (pipeEq _) frameZ.beforeChat.empty ?_
          intro sf hsf off hoff
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf hoff
          rcases hsf with rfl | rfl <;> rcases hoff with rfl | rfl
          · unfold Musl.Stdio.field; exact staticLoad (fileK.stdio.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide)
          · unfold Musl.Stdio.field; exact staticLoad (fileK.stdio.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide)
          · unfold Musl.Stdio.field; exact staticLoad (fileK.stdio.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide)
          · unfold Musl.Stdio.field; exact staticLoad (fileK.stdio.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide)
        have run22 : Running z l.tid (Build.block 22 Fn.build_tokenizer.b22 w2 z.machine.external entryStack) := by
          rw [storeZ]; exact active2.running
        have fin := shortReadExitOfCut cut frameZ heapZ physZ stdioZ consumedZ pristineZ
          outside2.exhausted state2 ag2 run22 onlyZ
        exact indexedToCutWeaken fin.1 (by have := frameZ.kernel.armedBound; omega))
  exact indexedToCutWeaken walked (by have := kernel1.armedBound; omega)

/-- **Discharged `headerRead`.** From `HeaderEntry` at block 8 (`0x40440b`),
    runs the header `fread` via `headerReadReady`/`headerReadPost`/`tokFreadToCut`
    and routes short reads via `shortReadExitOfCut` (`ShortReadExit`), with
    no named inputs. -/
theorem headerReadTrace {source : State image → Prop} {l entry H₀ ds J x tables fp b}
    (cut : CutState l .tokenizer entry H₀) (h : HeaderEntry l entry H₀ ds J x tables fp)
    (preserved : source x)
    (next : ∀ {ds' x'}, HeaderDone l entry H₀ ds' J x' tables fp →
      HeaderReadTrace source l entry H₀ ds' J x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine (b + headerCost l) := by
  obtain ⟨v, run₀, scores⟩ := h.running
  have armed0 : armedCount x.machine.external ≤ armedCount l.initial.external := h.frame.kernel.armedBound
  have window := h.frame.heap.window
  have act0 : AtThread l.tid x (readThread .header v x.machine.external) := ⟨h.agrees, run₀⟩
  have v4 : Llama2c.word v 4 = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 72 :=
    ((argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (readVal act0 4 (by decide) (by decide)))).symm.trans
      h.frame.rsp
  have slotEq : Build.slot v = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by
    change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
  have pushW : Writable image.code x.machine.external (Build.slot v) 8 := by
    rw [slotEq]; exact window.writeAt (by decide) (by decide)
  have src : ReadSource l entry H₀ .header x v := ⟨⟨ds, J, h.frame⟩, h.physical.safe, trivial, pushW⟩
  have init : J.ctx.initDone ≠ 0 := by
    obtain ⟨_, own, _, _⟩ := h.file.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
    exact Llama2c.Calls.initOfAlloc h.heap.inv own
  let B := ((b + (shortReadBudget + armedCount l.initial.external)) + (2 + armedCount l.initial.external)) +
    (callsBudget image "fread" FreadCurrent.regularReadSpec 4 + 1 + armedCount l.initial.external)
  have walked := readWalk (entry := entry) src h.exhausted h.state h.agrees run₀ h.only (b := B)
    (fun {now y th} hpos ag run only pc => by
      obtain ⟨p, k, w, rfl, outside, state, times, args, stored, rfl, entered, active, only'⟩ := hpos.atEntry src run pc
      obtain ⟨frame80, heapY, physY⟩ := readCallState (f := .header) (v := v) cut h.frame h.heap h.physical init h.agrees run₀ rfl times args
        outside state stored active
      have fileK : FileStateAt l J { y.machine with external := k } fp 0 := (h.file.timers times).reframe rfl
      have ready := headerReadReady cut h run₀ times args stored frame80 physY fileK
      have entered' : Thread.enterFn image "fread" w y.machine.external (Build.frames 9 0x404424 entryStack) =
          some (freadTarget .header w (Build.pushed v (Build.Field.header.store v k) Build.Field.header.pc)) := by
        rw [stored]; exact entered
      have szLe : FreadCurrent.regularReadSpec.size (Build.readCtx .header v w k) ≤ 4 := by
        change (Llama2c.word w 6).toNat ≤ 4; rw [args.size]; exact Nat.le_refl 4
      have wr := (src.retimed times).2.2.2
      have returnPC := freadReturnPC (f := .header) (c := Build.readCtx .header v w k) rfl args wr
      have floorY : 0x401000 + freadClosure.names.maxDepth + 8 ≤ (reg y.machine .rsp).toNat := by
        have hsp : reg y.machine .rsp = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by
          rw [frame80.rsp]; bv_omega
        have atSp := frame80.heap.window.at_ (k := 1056) (by decide)
        have fl : 0x419000 ≤ (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 32712 := frame80.layout.stackBase
        have hd : freadClosure.names.maxDepth = 248 := rfl
        rw [hsp, atSp, hd]; omega
      have res := tokFreadToCut (l := l) (ds := ds ++ p) (x := y) (outer := Build.frames 9 0x404424 entryStack)
        (c := Build.readCtx .header v w k) (args := w)
        (stop := RowStop l .tokenizer (atPrefix l entry))
        (b := (b + (shortReadBudget + armedCount l.initial.external)) + (2 + armedCount l.initial.external))
        (limit := 4) szLe ⟨⟨rfl, stored⟩, ready⟩ entered'
        outside.exhausted state ag run only' floorY physY frame80.kernel
        (fun {p' z acc u out} _ _ _ _ _ postC => by
          refine ⟨Build.block 9 Build.Field.header.afterBody out.values out.store entryStack,
            popHeaderCurrent postC returnPC, fun i y1 _ ag1 run1 only1 ex1 at1 store1 phys1 kernel1 walk1 noE => ?_⟩
          have walk1' : CallLegs.WalkReceipts l ((ds ++ p) ++ (p' ++ [.run i])) (ds ++ p)
              ((ds ++ p) ++ (p' ++ [.run i])) := by
            simpa only [List.append_assoc] using walk1
          have noE' : OrdinaryTravel.NoEntry l (ds ++ p) ((ds ++ p) ++ (p' ++ [.run i])) := by
            simpa only [List.append_assoc] using noE
          exact headerAfterReadV5 cut h preserved run₀ scores init times args outside stored frame80 heapY physY fileK
            ready phys1 kernel1 walk1' noE' ag1 run1 only1 ex1 at1 store1 postC next)
      exact indexedToCutWeaken res (by have := frame80.kernel.armedBound; dsimp only [B]; omega))
  exact indexedToCutWeaken walked (by unfold headerCost; dsimp only [B]; omega)

theorem headerReadHandoff {l entry H₀ ds J x tables fp b}
    (cut : CutState l .tokenizer entry H₀) (h : HeaderEntry l entry H₀ ds J x tables fp)
    (preserved : FrontPreserved l entry H₀ J x fp)
    (next : ∀ {ds' x'}, HeaderDone l entry H₀ ds' J x' tables fp →
      HeaderReadHandoff l entry H₀ ds' J x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine (b + headerCost l) :=
  headerReadTrace cut h preserved next

/-- Header walk with the block-10 continuation alone. -/
theorem headerRead {l entry H₀ ds J x tables fp b}
    (cut : CutState l .tokenizer entry H₀) (h : HeaderEntry l entry H₀ ds J x tables fp)
    (next : ∀ {ds' x'}, HeaderDone l entry H₀ ds' J x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine (b + headerCost l) :=
  headerReadTrace (source := fun _ => True) cut h trivial (fun done _ => next done)

end ProvableZdr.Llama2c.BuildTokenizer.Machine

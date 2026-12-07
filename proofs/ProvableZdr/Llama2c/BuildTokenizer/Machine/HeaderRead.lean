import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadPost
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontReentry
import ProvableZdr.Llama2c.BuildTokenizer.FileWord
import ProvableZdr.Llama2c.Calls.Tokenizer.Frozen

/-! B3: the builder's header read, from the fopen guard's success at block 8
to block 10 (`HeaderDone`), with the short read routed to the diagnostic. The
FILE call runs against the stdio-interior and FILE-domain interfaces. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img

set_option maxRecDepth 16000

/-- The frame from its memory part, the processor and kernel facts, and the
    history and fresh-allocation facts of an earlier frame on the same heap. -/
theorem TokFrame.ofMem {l entry H₀ ds J} {s s₁ : KernelState} {d₁ depth : Nat}
    (old : TokFrame l entry H₀ ds J s₁ d₁) (mem : TokMem l entry J s.external)
    (rsp : reg s .rsp = reg (atPrefix l entry) .rsp-BitVec.ofNat 64 depth)
    (rbp : reg s .rbp = reg (atPrefix l entry) .rsp+8+368)
    (fs : Llama2c.word (argsOf (Machine.ThreadContext.capture s)) 53 = 0x418078)
    (df : (argsOf (Machine.ThreadContext.capture s))[22].get 1 = 0)
    (kernel : KernelFacts l s) (reentry : Reentry s) (init : J.ctx.initDone ≠ 0) :
    TokFrame l entry H₀ ds J s depth :=
  ⟨rsp,rbp,fun save m => mem.saved save m s rfl,mem.ret s rfl,fs,df,mem.heap,old.layout,mem.kept,mem.built,
    old.fresh,old.row,old.walk,kernel,reentry,mem.shutdown,mem.tid,fun z => absurd z init,mem.beforeChat⟩

/-- One expiry keeps the FILE representation. -/
theorem stdioExpire {l J fp s} (st : PipeStdioInv l (FileHeap.owns J) [⟨fp,.tokenizer⟩] s)
    (e : Expiration) (armed : e.armed s.external) : PipeStdioInv l (FileHeap.owns J) [⟨fp,.tokenizer⟩] (e.atState s) := by
  obtain ⟨f,found,target,arm⟩ := armed
  refine ⟨st.staticIn.ofFields rfl (fun _ _ _ => rfl),st.staticOut.ofFields rfl (fun _ _ _ => rfl),
    st.staticErr.ofFields rfl (fun _ _ _ => rfl),st.references,pipeFrameAfterExpiry _ _ st.pipes found target,
    st.stderrLbf,st.noThreads,st.needLocks,st.listLock,st.listHead,st.links,st.distinct,st.kinds,st.two,
    fun g hg => ⟨(st.heapFiles g hg).1,(st.heapFiles g hg).2.1,(st.heapFiles g hg).2.2.1.ofFields rfl (fun _ _ _ => rfl),
      e.descriptor ⟨f,found,target,arm⟩ (st.heapFiles g hg).2.2.2⟩,
    st.slotsApart,st.staticApart,?_,st.budget⟩
  obtain ⟨n,buffered,bytes,eq⟩ := st.input
  exact ⟨n,buffered,{ bytes with },eq⟩

/-- Expiries in sequence keep the FILE representation. -/
theorem stdioTimers {l J fp} {s : KernelState} {k : KernelData}
    (st : PipeStdioInv l (FileHeap.owns J) [⟨fp,.tokenizer⟩] s) (times : TimersExpired s.external k) :
    PipeStdioInv l (FileHeap.owns J) [⟨fp,.tokenizer⟩] {s with external := k} := by
  generalize hs : s.external = a at times
  induction times generalizing s with
  | refl => subst hs; exact st
  | @expire a a' file opened state deadline time found target armed rest ih =>
    subst hs
    let e : Expiration := ⟨file,state,deadline,time⟩
    exact ih (s := e.atState s) (stdioExpire st e ⟨opened,found,target,armed⟩) rfl

/-- The short-read diagnostic block's address. -/
noncomputable abbrev shortPc : BitVec 64 :=
  place_build_tokenizer.pc (Fn.build_tokenizer.fn).code ((Fn.build_tokenizer.fn).code.firsts.get 22 + 0)

private noncomputable def shortBytes :=
  chunkedRead Img.load1Section.bytes (shortPc.toNat-0x401000) 4

private theorem shortInside : ∀ x ∈ codeRange shortPc shortBytes, x ∈ Img.code :=
  codeRange_sub_section (s:=Img.load1Section) (.head _) (shortPc.toNat-0x401000) 4
    rfl (by decide +kernel) (by decide +kernel) rfl

/-- The short-read block resumes from the physical state. -/
theorem shortReentry {x : State Img.image} {tid u}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (pc : x.machine.RIP = shortPc) :
    Reentry x.machine := by
  obtain ⟨task,found,user⟩ := run.user
  obtain ⟨_,cpl,ready,_⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid,resident,all_⟩,processor,syscall⟩ := ag.machine ⟨tid,_,run.position⟩
  obtain ⟨t,found',space⟩ := all_ tid _ run.position
  cases Option.some.inj (found'.symm.trans found)
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeats
    apply (ready.rep repeats).not_of_codeIn code (ib:=shortBytes)
    · decide +kernel
    · rw [pc]; exact shortInside
    · decide +kernel
    · decide +kernel
  refine ⟨cpl,ready.threadReady clear,processor,syscall,?_⟩
  intro img linked task' cur
  have taskAt : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?,run.current,found]
  cases Option.some.inj (taskAt.symm.trans cur)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked]

/-- The physical facts at another processor state over the same store. -/
theorem physicalSameStore {l} {s s' : KernelState} (src : Calls.AllocatorReplies.PhysicalFacts l s)
    (ext : s'.external = s.external) : Calls.AllocatorReplies.PhysicalFacts l s' :=
  src.backing (by rw [ext]) ⟨by rw [ext],fun _ _ _ _ => by rw [ext]⟩ (by rw [ext]; exact src.space.allocated)
    (by rw [ext]; exact src.apart)

/-- The FILE-domain and scoped stdio-interior interfaces the builder's reads take.
    `C` is the read-side closure (excluding heap entries, e.g. a read sub-closure
    of `fileClosure`), and `budget` is the expiry-continuation reserve passed
    to `Musl.Stdio.Interior.ScopedStdioInterior`. -/
structure ReadInterfaces (C : Musl.Stdio.Interior.Closure) (budget : Nat)
    (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop where
  freadMem : "fread" ∈ C.names.names
  stdio : Musl.Stdio.Interior.ScopedStdioInterior C (Calls.AllocatorReplies.PhysicalFacts l) True
    l entry H₀ .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) budget (tokFrameAt l)
  ready : ReadReady l entry H₀
  post : ReadPost l entry H₀
  short : ShortReadExitTail l entry H₀

theorem regularReadContract : SatisfiesCalls image "fread" regularRead := fun limit => ⟨_,regularReadBudget limit⟩

private theorem liveRet : ∀ i ∈ ([4,5,12,13,15,22,53] : List Nat), (i,i) ∈ entryMap (Fn.build_tokenizer.live 9) := by
  decide +kernel

private theorem liveDone : ∀ i ∈ ([4,5,12,13,15,22,53] : List Nat), (i,i) ∈ entryMap (Fn.build_tokenizer.live 10) := by
  decide +kernel

private theorem liveShort : ∀ i ∈ ([4,5,22,53] : List Nat), (i,i) ∈ entryMap (Fn.build_tokenizer.live 22) := by
  decide +kernel

private theorem liveRax : (0,0) ∈ entryMap (Fn.build_tokenizer.live 8) := by decide +kernel

/-- A live register of the given builder block is the machine's. -/
private theorem blockVal {label : Nat} {body} {y : State image} {tid v m}
    (active : AtThread tid y (Build.block label body v m entryStack)) (i : Nat) (hi : i < Reg.count)
    (live : (i,i) ∈ instrs.knows (Build.block label body v m entryStack)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = v[i] := by
  rw [argsOf_get,Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i live).2.symm

/-- The tokenizer object's ranges outside the header destination. -/
noncomputable abbrev objectKeep (l : Launch) (entry : List Decision) : List Range :=
  [(reg (atPrefix l entry) .rsp+8+368,28),(reg (atPrefix l entry) .rsp+8+368+32,512)]

theorem objectKeepIn {l entry} {m : KernelData} (w : Llama2c.Calls.Window m (reg (atPrefix l entry) .rsp+8+968) 32712 56) :
    ∀ r ∈ objectKeep l entry, Llama2c.Calls.InWindow (reg (atPrefix l entry) .rsp+8+968) 1048 56 r ∧
      NumDisjoint r (reg (atPrefix l entry) .rsp+8+368+28,4) := by
  have e0 : reg (atPrefix l entry) .rsp+8+368 = (reg (atPrefix l entry) .rsp+8+968)-BitVec.ofNat 64 600 := by bv_omega
  have e1 : reg (atPrefix l entry) .rsp+8+368+32 = (reg (atPrefix l entry) .rsp+8+968)-BitVec.ofNat 64 568 := by bv_omega
  have e2 : reg (atPrefix l entry) .rsp+8+368+28 = (reg (atPrefix l entry) .rsp+8+968)-BitVec.ofNat 64 572 := by bv_omega
  have n0 := w.at_ (k:=600) (by decide)
  have n1 := w.at_ (k:=568) (by decide)
  have n2 := w.at_ (k:=572) (by decide)
  have low := w.low
  rw [←e0] at n0; rw [←e1] at n1; rw [←e2] at n2
  intro r hr
  simp only [objectKeep,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact ⟨⟨600,by decide,by change 28 ≤ 600+56; decide,e0⟩,by unfold NumDisjoint; dsimp only; rw [n0,n2]; omega⟩
  · exact ⟨⟨568,by decide,by change 512 ≤ 568+56; decide,e1⟩,by unfold NumDisjoint; dsimp only; rw [n1,n2]; omega⟩

private theorem objectAddr (S : BitVec 64) (off : Nat) (h : off ≤ 600) :
    S+8+368+BitVec.ofNat 64 off = (S+8+968) - BitVec.ofNat 64 (600 - off) := by
  rw [←BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]; bv_omega

private theorem tableAddr (S : BitVec 64) (off : Nat) (h : off ≤ 568) :
    S+8+368+32+BitVec.ofNat 64 off = (S+8+968) - BitVec.ofNat 64 (568 - off) := by
  rw [←BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]; bv_omega

private theorem byteAddr (S : BitVec 64) (u : Nat) :
    S+8+368+BitVec.ofNat 64 (2*u)+32 = (S+8+368+32)+BitVec.ofNat 64 (2*u) := by bv_omega

private theorem byteAddr1 (S : BitVec 64) (u : Nat) :
    S+8+368+BitVec.ofNat 64 (2*u)+32+1 = (S+8+368+32)+BitVec.ofNat 64 (2*u+1) := by
  rw [BitVec.ofNat_add]; bv_omega

/-- Expiries keep every load. -/
theorem loadTimers {a b : KernelData} (times : TimersExpired a b) (addr : BitVec 64) (n : Nat) :
    memLoad b addr n = memLoad a addr n := by
  rw [←timers_rest times]; rfl

set_option maxHeartbeats 2000000 in
/-- **After the header fread's RET.** The comparison block leads to
    `HeaderDone` at block 10, or to the short-read diagnostic at block 22. -/
theorem headerAfterRead {C budget l entry H₀ start J x tables fp b v p k w} {y y1 : State image} {p' i out rs}
    (iface : ReadInterfaces C budget l entry H₀) (cut : CutState l .tokenizer entry H₀)
    (h : HeaderEntry l entry H₀ start J x tables fp)
    (run₀ : Running x l.tid (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack))
    (scores : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (init : J.ctx.initDone ≠ 0)
    (times : TimersExpired x.machine.external k) (args : Build.ReadArgs .header v w k)
    (outside : OutsidePrefix l start p)
    (stored : y.machine.external = Build.pushed v (Build.Field.header.store v k) Build.Field.header.pc)
    (frame80 : TokFrame l entry H₀ (start ++ p) J y.machine 80) (heapY : HeapAt l (start ++ p) J)
    (physY : Calls.AllocatorReplies.PhysicalFacts l y.machine)
    (fileK : FileStateAt l J {y.machine with external := k} fp 0)
    (phys1 : Calls.AllocatorReplies.PhysicalFacts l y1.machine) (kernel1 : KernelFacts l y1.machine)
    (walk1 : CallLegs.WalkReceipts l ((start ++ p) ++ (p' ++ [.run i])) (start ++ p) ((start ++ p) ++ (p' ++ [.run i])))
    (noE : OrdinaryTravel.NoEntry l (start ++ p) ((start ++ p) ++ (p' ++ [.run i])))
    (ag1 : Agrees instrs.lifting y1)
    (run1 : Running y1 l.tid (Build.block (Build.Field.header.label+1) Build.Field.header.afterBody out.values out.store entryStack))
    (only1 : OnlyTask y1.machine l.tid)
    (ex1 : (Ladder.trace P l.initial (((start ++ p) ++ p') ++ [.run i])).ending = .exhausted)
    (at1 : atPrefix l (((start ++ p) ++ p') ++ [.run i]) = y1.machine)
    (store1 : out.store = y1.machine.external)
    (postC : Fread.Timer.regularSpec.post (Build.readCtx .header v w k) out rs)
    (next : ∀ {ds' x'}, HeaderDone l entry H₀ ds' J x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) (((start ++ p) ++ p') ++ [.run i]) y1.machine
      ((b + (165 + armedCount l.initial.external)) + (2 + armedCount l.initial.external)) := by
  let S := reg (atPrefix l entry) .rsp
  have act0 : AtThread l.tid x (readThread .header v x.machine.external) := ⟨h.agrees,run₀⟩
  have x4 : Llama2c.word v 4 = S-BitVec.ofNat 64 72 :=
    ((argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (readVal act0 4 (by decide) (by decide)))).symm.trans
      h.frame.rsp
  have x5 : Llama2c.word v 5 = S+8+368 :=
    ((argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (readVal act0 5 (by decide) (by decide)))).symm.trans
      h.frame.rbp
  have x53 : Llama2c.word v 53 = 0x418078 :=
    (congrArg (Value.get 64) (readVal act0 53 (by decide) (by decide))).symm.trans h.frame.fs
  have dstEq : Build.Field.header.dst v k = S+8+368+28 := by change Llama2c.word v 5 + 28 = _; rw [x5]
  have sizeEq : (Build.Field.header.size v).toNat = 4 := rfl
  obtain ⟨mem,keptK,stdio1,short_,full⟩ := iface.post (objectKeep l entry) (f := .header) nofun
    (by rw [dstEq,sizeEq]; exact objectKeepIn frame80.heap.window) frame80 physY fileK args stored postC
  obtain ⟨nominal,ret,result,df0,_,eqo⟩ := postC
  have vals : out.values = nominal.values := by rw [eqo]
  have act1 : AtThread l.tid y1 (Build.block 9 Build.Field.header.afterBody out.values out.store entryStack) := ⟨ag1,run1⟩
  have r1 (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4,5,12,13,15,22,53] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture y1.machine))[j] = out.values[j] := blockVal act1 j hj (liveRet j m)
  obtain ⟨_,retSp,cs⟩ := ret
  have rsp1 : reg y1.machine .rsp = S-BitVec.ofNat 64 72 := by
    have e := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (r1 4 (by decide) (by decide)))
    change _ = Llama2c.word out.values 4 at e
    refine e.trans ?_
    rw [vals,retSp]
    change Llama2c.word w 4 + 8 = _
    rw [args.stack]; change Llama2c.word v 4 - 8 + 8 = _; rw [x4]; bv_omega
  have rbp1 : reg y1.machine .rbp = S+8+368 := by
    have e := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (r1 5 (by decide) (by decide)))
    change _ = Llama2c.word out.values 5 at e
    refine e.trans ?_
    rw [vals,cs.2.1]
    change Value.get 64 w[5] = _
    rw [args.bp]; exact x5
  have fs1 : Llama2c.word (argsOf (Machine.ThreadContext.capture y1.machine)) 53 = 0x418078 := by
    change Value.get 64 _ = _
    rw [r1 53 (by decide) (by decide),vals]
    have c1 := congrArg Prod.fst cs.2.2.2.2.2.2
    have c2 := congrArg Prod.fst args.controls
    simp only [savedControls] at c1 c2
    rw [c1,c2]; exact x53
  have df1 : (argsOf (Machine.ThreadContext.capture y1.machine))[22].get 1 = 0 := by
    rw [r1 22 (by decide) (by decide),vals]; exact df0
  have pc1 : Thread.pc image (Build.block 9 Build.Field.header.afterBody out.values out.store entryStack) = some 0x404424 := by
    rw [builderPc rfl,show (Build.block 9 Build.Field.header.afterBody out.values out.store entryStack).label = 9 from rfl,
      show (Build.block 9 Build.Field.header.afterBody out.values out.store entryStack).index = 0 from rfl]
    decide +kernel
  have re1 := FrontPC.reentry .freadBack ag1 run1 (ripOfPc ag1 run1 pc1)
  have pre : (start ++ p) ++ (p' ++ [.run i]) = ((start ++ p) ++ p') ++ [.run i] := by simp only [List.append_assoc]
  have frame1 : TokFrame l entry H₀ (((start ++ p) ++ p') ++ [.run i]) J y1.machine := by
    rw [←pre]
    exact (TokFrame.ofMem frame80 (store1 ▸ mem) rsp1 rbp1 fs1 df1 kernel1 re1 init).travel walk1
  have closedC := frame80.outside cut.closed
  have gap1 := OrdinaryTravel.noReturn noE closedC.noCrossing
  have heap1 : HeapAt l (((start ++ p) ++ p') ++ [.run i]) J := by
    rw [←pre]; exact heapOnMain heapY gap1 (by rw [pre,at1]; exact frame1.heap.inv)
  have census1 : FrontBound l (((start ++ p) ++ p') ++ [.run i]) 3 := by
    rw [←pre]
    exact Llama2c.MapWeights.PageAllowance.travel (Llama2c.MapWeights.PageAllowance.travel h.receipts
      (OrdinaryTravel.noReturn outside.noEntry (h.frame.outside cut.closed).noCrossing)) gap1
  have src1 : GuardSource l y1 := ⟨kernel1,phys1⟩
  have run1' : Running y1 l.tid (guardThread .header out.values y1.machine.external) := by
    rw [←store1]; exact run1
  have walked := guardWalk (f := .header) (entry := entry) src1 ex1 at1 ag1 run1' only1
    (b := b + (165 + armedCount l.initial.external))
    (fun {now z th} gpos ag2 run2 only2 pc2 => by
      obtain ⟨q,k2,w2,rfl,outside2,state2,times2,kept2,storeZ,rfl,active2,onlyZ⟩ := gpos.atTarget src1 run2 pc2
      obtain ⟨frameG,_⟩ := frame1.timers phys1.safe times2
      have physZ := physicalSameStore (PhysicalFacts.timers phys1 times2) (s' := z.machine) storeZ
      have keptR (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4,5,22,53] : List Nat)) (zv : (argsOf (Machine.ThreadContext.capture z.machine))[j] = w2[j]) :
          (argsOf (Machine.ThreadContext.capture z.machine))[j] = (argsOf (Machine.ThreadContext.capture y1.machine))[j] := by
        rw [zv,kept2.get j hj (by intro h19; simp at m h19; omega),r1 j hj (by simp at m ⊢; omega)]
      have closedR := frame1.outside cut.closed
      have gapZ := OrdinaryTravel.noReturn outside2.noEntry closedR.noCrossing
      have censusZ : FrontBound l ((((start ++ p) ++ p') ++ [.run i]) ++ q) 3 := Llama2c.MapWeights.PageAllowance.travel census1 gapZ
      have assemble (zv : ∀ j (hj : j < Reg.count), j ∈ ([4,5,22,53] : List Nat) →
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
        exact ⟨frameZ,heapOnMain heap1 gapZ (by rw [state2]; exact frameZ.heap.inv)⟩
      by_cases one : Llama2c.word out.values 0 = 1
      · have thread : guardNextThread .header out.values w2 k2 = Build.block 10 Fn.build_tokenizer.b10 w2 k2 entryStack := by
          unfold guardNextThread; simp only [one,↓reduceIte]; rfl
        rw [thread] at active2
        have zv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4,5,12,13,15,22,53] : List Nat)) :=
          blockVal active2 j hj (liveDone j m)
        have pcD : Thread.pc image (Build.block 10 Fn.build_tokenizer.b10 w2 k2 entryStack) = some 0x40442e := by
          rw [builderPc rfl,show (Build.block 10 Fn.build_tokenizer.b10 w2 k2 entryStack).label = 10 from rfl,
            show (Build.block 10 Fn.build_tokenizer.b10 w2 k2 entryStack).index = 0 from rfl]
          decide +kernel
        have reZ := FrontPC.reentry .headerDone ag2 active2.running (ripOfPc ag2 active2.running pcD)
        obtain ⟨frameZ,heapZ⟩ := assemble (fun j hj m => zv j hj (by simp at m ⊢; omega)) reZ
        -- callee-saved registers carried from block 8 through the read and the comparison
        have regZ (j : Nat) (hj : j < 16) (m : j ∈ ([12,13,15] : List Nat)) :
            (Machine.ThreadContext.capture z.machine).GPR[j]'(by omega) = Llama2c.word nominal.values j (by unfold Reg.count; omega) := by
          have e := zv j (by unfold Reg.count; omega) (by simp at m ⊢; omega)
          rw [kept2.get j (by unfold Reg.count; omega) (by intro h19; simp at m h19; omega),vals] at e
          exact (argsOf_get64 _ j hj).symm.trans (congrArg (Value.get 64) e)
        have actX : AtThread l.tid x (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack) := ⟨h.agrees,run₀⟩
        have rax : Llama2c.word v 0 = fp :=
          ((argsOf_get64 _ 0 (by decide)).symm.trans (congrArg (Value.get 64) (blockVal actX 0 (by decide) liveRax))).symm.trans
            h.fpAt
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
          ((((full one).1.timers (store1 ▸ times2))).reframe (s' := z.machine) storeZ)
        have objZ : Build.Object z.machine.external (reg z.machine .rbp) tables := by
          have gK := (h.frame.timers h.physical.safe times).1
          have wK := gK.heap.window
          have slotR : Build.slot v = (S+8+968)-BitVec.ofNat 64 1056 := by
            change Llama2c.word v 4 - 8 = _; rw [x4]; bv_omega
          have chain (r : Range) (hr : r ∈ objectKeep l entry) (off bits : Nat) (fits : off+bits/8 ≤ r.2) (d : Nat)
              (addr : r.1+BitVec.ofNat 64 off = (S+8+968)-BitVec.ofNat 64 d) (dlo : bits/8 ≤ d+56) (dhi : d ≤ 1048-bits/8) :
              memLoad z.machine.external (r.1+BitVec.ofNat 64 off) bits = memLoad x.machine.external (r.1+BitVec.ofNat 64 off) bits := by
            rw [storeZ,loadTimers times2,←store1]
            have kept := Musl.Stdio.FileHeap.fieldKept (p:=r.1) (n:=r.2) (off:=off) (bits:=bits) keptK hr fits
            refine kept.trans ?_
            change memLoad y.machine.external (r.1+BitVec.ofNat 64 off) bits = _
            rw [stored,addr]
            change memLoad (memStore k (Build.slot v) _) _ bits = _
            rw [(KeptBytes.store k (Build.slot v) Build.Field.header.pc).load (wK.readAt (k:=d) (n:=bits/8) (by omega) dlo).1
              (fun q hq => by
                obtain rfl := List.mem_singleton.mp hq
                rw [slotR]
                exact wK.apartAt (by omega) (by decide) dlo (by change 64/8 ≤ 1056+56; decide) (.inr (by omega))),
              ←addr,loadTimers times]
          have r1m : (S+8+368,28) ∈ objectKeep l entry := List.mem_cons_self
          have r2m : (S+8+368+32,512) ∈ objectKeep l entry := List.mem_cons_of_mem _ List.mem_cons_self
          have rbpX : reg x.machine .rbp = S+8+368 := h.frame.rbp
          have at0 (off : Nat) (bits : Nat) (fits : off+bits/8 ≤ 28) :
              memLoad z.machine.external (S+8+368+BitVec.ofNat 64 off) bits = memLoad x.machine.external (S+8+368+BitVec.ofNat 64 off) bits :=
            chain (S+8+368,28) r1m off bits fits (600-off) (objectAddr S off (by omega)) (by omega) (by omega)
          rw [frameZ.rbp]
          refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
          · rw [show S+8+368 = (S+8+968)-BitVec.ofNat 64 600 by bv_omega]
            exact frameZ.heap.window.readAt (by decide) (by decide)
          · have e : memLoad z.machine.external (S+8+368) 64 = memLoad x.machine.external (S+8+368) 64 := by
              simpa using at0 0 64 (by decide)
            rw [e,←rbpX]; exact h.vocab
          · exact (at0 8 64 (by decide)).trans (by rw [←rbpX]; exact h.scores)
          · exact (at0 16 64 (by decide)).trans (by rw [←rbpX]; exact h.sorted)
          · exact (at0 24 32 (by decide)).trans (by rw [←rbpX]; exact h.count)
          · rw [storeZ,loadTimers times2,←store1]
            have dest := (full one).2
            rw [dstEq,sizeEq] at dest
            have word := File.loadedWord (d:=Spec.Llama2c.tokBytes) (p:=0) (by decide +kernel)
              (fun j hj => by simpa using dest j hj)
            exact word.trans (by rw [Calls.Tokenizer.Frozen.header]; rfl)
          · intro u
            have hu := u.toNat_lt
            have c0 := chain (S+8+368+32,512) r2m (2*u.toNat) 8 (by change _ ≤ 512; omega) (568-2*u.toNat)
              (tableAddr S _ (by omega)) (by omega) (by omega)
            have c1 := chain (S+8+368+32,512) r2m (2*u.toNat+1) 8 (by change _ ≤ 512; omega) (568-(2*u.toNat+1))
              (tableAddr S _ (by omega)) (by omega) (by omega)
            obtain ⟨b0,b1⟩ := h.bytes u
            rw [rbpX] at b0 b1
            change memLoad z.machine.external (S+8+368+BitVec.ofNat 64 (2*u.toNat)+32) 8 = u.toBitVec ∧
              memLoad z.machine.external (S+8+368+BitVec.ofNat 64 (2*u.toNat)+32+1) 8 = 0
            change memLoad x.machine.external (S+8+368+BitVec.ofNat 64 (2*u.toNat)+32) 8 = u.toBitVec at b0
            change memLoad x.machine.external (S+8+368+BitVec.ofNat 64 (2*u.toNat)+32+1) 8 = 0 at b1
            rw [byteAddr1 S] at b1 ⊢; rw [byteAddr S] at b0 ⊢
            exact ⟨c0.trans b0,c1.trans b1⟩
        exact indexedToCutWeaken (next ⟨⟨outside2.exhausted,state2,ag2,onlyZ,physZ,heapZ,frameZ,h.account,censusZ⟩,
          ⟨w2,by rw [storeZ]; exact active2.running⟩,h.ownership,objZ,fileZ,fpZ,bytesZ,countZ⟩) (by omega)
      · have thread : guardNextThread .header out.values w2 k2 = Build.block 22 Fn.build_tokenizer.b22 w2 k2 entryStack := by
          unfold guardNextThread; simp only [one,↓reduceIte]
        rw [thread] at active2
        have zv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4,5,22,53] : List Nat)) :=
          blockVal active2 j hj (liveShort j m)
        have pcS : Thread.pc image (Build.block 22 Fn.build_tokenizer.b22 w2 k2 entryStack) = some shortPc := by
          rw [builderPc rfl]
        have reZ := shortReentry ag2 active2.running (ripOfPc ag2 active2.running pcS)
        obtain ⟨frameZ,heapZ⟩ := assemble zv reZ
        have stdioZ := (stdioTimers stdio1 (store1 ▸ times2)).sameStore (s' := z.machine) storeZ
        have zero : Llama2c.word out.values 0 = 0 := by
          cases result with
          | full _ isOne => exact (one (vals.symm ▸ isOne)).elim
          | sticky _ _ _ isZero | stopped _ _ _ _ _ isZero => exact vals.symm ▸ isZero
        have consumedZ : ExitFile.consumed z.machine.external fp := by
          unfold ExitFile.consumed field at short_ ⊢
          rw [storeZ, loadTimers times2, loadTimers times2, ←store1]
          exact short_ zero
        have run22 : Running z l.tid (Build.block 22 Fn.build_tokenizer.b22 w2 z.machine.external entryStack) := by
          rw [storeZ]; exact active2.running
        have fin := iface.short frameZ heapZ physZ stdioZ consumedZ outside2.exhausted state2 ag2 run22 onlyZ
        exact indexedToCutWeaken fin.1 (by have := frameZ.kernel.armedBound; omega))
  exact indexedToCutWeaken walked (by have := kernel1.armedBound; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Machine

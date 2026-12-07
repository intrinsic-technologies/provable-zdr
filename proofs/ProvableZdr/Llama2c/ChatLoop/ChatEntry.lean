import ProvableZdr.Llama2c.ChatLoop.Entry
import ProvableZdr.Llama2c.ChatLoop.HeapRoom
import ProvableZdr.Llama2c.ChatLoop.Public.State
import ProvableZdr.Llama2c.Main.Argv.Stack
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ChatHeap
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Launch.Foreign.Segments

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls

/-- The launch-indexed stdio session shared by the chat row. -/
def chatSession (l : Launch) : Musl.Stdio.Session :=
  ⟨l.initial, default, l.ports.model, l.ports.tokenizer, l.sys, l.user, []⟩

/-- The mapped checkpoint range stored in main's transformer object at `.chat`. -/
def chatCheckpoint (s : KernelState) : Range :=
  (memLoad s.external (mainBase s + 80 + 272) 64, 7160352768)

/-- Static musl shutdown and TLS thread-id cells retained across chat's
    initial `malloc(4608)` and tail `free(tokens)`. -/
def chatExitRanges : List Range :=
  [(0x416fa8, 8), (0x416fe0, 8), (0x417328, 4), (0x4180a8, 4), (0x417320, 1)]

/-- Main's local frame, both prompt sentinels, and the static shutdown/TID cells
    kept across chat's initial `malloc(4608)`. -/
def chatAllocationKeep (s : KernelState) : List Range :=
  [(mainBase s, 976), (mainBase s - 1729, 1), (mainBase s - 1217, 1)] ++ chatExitRanges

/-- Ranges retained across chat's tail `free(tokens)`, including the mapped
    checkpoint, main's frame, the static stdin buffer `(0x4177e0, 1032)`, all
    three static FILEs, and the shutdown/TID cells. -/
def chatFinalKeep (s : KernelState) : List Range :=
  chatCheckpoint s :: (mainBase s, 976) :: FileHeap.staticRanges ++ chatExitRanges

theorem chatFinalKeep_checkpoint (s : KernelState) :
    chatCheckpoint s ∈ chatFinalKeep s :=
  List.mem_cons_self

theorem chatFinalKeep_main (s : KernelState) :
    (mainBase s, 976) ∈ chatFinalKeep s :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem chatFinalKeep_stdinBuf (s : KernelState) :
    (0x4177e0, 1032) ∈ chatFinalKeep s := by
  simp [chatFinalKeep, FileHeap.staticRanges]

theorem chatFinalKeep_streams (s : KernelState) :
    ∀ p ∈ [stdin, stdout, stderr], (p, Musl.Stdio.fileBytes) ∈ chatFinalKeep s := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> simp [chatFinalKeep, FileHeap.staticRanges]

theorem chatFinalKeep_exit (s : KernelState) :
    ∀ r ∈ chatExitRanges, r ∈ chatFinalKeep s := by
  intro r hr
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr))

/-- Build the concrete `Public.Activation` at a physical `.chat` cut. -/
noncomputable def chatActivation (l : Launch) (s : KernelState) (H : HeapState)
    (persistent : KernelData → Prop)
    (exit : Tid → Thread KernelData → Public.Replies → Prop)
    (fault : Knows → Tid → Thread KernelData → Public.Replies → Prop) :
    Public.Activation where
  caller := ⟨argsOf (Machine.ThreadContext.capture s), s.external⟩
  launch := l
  tid := l.tid
  session := chatSession l
  files := []
  env := heapEnv l
  initialHeap := H
  tp := 0x418078
  checkpoint := chatCheckpoint s
  allocationKeep := chatAllocationKeep s
  finalKeep := chatFinalKeep s
  persistent := persistent
  exit := exit
  fault := fault

/-- Recover all six System V ABI argument registers at `.chat` from `CutState.saved`. -/
theorem chatEntryRegs {l ds H} (cut : CutState l .chat ds H) :
    let s := atPrefix l ds
    let base := mainBase s
    reg s .rdi = base + 80 ∧ reg s .rsi = base + 368 ∧ reg s .rdx = base + 48 ∧
      reg s .rcx = 0 ∧ reg s .r8 = 0 ∧ reg s .r9 = 512 := by
  obtain ⟨entered, tail, _, _, inner, spEq, _, _⟩ := cut.saved
  have baseEq : reg (atPrefix l entered) .rsp - 968 = mainBase (atPrefix l ds) := by
    rw [← spEq]
    unfold mainBase callerDepth
    bv_omega
  simpa only [innerFrame, baseEq] using inner

/-- Recover chat's hardware return word (`0x401293`) at the `.chat` cut. -/
theorem chatEntryReturnWord {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) :
    (Call.mk (argsOf (Machine.ThreadContext.capture (atPrefix l ds)))
      (atPrefix l ds).external).ret = 0x401293 := by
  let s := atPrefix l ds
  let slot : ChatSlot l H s := cut.extra
  have addr : (Call.mk (argsOf (Machine.ThreadContext.capture s)) s.external).rsp = reg s .rsp := by
    simp only [Call.rsp, word, argsOf_get]; rfl
  have eqRsp : reg s .rsp = (mainBase s + 968) - BitVec.ofNat 64 976 := by
    unfold mainBase; bv_omega
  have win := slot.locals.heap.window
  have readable : Readable s.external (reg s .rsp) 8 :=
    eqRsp ▸ win.readAt (by decide : 976 ≤ 32712) (by decide : 8 ≤ 976 + 56)
  have top := slot.locals.top
  have low := win.at_ (by decide : 976 ≤ 32712)
  have hLow := win.low
  have bound : (reg s .rsp).toNat + 8 ≤ AddressSpace.userAddressLimit := by
    rw [eqRsp, low]
    omega
  unfold Call.ret
  rw [addr]
  exact Main.BuildTokenizerSampler.loadOfWord (s := s) (a := reg s .rsp) (n := 8) (value := 0x401293)
    readable (by decide) bound here.1.2.1.2 (by decide)

private theorem numDisjoint_sub {a b c : Range} (disj : NumDisjoint a b)
    (lo : b.1.toNat ≤ c.1.toNat) (hi : c.1.toNat + c.2 ≤ b.1.toNat + b.2) :
    NumDisjoint a c := by
  rcases disj with h | h
  · exact Or.inl (Nat.le_trans h lo)
  · exact Or.inr (Nat.le_trans hi h)

private theorem allocKeep_mem_sampler {s : KernelState} {k : Range}
    (hk : k ∈ FileHeap.staticRanges ++ [(mainBase s, 976), (mainBase s - 1729, 1), (mainBase s - 1217, 1)]) :
    k ∈ Main.BuildTokenizerSampler.samplerKeep s.external (mainBase s) := by
  rcases List.mem_append.mp hk with hStatic | hAlloc
  · simp [Main.BuildTokenizerSampler.samplerKeep, hStatic]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hAlloc
    rcases hAlloc with rfl | rfl | rfl <;> simp [Main.BuildTokenizerSampler.samplerKeep]

theorem chatExitRanges_off {E H m k} (inv : HeapInv E m H)
    (dataSeg : (0x416fa0, 0x1220) ∈ E.foreign) (hk : k ∈ chatExitRanges) :
    (∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧
      NumDisjoint k (errnoAddr 0x418078, 4) := by
  have subData : Within (keepRange k) (0x416fa0, 0x1220) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧
      NumDisjoint k (errnoAddr 0x418078, 4) := by
    simp only [chatExitRanges, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by unfold Within keepRange; decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩
  obtain ⟨w, c, e⟩ := subData
  refine ⟨fun r hr => ?_, c, e⟩
  exact NumDisjoint.within w ⟨Nat.le_refl _, Nat.le_refl _⟩ (inv.1.regionsForeign r hr _ dataSeg).symm

theorem chatExitRanges_readable {m k} (shut : Composition.CallLegs.ExitReads m) (hk : k ∈ chatExitRanges) :
    Readable m (keepRange k).1 (keepRange k).2 := by
  simp only [chatExitRanges, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact shut.fini.1
  · exact shut.weak.1
  · exact shut.lock.1
  · exact shut.tid
  · exact shut.flag

private theorem dataRoomAfterAllocFrame {c : Call} {H : HeapState} {need : Nat}
    (room : DataRoom c.mem H need) : DataRoom (Alloc.stored c) H need := by
  obtain ⟨_, eq⟩ := (Alloc.frame c).eq
  intro proc lim cur found
  rw [eq] at cur
  exact room proc lim cur found

private theorem chatExternalKeep {l H s} (slot : ChatSlot l H s) :
    let callerRsp := mainBase s + 968
    ∀ k ∈ chatCheckpoint s :: (FileHeap.staticRanges ++ chatAllocationKeep s),
      NumDisjoint k (callerRsp - 4384, stackScratch) := by
  intro callerRsp k hk
  have win := slot.locals.heap.window
  have low : 32712 ≤ callerRsp.toNat := win.low
  have high : 0x419000 ≤ callerRsp.toNat - 32712 := slot.locals.layout.stackBase
  have a4384 : (callerRsp - 4384).toNat = callerRsp.toNat - 4384 :=
    win.at_ (by decide : 4384 ≤ 32712)
  have hBaseWin : (callerRsp - BitVec.ofNat 64 32712).toNat = callerRsp.toNat - 32712 := win.base
  rcases List.mem_cons.mp hk with rfl | hTail
  · obtain ⟨fx, hfx, fxLo, fxHi⟩ := slot.locals.layout.stackForeign
    rw [hBaseWin] at fxLo fxHi
    have fxDisj := slot.transformer.mapping.2.2.1 fx hfx
    apply numDisjoint_sub fxDisj
    · change fx.1.toNat ≤ (callerRsp - 4384).toNat; omega
    · change (callerRsp - 4384).toNat + stackScratch ≤ fx.1.toNat + fx.2
      unfold stackScratch; omega
  · rcases List.mem_append.mp hTail with hStatic | hAlloc
    · have bound : ∀ r ∈ FileHeap.staticRanges, r.1.toNat + r.2 ≤ 0x419000 := by decide +kernel
      have hkB := bound k hStatic
      exact Or.inl (by change k.1.toNat + k.2 ≤ (callerRsp - 4384).toNat; omega)
    · rcases List.mem_append.mp hAlloc with hStack | hExit
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hStack
        rcases hStack with rfl | rfl | rfl
        · have hBase : (mainBase s).toNat = callerRsp.toNat - 968 := by
            have eq : mainBase s = callerRsp - BitVec.ofNat 64 968 := by dsimp [callerRsp]; bv_omega
            rw [eq]; exact win.at_ (by decide : 968 ≤ 32712)
          exact Or.inr (by change (callerRsp - 4384).toNat + stackScratch ≤ (mainBase s).toNat; unfold stackScratch; omega)
        · have hSys : (mainBase s - 1729).toNat = callerRsp.toNat - 2697 := by
            have eq : mainBase s - 1729 = callerRsp - BitVec.ofNat 64 2697 := by dsimp [callerRsp]; bv_omega
            rw [eq]; exact win.at_ (by decide : 2697 ≤ 32712)
          exact Or.inr (by change (callerRsp - 4384).toNat + stackScratch ≤ (mainBase s - 1729).toNat; unfold stackScratch; omega)
        · have hUsr : (mainBase s - 1217).toNat = callerRsp.toNat - 2185 := by
            have eq : mainBase s - 1217 = callerRsp - BitVec.ofNat 64 2185 := by dsimp [callerRsp]; bv_omega
            rw [eq]; exact win.at_ (by decide : 2185 ≤ 32712)
          exact Or.inr (by change (callerRsp - 4384).toNat + stackScratch ≤ (mainBase s - 1217).toNat; unfold stackScratch; omega)
      · have bound : ∀ r ∈ chatExitRanges, r.1.toNat + r.2 ≤ 0x419000 := by decide +kernel
        have hkB := bound k hExit
        exact Or.inl (by change k.1.toNat + k.2 ≤ (callerRsp - 4384).toNat; omega)

private theorem chatHeapHereCast {E H tp ks m1 m2 r1 r2}
    (h : HeapHere E H tp ks m1 r1 32712 56) (hm : m1 = m2) (hr : r1 = r2) :
    HeapHere E H tp ks m2 r2 32712 56 := by
  subst hm; subst hr; exact h

private theorem chatAllocPreOfCaller {l H s} {c caller : Call}
    (slot : ChatSlot l H s) (shut : Composition.CallLegs.ExitReads s.external)
    (hcArgs : c.args = argsOf (Machine.ThreadContext.capture s))
    (hcMem : c.mem = s.external)
    (hCaller : caller.rsp = mainBase s + 968)
    (reserve : DataRoom (Alloc.stored c) H (Budget.need 4608)) :
    Alloc.Room c ∧
      HeapPre (Alloc.heap c (heapEnv l) H 0x418078 (chatCheckpoint s) (chatAllocationKeep s))
        (Alloc.args c) (Alloc.stored c) := by
  have cRsp : c.rsp = reg s .rsp := by
    unfold Call.rsp; rw [hcArgs]; simp only [word, argsOf_get]; rfl
  have spRel : c.rsp = caller.rsp - 976 := by
    rw [cRsp, hCaller]; unfold mainBase; bv_omega
  have map := slot.transformer.mapping
  have ckKeep : keepRange (chatCheckpoint s) = chatCheckpoint s := rfl
  have ckDataSeg : NumDisjoint (chatCheckpoint s) (0x416fa0, 0x1220) :=
    map.2.2.1 _ slot.locals.layout.dataSeg
  have ckCtx : NumDisjoint (chatCheckpoint s) (ctxAddr, ctxSize) :=
    numDisjoint_sub ckDataSeg (by decide) (by decide)
  have ckErrno : NumDisjoint (chatCheckpoint s) (errnoAddr 0x418078, 4) :=
    numDisjoint_sub ckDataSeg (by decide) (by decide)
  have heapHereAtS : HeapHere (heapEnv l) H 0x418078
      (chatCheckpoint s :: (FileHeap.staticRanges ++ chatAllocationKeep s))
      s.external (mainBase s + 968) 32712 56 := by
    let h0 := slot.locals.heap
    refine { h0 with keepOff := ?_, keepMapped := ?_ }
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hTail
      · exact ⟨fun r hr => by rw [ckKeep]; exact map.2.2.2.1 r hr, ckCtx, ckErrno⟩
      · rcases List.mem_append.mp hTail with hStatic | hAlloc
        · exact h0.keepOff k (allocKeep_mem_sampler (List.mem_append_left _ hStatic))
        · rcases List.mem_append.mp hAlloc with hStack | hExit
          · exact h0.keepOff k (allocKeep_mem_sampler (List.mem_append_right _ hStack))
          · exact chatExitRanges_off h0.inv slot.locals.layout.dataSeg hExit
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hTail
      · exact map.2.2.2.2
      · rcases List.mem_append.mp hTail with hStatic | hAlloc
        · exact h0.keepMapped k (allocKeep_mem_sampler (List.mem_append_left _ hStatic))
        · rcases List.mem_append.mp hAlloc with hStack | hExit
          · exact h0.keepMapped k (allocKeep_mem_sampler (List.mem_append_right _ hStack))
          · exact chatExitRanges_readable shut hExit
  have heapHere : HeapHere (heapEnv l) H 0x418078
      (chatCheckpoint s :: (FileHeap.staticRanges ++ chatAllocationKeep s))
      c.mem caller.rsp 32712 56 :=
    chatHeapHereCast heapHereAtS hcMem.symm hCaller.symm
  have layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 caller.rsp 32712 56 := by
    rw [hCaller]; exact slot.locals.layout
  have abi : caller.rsp.toNat % 16 = 8 := by
    rw [hCaller]; exact slot.locals.abi
  have fs : word c.args 53 = 0x418078 := by
    rw [hcArgs]; exact slot.locals.fs
  have df : c.args[22].get 1 = 0 := by
    rw [hcArgs]; exact slot.locals.df
  have extKeep : ∀ k ∈ chatCheckpoint s :: (FileHeap.staticRanges ++ chatAllocationKeep s),
      NumDisjoint k (caller.rsp - 4384, stackScratch) := by
    rw [hCaller]; exact chatExternalKeep slot
  exact Main.BuildTokenizerSampler.chatAllocation heapHere layout spRel abi fs df extKeep reserve

/-- Every reached `.chat` cut unconditionally discharges `Public.Entry` for `chatActivation`. -/
theorem chatEntryAtCut {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (persistent : KernelData → Prop)
    (exit : Tid → Thread KernelData → Public.Replies → Prop)
    (fault : Knows → Tid → Thread KernelData → Public.Replies → Prop) :
    Public.Entry (chatActivation l (atPrefix l ds) H persistent exit fault) (Loop.pipeSpent l) := by
  let s := atPrefix l ds
  let c : Call := ⟨argsOf (Machine.ThreadContext.capture s), s.external⟩
  let slot : ChatSlot l H s := cut.extra
  have regs := chatEntryRegs cut
  have pages : H.dataPages ≤ 1246890 := by
    obtain ⟨mid, built, setup, pieces, calls⟩ := cut.budget
    exact pagesAtChatAllocation (spent := [256000]) setup pieces calls ⟨[4608, 512000], rfl⟩ (by decide)
  have reserveAtEntry : DataRoom c.mem H (Budget.need 4608) := by
    have hRoom := (roomAtChatAllocation cut.heap pages (by decide : 4608 ≤ 512000)
      (Launch.Foreign.dataPagesAtLaunch l.ok.loaded) (fun _ _ => cut.kernel.dataLimit.soft)).2
    have eqNeed : needPages 4608 = Budget.need 4608 := by decide
    exact eqNeed ▸ hRoom
  have reserve : DataRoom (Alloc.stored c) H (Budget.need 4608) :=
    dataRoomAfterAllocFrame reserveAtEntry
  obtain ⟨dummyCaller, hDummy⟩ : ∃ caller : Call, caller.rsp = mainBase s + 968 :=
    ⟨⟨(argsOf (Machine.ThreadContext.capture s)).set 4 ⟨64, mainBase s + 968⟩, s.external⟩,
      by simp [Call.rsp, word]⟩
  obtain ⟨room, heapPre⟩ := chatAllocPreOfCaller (c := c) slot cut.shutdown rfl rfl hDummy reserve
  have win := slot.locals.heap.window
  have low : 32712 ≤ (mainBase s + 968).toNat := win.low
  have high : 0x419000 ≤ (mainBase s + 968).toNat - 32712 := slot.locals.layout.stackBase
  have cRsp : c.rsp = reg s .rsp := by simp only [c, Call.rsp, word, argsOf_get]; rfl
  have spAddr : Alloc.sp c = (mainBase s + 968) - BitVec.ofNat 64 3352 := by
    unfold Alloc.sp Alloc.bottom; rw [cRsp]; unfold mainBase; bv_omega
  have pushAddr : Alloc.sp c - 8 = (mainBase s + 968) - BitVec.ofNat 64 3360 := by
    rw [spAddr]; bv_omega
  have spNat : (Alloc.sp c).toNat = (mainBase s + 968).toNat - 3352 := by
    rw [spAddr]; exact win.at_ (by decide : 3352 ≤ 32712)
  have pushNat : (Alloc.sp c - 8).toNat = (mainBase s + 968).toNat - 3360 := by
    rw [pushAddr]; exact win.at_ (by decide : 3360 ≤ 32712)
  have emptyOut : Loop.pipeSpent l c.mem ≤ prefixLimit 0 := by
    have hZero := slot.locals.pristine.output
    have eqSpent : Loop.pipeSpent l c.mem =
        (Spec.Llama2c.pipeBytes s l.ports.sink).length + stdoutPending s + stderrPending s := by
      simp only [Loop.pipeSpent, pipeWritten, Spec.Llama2c.pipeBytes, stdoutPending, stderrPending, filePending, c]
    rw [eqSpent, hZero]
    exact Nat.zero_le _
  have stepsEq : (word c.args 9).setWidth 32 = 512 := by
    have h9 : word c.args 9 = reg s .r9 := by simp only [c, word, argsOf_get]; rfl
    rw [h9, regs.2.2.2.2.2]; decide
  have sysEq : word c.args 8 = 0 := by
    have h8 : word c.args 8 = reg s .r8 := by simp only [c, word, argsOf_get]; rfl
    exact h8.trans regs.2.2.2.2.1
  have usrEq : word c.args 1 = 0 := by
    have h1 : word c.args 1 = reg s .rcx := by simp only [c, word, argsOf_get]; rfl
    exact h1.trans regs.2.2.2.1
  refine ⟨here.1.1.current, room, slot.locals.layout.codeEq, stepsEq, sysEq, usrEq,
    heapPre, by change 0x419000 ≤ (Alloc.sp c).toNat; omega, ?_, ?_, emptyOut, chatFinalKeep_streams s⟩
  · intro e he
    have lo := Main.Argv.codeEnd he
    exact Or.inl (by change e.1.toNat + 1 ≤ (Alloc.sp c).toNat; omega)
  · intro e he
    have lo := Main.Argv.codeEnd he
    exact Or.inl (by change e.1.toNat + 1 ≤ (Alloc.sp c - 8).toNat; omega)

end ProvableZdr.Llama2c.ChatLoop

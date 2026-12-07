import ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill.Buffer
import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides

namespace ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls Llama2c.ChatLoop
open Parts.Chat.NativePrompt

/-- Instruction paths stop before consuming the guide frame. Only a failed
    read executes the final fgets RET. -/
inductive Finish (null : Public.Out → Prop) (byte : Uflow.Out → Prop) (a : Thread KernelData) : Prop where
  | failed {n t o} : StepsN Img.image n a t → t.step Img.image = .done o → null o → Finish null byte a
  | got {n o} : StepsN Img.image n a (Fgets.block 29 Img.Fn.fgets.b29 o.values o.store []) →
      byte o → Finish null byte a

inductive Route (l : Launch) (null : Public.Out → Prop) (byte : Uflow.Out → Prop) (a : Thread KernelData) : Prop where
  | pure : Finish null byte a → Route l null byte a
  | read {reader w regs n} :
      Prompt.ScalarReadEnv l reader → ReadRequest.Input reader 0x4177e8 0 →
      StepsN Img.image n a (ReadRequest.atSite true w (ReadRequest.prepared reader 0x4177e8) (Uflow.frames (Fgets.frames []))) →
      (ReadRequest.atSite true w (ReadRequest.prepared reader 0x4177e8) (Uflow.frames (Fgets.frames []))).blockStep Img.image =
        .kernel regs (ReadRequest.prepared reader 0x4177e8) (.block "__stdio_read" 9 10 (Uflow.frames (Fgets.frames []))) →
      ReadRequest.Request reader 0x4177e8 0 True regs →
      (∀ {before answers u t e req pipe copied value}, Prompt.ScalarReadOutcome l reader before answers u t e req pipe copied value →
        Finish null byte ((ReadReply.fromKernel true u t.external).withStack (Uflow.frames (Fgets.frames [])))) → Route l null byte a

attribute [local irreducible] X86Proofs.memStore

private theorem bv_sub_sub_f (x : Ptr) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega
private theorem taskEntry_of_kept_f {m k : KernelData} {W : List Range} {tid : Tid}
    (fr : KeptBytes m k W) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  exact ⟨by rw [eq]; exact h.current, fun t' tk ht' => h.alone t' tk (by rw [eq] at ht'; exact ht')⟩
private theorem pipeInputWindow_of_ext {l s1 s2 suffix} (h : s2.external = s1.external)
    (w : PipeInputWindow l s1 suffix) : PipeInputWindow l s2 suffix := by
  obtain ⟨buf, hb, hp⟩ := w
  exact ⟨buf, h ▸ hb, by simpa only [Spec.Llama2c.pipeBytes, h] using hp⟩
private theorem pipeBytes_of_drained_win {l m rem}
    (hDr : field m stdin 8 64 = field m stdin 16 64)
    (hWin : PipeInputWindow l { l.initial with external := m } rem) :
    Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source = rem := by
  obtain ⟨buf, view, hEq⟩ := hWin
  have hLen0 : buf.length = 0 := by
    have he := view.extent
    dsimp only at he
    rw [hDr] at he; omega
  have hNil : buf = [] := List.eq_nil_of_length_eq_zero hLen0
  simpa [hNil] using hEq
private theorem afterLowStackPush {l entry H c dstOff m m'} {phase : ChatInputPhase} {lost suffix : List UInt8}
    {a : Ptr} {k : Nat}
    (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (task : CallsTaskEntry m l.tid)
    (hSent : Prompt.Sentinel m (Fgets.dest c))
    (hSplit : phase.remaining l = lost ++ suffix)
    (hWin : PipeInputWindow l { l.initial with external := m } suffix)
    (hk1 : 3416 ≤ k) (hk2 : k ≤ 32712)
    (hAddr : a = (mainBase entry + 968) - BitVec.ofNat 64 k)
    (hFr : KeptBytes m m' [(a, 8)]) :
    ChatPersistent l entry m' ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' } ∧
      CallsTaskEntry m' l.tid ∧
      FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m m' ∧
      DestBytesKept (Fgets.dest c) m m' ∧
      Prompt.Sentinel m' (Fgets.dest c) ∧
      PipeInputWindow l { l.initial with external := m' } suffix ∧
      field m' stdin 8 64 = field m stdin 8 64 ∧
      field m' stdin 16 64 = field m stdin 16 64 ∧
      field m' stdin 0 32 = field m stdin 0 32 ∧
      m'.currentSpace? = m.currentSpace? ∧ m'.fileSystem = m.fileSystem := by
  have hSb := p.layout.stackBase; have hLow := p.window.low; have hHi := p.window.high
  have hSpB := g.sp48_bounds p; have hDstB := g.dest_bounds p
  have sf := p.belowChatSp_facts (w := (a, 8)) (k := k) (by omega) (by omega) (by dsimp only; omega) hAddr
  have aNat : a.toNat = (mainBase entry + 968).toNat - k := by rw [hAddr]; exact p.window.at_ hk2
  have fbk : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m m' :=
    FgetsBytesKept.of_kept p hFr (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩)
      hSpB.2.2 hDstB.2.2
  have p' : ChatPersistent l entry m' :=
    p.afterLocalWrites hFr (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact sf.1)
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact sf.2.1)
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact sf.2.2.1)
  have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have loadIn {off bits : Nat} (hpos : 0 < bits / 8) (hfit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field m' stdin off bits = field m stdin off bits := by
    have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    apply hFr.load (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact p.window.injective.apart (by rw [addr]; omega) (by omega) (.inl (by dsimp only; rw [addr]; omega))
  have rep' : FileRep m' stdin .stdin :=
    stdio.staticIn.words (hFr.readable stdio.staticIn.readable) (hFr.writable stdio.staticIn.writable)
      (hFr.readable stdio.staticIn.bufRead) (hFr.writable stdio.staticIn.bufWrite)
      (fun _ _ hmem => loadIn (repWordsFit _ hmem).1 (repWordsFit _ hmem).2)
  have hWin' : PipeInputWindow l { l.initial with external := m' } suffix :=
    hWin.afterWrites hFr (loadIn (by decide) (by decide)) (loadIn (by decide) (by decide))
      (fun i hi w hw => by
        obtain rfl := List.mem_singleton.mp hw
        exact p.apartFromStatic (ChatPersistent.stdinLiveByteBound stdio.staticIn hi) ⟨by omega, by omega⟩)
  obtain ⟨_, eqM⟩ := hFr.eq
  have hPipes' : PipeFrame l { l.initial with external := m' } := by
    rw [eqM]; exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have hStdio' := (stdioInv_of_fgetsKept p stdio fbk hDstB.1 hFr.space hPipes'
    (by simp [KernelData.pipe?, eqM]) rep' (stdinWindow_of_suffix hSplit hWin')).1
  have hDbk : DestBytesKept (Fgets.dest c) m m' := by
    intro i hi
    have hDi : (Fgets.dest c + BitVec.ofNat 64 i).toNat = (Fgets.dest c).toNat + i :=
      toNat_add_ofNat hDstB.2.2 hi
    have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
      rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
    have hDstLo := g.hDstLo; have hDstHi := g.hDstHi
    apply hFr.bytes _ (by rw [hDi]; omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact p.window.injective.apart (by rw [hDi]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hDi]; omega))
  have hSent' : Prompt.Sentinel m' (Fgets.dest c) := hDbk.sentinel hSent
  exact ⟨p', hStdio', taskEntry_of_kept_f hFr task, fbk, hDbk, hSent', hWin',
    loadIn (by decide) (by decide), loadIn (by decide) (by decide), loadIn (by decide) (by decide),
    by rw [eqM]; rfl, by rw [eqM]⟩

structure Preserved (l : Launch) (entry : KernelState) (H : HeapState) (c : Call) (m k : KernelData) : Prop where
  persistent : ChatPersistent l entry k
  stdio : PipeStdioInv l (FileHeap.owns H) [] {l.initial with external := k}
  task : CallsTaskEntry k l.tid
  spent : Loop.pipeSpent l k = Loop.pipeSpent l m
  sentinel : Prompt.Sentinel k (Fgets.dest c)
  kept : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m k
  space : k.currentSpace? = m.currentSpace?
  fs : k.fileSystem = m.fileSystem

structure Null (l : Launch) (entry : KernelState) (H : HeapState) (c : Call) (m : KernelData)
    (v : Regs) (phase : ChatInputPhase) (o : Public.Out) : Prop where
  abi : c.Returns o
  flag : o.values[22] = v[22]
  result : ∃ consumed, Guide.PipeReadResult l {l.initial with external := c.mem} {l.initial with external := o.store}
    (Fgets.dest c) (word o.values 0) (phase.remaining l) (.readFailed consumed)
  mem : Preserved l entry H c m o.store

structure Byte (l : Launch) (entry : KernelState) (H : HeapState) (c : Call) (m : KernelData)
    (v : Regs) (rem : List UInt8) (o : Uflow.Out) : Prop where
  value : ∃ b, rem[0]? = some b ∧ word o.values 0 = b.toBitVec.setWidth 64
  flag : o.values[22] = v[22]
  frame : Fgets.ExitFrame c o.store
  regs : Fgets.Registers c o.values
  pos : word o.values 12 = word v 12
  left : word o.values 15 = word v 15
  window : PipeInputWindow l {l.initial with external := o.store} (rem.drop 1)
  bytes : DestBytesKept (Fgets.dest c) m o.store
  mem : Preserved l entry H c m o.store

set_option maxHeartbeats 1800000 in
theorem route {l entry H c dstOff site m0 v0 st u0} {phase : ChatInputPhase} {filled : Nat}
    {lost rem : List UInt8} {v m}
    (g : FgetsGeom entry c dstOff)
    (gw : Guide.PipeGateway l (FileHeap.owns H) (phase.remaining l) site { l.initial with external := m0 } v0 st c u0)
    (hFit : filled ≤ 510)
    (hSplit : phase.remaining l = lost ++ rem)
    (empty : rem = [] → filled = 0 ∧ lost = [])
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (task : CallsTaskEntry m l.tid)
    (hFrame : Fgets.ExitFrame c m)
    (hRegs : Fgets.Registers c v)
    (hPos : word v 12 = Fgets.dest c + BitVec.ofNat 64 filled)
    (hLeft : word v 15 = BitVec.ofNat 64 (511 - filled))
    (hDrained : field m stdin 8 64 = field m stdin 16 64)
    (hWin : PipeInputWindow l { l.initial with external := m } rem)
    (hSent : Prompt.Sentinel m (Fgets.dest c)) :
    Route l (Null l entry H c m v phase) (Byte l entry H c m v rem) (Fgets.block 28 Img.Fn.fgets.b28 v m []) := by
  have hSpB := g.sp48_bounds p; have hDstB := g.dest_bounds p
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have saved {k} (hFbkAll : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m k) : ∀ i : Fgets.Slot, i.val ≤ 6 →
      memLoad k (StackWords.slot c i) 64 = memLoad m (StackWords.slot c i) 64 := by
    intro i hi
    have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
      rw [g.slot_eq i]; exact p.window.at_ (by omega)
    have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
      rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
    have := g.hDstHi
    exact hFbkAll.loadAboveOutsideDest p hSpB.2.1 (by omega) (by change _ + 8 ≤ _; omega) (.inl (by omega))
  -- 1. Push return PC at `slot c 10 = base - 3440` and enter `__uflow`
  have w10 : Writable Img.code m (StackWords.slot c (10 : Fgets.Slot)) 8 := by
    rw [g.slot_eq (10 : Fgets.Slot)]; exact p.window.writeAt (by decide) (by decide)
  obtain ⟨inner, uEntry, child, hEntUflow, ⟨jCall, hjCall, pathCall⟩, hDfInner⟩ :=
    fgetsCallUflow (s := []) w10 hRegs hPos hLeft
  have kPush10 : KeptBytes m inner.mem [(StackWords.slot c (10 : Fgets.Slot), 8)] :=
    child.mem ▸ KeptBytes.store ..
  obtain ⟨p1, stdio1, task1, fbk1, dbk1, sent1, win1, h8_1, h16_1, h0_1, sp1, fs1⟩ :=
    afterLowStackPush g p stdio task hSent hSplit hWin (k := 3440) (by decide) (by decide)
      (g.slot_eq (10 : Fgets.Slot)) kPush10
  have hPipe1 : Spec.Llama2c.pipeBytes { l.initial with external := inner.mem } l.ports.source = rem :=
    pipeBytes_of_drained_win (by rw [h8_1, h16_1, hDrained]) win1
  have hUflowRoom : Uflow.Room inner stdin := fgetsUflowRoom g p1 stdio1.staticIn child.sp
  have hInnerRet : inner.Returnable :=
    ⟨by rw [child.sp, g.slot_eq (10 : Fgets.Slot)]; exact p1.window.readAt (by decide) (by decide),
     by rw [child.ret]; decide⟩
  have hInnerFs : word inner.args 53 = 0x418078 :=
    (congrArg Prod.fst child.ctrl).trans g.hFs

  have rep : FileRep inner.mem (word inner.args 7) .stdin := child.file ▸ stdio1.staticIn
  have flag : memLoad inner.mem (word inner.args 7) 32 &&& ~~~(48 : BitVec 32) = 9 := by
    simpa [field, FileKind.baseFlags] using rep.flags
  obtain ⟨uT,wT,mT,enT,⟨_,_,pathT⟩,afterT⟩ := Uflow.toTest inner hInnerRet (child.file ▸ hUflowRoom)
    (rep.noPendingWrite (by decide) (by decide)) (Toread.permitsRead _ flag) (Fgets.frames [])
  cases Option.some.inj (enT.symm.trans hEntUflow)
  have dfT : wT[22] = inner.args[22] := by
    obtain ⟨F, body, hF, hB, rfl⟩ := Thread.enterFn_eq_some enT
    exact Basic.Direction.steps Basic.Direction.frozen hF hB ⟨_,Nat.le_refl _,pathT⟩
  by_cases live : memLoad inner.mem stdin 32 &&& (16 : BitVec 32) = 0
  · have zero : word wT 0 = 0 := by rw [afterT.result, child.file, Toread.eofBit, ite_eq_left live]
    obtain ⟨reader,uRead,childRead,hEntRead,⟨_,_,pathReader⟩⟩ := Uflow.dispatch afterT
      (child.file ▸ hUflowRoom) zero (afterT.target hUflowRoom child.file stdio1.staticIn) (Fgets.frames [])
    have hDfRead : reader.args[22] = inner.args[22] := by
      obtain ⟨F, body, hF, hB, rfl⟩ := Thread.enterFn_eq_some hEntRead
      exact (Basic.Direction.steps Basic.Direction.frozen Uflow.lookup___uflow rfl ⟨_,Nat.le_refl _,pathReader⟩).trans dfT
    obtain ⟨p2, stdio2, task2, fbk2, dbk2, sent2, win2, h8_2, h16_2, h0_2, sp2, fs2⟩ :=
      afterToread_state g p1 stdio1 task1 sent1 child.sp child.file hUflowRoom hSplit hPipe1 afterT
    have kLink32 : KeptBytes mT reader.mem [(Uflow.slot inner 32, 8)] :=
      childRead.memory ▸ KeptBytes.store ..
    have hSp10 : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3440 :=
      child.sp.trans (g.slot_eq (10 : Fgets.Slot))
    have hSlot32Eq : Uflow.slot inner 32 = (mainBase entry + 968) - BitVec.ofNat 64 3472 := by
      unfold Uflow.slot; rw [hSp10, bv_sub_sub_f]
    obtain ⟨p3, stdio3, task3, fbk3, dbk3, sent3, win3, h8_3, h16_3, h0_3, sp3, fs3⟩ :=
      afterLowStackPush g p2 stdio2 task2 sent2 hSplit win2 (k := 3472) (by decide) (by decide)
        hSlot32Eq kLink32
    have hDrained3 : field reader.mem stdin 8 64 = field reader.mem stdin 16 64 := by
      rw [h8_3, h16_3, h8_2, h16_2]
    have hPipe3 : Spec.Llama2c.pipeBytes { l.initial with external := reader.mem } l.ports.source = rem :=
      pipeBytes_of_drained_win hDrained3 win3
    have hReadFile : word reader.args 7 = stdin := childRead.file.trans child.file
    have hReadFs : word reader.args 53 = 0x418078 :=
      (congrArg Prod.fst childRead.control).trans hInnerFs
    obtain ⟨rInput, rLayout, rScratch⟩ :=
      fgetsReadRooms g p3 stdio3.staticIn child.sp hReadFile childRead.dest childRead.count childRead.stack hReadFs
    have hReadRetPC : reader.ret = Uflow.readPC := by
      change memLoad reader.mem reader.rsp 64 = Uflow.readPC
      rw [childRead.stack, childRead.memory]
      exact memLoad_memStore_kernel Img.code mT _ (by decide) (by decide) _
        (afterT.frame.writable (hUflowRoom.write 32 (by decide) (by decide)))
    have hReadRet : reader.Returnable :=
      ⟨by rw [childRead.stack, hSlot32Eq]; exact p3.window.readAt (by decide) (by decide),
       by rw [hReadRetPC]; decide⟩
    have hInnerSavedAtReader : memLoad reader.mem (Uflow.slot inner 8) 64 = word inner.args 3 ∧
        memLoad reader.mem inner.rsp 64 = inner.ret ∧ inner.ret.toNat < Memory.userLimit := by
      have hEq8 : memLoad reader.mem (Uflow.slot inner 8) 64 = memLoad mT (Uflow.slot inner 8) 64 := by
        apply kLink32.load (by
          have eq8 : Uflow.slot inner 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
            unfold Uflow.slot; rw [hSp10, bv_sub_sub_f]
          rw [eq8, p2.window.at_ (by decide : 3448 ≤ 32712)]; omega)
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact Apart.of_space' afterT.frame.space (hUflowRoom.separate 8 (by decide) 32 (by decide) (by decide))
      have hEq0 : memLoad reader.mem inner.rsp 64 = memLoad mT inner.rsp 64 := by
        apply kLink32.load (by rw [hSp10, p2.window.at_ (by decide : 3440 ≤ 32712)]; omega)
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        have h0 : Uflow.slot inner 0 = inner.rsp := by simp [Uflow.slot]
        rw [← h0]; exact Apart.of_space' afterT.frame.space (hUflowRoom.separate 0 (by decide) 32 (by decide) (by decide))
      exact ⟨hEq8.trans afterT.savedRbx, hEq0.trans afterT.returnWord, hInnerRet.2⟩
    have hFbkToReader : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m reader.mem :=
      (fbk1.trans fbk2).trans fbk3
    have hSpToReader : reader.mem.currentSpace? = m.currentSpace? := sp3.trans (sp2.trans sp1)
    have hFsToReader : reader.mem.fileSystem = m.fileSystem := fs3.trans (fs2.trans fs1)
    have hReadEnv : Prompt.ScalarReadEnv l reader := p3.scalarReadEnv stdio3 task3.current hReadFile

    obtain ⟨u',wK,regsK,ent,⟨_,_,pathK⟩,stepK,reqK⟩ := ReadRequest.requestAt reader 0x4177e8 0
      (Uflow.frames (Fgets.frames [])) rInput
    cases Option.some.inj (ent.symm.trans hEntRead)
    simp only [childRead.count, decide_true, ite_true] at pathK stepK reqK
    refine .read hReadEnv rInput (((pathCall.trans pathT).trans pathReader).trans pathK) stepK reqK ?_
    intro before answers uRet tRet eS rPipe qPipe copied value out
    have hBeforePB : Spec.Llama2c.pipeBytes before l.ports.source = rem := by
      have : Spec.Llama2c.pipeBytes before l.ports.source =
          Spec.Llama2c.pipeBytes { l.initial with external := reader.mem } l.ports.source := by
        simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, out.beforePipes]
      exact this.trans hPipe3
    obtain ⟨prior, hExpPrior, hPhPrior⟩ := out.entered
    by_cases hPosVal : 0 < value
    · -- Positive read (`value > 0`): returns head byte to `block 29`
      have hBufApart := ScalarRefill.bufferApart p3 childRead hSlot32Eq hReadFile hSp10 out
      obtain ⟨oRead, runRead, abiRead, postRead, oneRead, ⟨byte, hHead, hLoadByte⟩, hWinRead⟩ :=
        Prompt.scalarPositiveReturnWithPost out.copy out.reading out.buffers out.inj
          hExpPrior hPhPrior out.beforeCurrent out.queue rInput rLayout hReadRet out.saved
          childRead.count hReadFile out.length out.dst out.result hPosVal stdio3.staticIn.bufRead hBufApart
      have hHeadRem : rem[0]? = some byte := hBeforePB ▸ hHead
      have hSplitDrop : phase.remaining l = (lost ++ [byte]) ++ rem.drop 1 := by
        cases rem with
        | nil => simp at hHeadRem
        | cons hd tl =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hHeadRem
          subst hHeadRem
          simpa [List.append_assoc] using hSplit
      have hWinReadRem : PipeInputWindow l { tRet with external := oRead.store } (rem.drop 1) :=
        hBeforePB ▸ hWinRead
      obtain ⟨p4, stdio4, task4, fbk4, dbk4, sent4, retFrame4, byteRd4, sp4, fs4⟩ :=
        afterScalarPositive_state g p3 stdio3 task3 sent3 child.sp hInnerSavedAtReader childRead
          childRead.stack hReadFile childRead.dest childRead.count out hPosVal postRead abiRead oneRead
          hSplitDrop hWinReadRem
      obtain ⟨hPopRead, outU, runU, abiU, valU, storeU, winU⟩ :=
        Prompt.uflowScalarReturn childRead abiRead hReadRetPC
          (Fgets.frames []) retFrame4 (fun _ => byteRd4) hWinReadRem
      have hDfReadRet : oRead.values[22] = uRet[22] :=
        Musl.Stdio.Direction.within (f := "__stdio_read") (b := 10) (by decide)
          (by rw [Thread.enter_of_func (ReadRequest.syscallSite true).func]; rfl) runRead
      have hDfU : outU.values[22] = oRead.values[22] :=
        Musl.Stdio.Direction.within (f := "__uflow") (b := 3) (by decide)
          (by rw [Thread.enter_of_func Uflow.lookup___uflow]; rfl) runU
      have hDfAll : outU.values[22] = v[22] :=
        hDfU.trans (hDfReadRet.trans (out.df.trans (hDfRead.trans hDfInner)))
      have hValU : word outU.values 0 = byte.toBitVec.setWidth 64 := by
        simpa [oneRead, hLoadByte] using valU
      have hFbkAll : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outU.store :=
        storeU ▸ hFbkToReader.trans fbk4
      have hDbkAll : DestBytesKept (Fgets.dest c) m outU.store :=
        storeU ▸ ((dbk1.trans dbk2).trans dbk3).trans dbk4
      have hSpAll : outU.store.currentSpace? = m.currentSpace? :=
        (congrArg KernelData.currentSpace? storeU).trans (sp4.trans hSpToReader)
      have hFsAll : outU.store.fileSystem = m.fileSystem :=
        (congrArg KernelData.fileSystem storeU).trans (fs4.trans hFsToReader)
      have hViewU : Memory.space outU.store = Memory.space inner.mem := by
        have h1 : outU.store.currentSpace? = inner.mem.currentSpace? :=
          (congrArg KernelData.currentSpace? storeU).trans (sp4.trans (sp3.trans sp2))
        simp [Memory.space, h1]
      obtain ⟨frameU, regsU, posU, leftU⟩ := child.restore hFrame abiU hViewU (saved hFbkAll)
      have hSpentEq : Loop.pipeSpent l outU.store = Loop.pipeSpent l m := by
        have hSinkEq : outU.store.pipe? l.ports.sink = m.pipe? l.ports.sink := by
          rw [storeU]
          obtain ⟨_, eq1⟩ := kPush10.eq
          obtain ⟨_, eq2⟩ := afterT.frame.eq
          obtain ⟨_, eq3⟩ := kLink32.eq
          have hP1 : inner.mem.pipes = m.pipes := by rw [eq1]
          have hP2 : mT.pipes = inner.mem.pipes := by rw [eq2]
          have hP3 : reader.mem.pipes = mT.pipes := by rw [eq3]
          have hO4 : oRead.store.pipe? l.ports.sink = tRet.external.pipe? l.ports.sink := by
            have hM : ¬ (word uRet 0).toNat ≤ ReadRequest.directLength reader := by
              have hRep : (word uRet 0).toNat = value.toNat := by
                have sg : (word uRet 0).msb = false := by
                  simp [BitVec.msb_eq_toInt, show ¬ (word uRet 0).toInt < 0 by rw [out.result]; omega]
                have hRes := out.result
                rw [BitVec.toInt_eq_toNat_of_msb sg] at hRes; omega
              simp only [ReadRequest.directLength, childRead.count, BitVec.sub_self, BitVec.toNat_zero, hRep]; omega
            unfold ReadFile.Positive at postRead
            simp only [hM, ite_false, childRead.count, BitVec.sub_self, BitVec.sub_zero] at postRead
            obtain ⟨_, eqF⟩ := (postRead.2.1 ▸ ReadLine.filledFrame reader uRet tRet.external (word uRet 0 + ReadLine.buffer) out.saved.sp).eq
            simp [KernelData.pipe?, eqF]
          exact hO4.trans (out.afterSink.trans (by simp [KernelData.pipe?, hP3, hP2, hP1]))
        have hViewAll : Memory.space outU.store = Memory.space m := by simp [Memory.space, hSpAll]
        exact (stdioInv_of_fgetsKept p stdio hFbkAll hDstB.1 hViewAll
          (by simpa [storeU] using stdio4.pipes) hSinkEq (storeU ▸ stdio4.staticIn)
          (by simpa [storeU] using stdio4.input)).2
      have hPopU := Fgets.hardwareReturn outU [] (child.ret ▸ abiU.1)

      obtain ⟨_,_,_,stepsR,lastR⟩ := runRead.under rfl (Uflow.frames (Fgets.frames []))
      obtain ⟨_,_,_,stepsU,lastU⟩ := runU.under rfl (Fgets.frames [])
      exact .got (((stepsR.trans (.succ (lastR.trans hPopRead) (.zero _))).trans stepsU).trans
        (.succ (lastU.trans hPopU) (.zero _)))
        ⟨⟨byte,hHeadRem,hValU⟩,hDfAll,frameU,regsU,posU.trans hPos.symm,leftU.trans hLeft.symm,
          pipeInputWindow_of_ext rfl winU,hDbkAll,storeU ▸ p4,by simpa [storeU] using stdio4,
          storeU ▸ task4,hSpentEq,storeU ▸ sent4,hFbkAll,hSpAll,hFsAll⟩
    · -- Non-positive read (`value ≤ 0`): returns `NULL` from `fgets`
      have hRaw : value = 0 ∨ (-4095 ≤ value ∧ value < 0) := by
        rcases out.range with hP | hR
        · exact (hPosVal hP).elim
        · exact hR
      obtain ⟨oRead, runRead, abiRead, zeroRead⟩ :=
        Prompt.scalarNonpositiveReturn out.copy out.buffers hExpPrior hPhPrior out.beforeCurrent
          rInput rLayout rScratch hReadRet out.saved out.result hRaw
      have hAway := ScalarRefill.cursorApart p3 childRead hSlot32Eq hReadFile hReadFs out
      have hWinFail : PipeInputWindow l { tRet with external := oRead.store } rem :=
        hBeforePB ▸ Prompt.windowAfterScalarFailure out.copy out.buffers hExpPrior hPhPrior out.beforeCurrent
          out.queue (by rcases hRaw with h0 | hE <;> omega) rInput rLayout hReadFile hDrained3 zeroRead hAway
      obtain ⟨p4, stdio4, task4, fbk4, sent4, retFrame4, hNoEof4, sp4, fs4⟩ :=
        afterScalarFailure_state g p3 stdio3 sent3 child.sp hInnerSavedAtReader childRead
          childRead.stack hReadFile hReadFs hDrained3 out hRaw zeroRead abiRead hSplit hWinFail
      obtain ⟨hPopRead, outU, runU, abiU, valU, storeU, winU⟩ :=
        Prompt.uflowScalarReturn childRead abiRead hReadRetPC
          (Fgets.frames []) retFrame4 (by simp [zeroRead.1]) hWinFail
      have hEofVal : word outU.values 0 = 0xffffffff := by simpa [zeroRead.1] using valU
      have hFbkAll : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outU.store :=
        storeU ▸ hFbkToReader.trans fbk4
      have hSpAll : outU.store.currentSpace? = m.currentSpace? :=
        (congrArg KernelData.currentSpace? storeU).trans (sp4.trans hSpToReader)
      have hFsAll : outU.store.fileSystem = m.fileSystem :=
        (congrArg KernelData.fileSystem storeU).trans (fs4.trans hFsToReader)
      have hViewU : Memory.space outU.store = Memory.space inner.mem := by
        have h1 : outU.store.currentSpace? = inner.mem.currentSpace? :=
          (congrArg KernelData.currentSpace? storeU).trans (sp4.trans (sp3.trans sp2))
        simp [Memory.space, h1]
      obtain ⟨frameU, regsU, posU, _⟩ := child.restore hFrame abiU hViewU (saved hFbkAll)
      obtain ⟨outF, runF, abiF, nullF, storeF⟩ := fgetsNullAt frameU regsU posU hFit hEofVal
        ((storeU ▸ stdio4.staticIn).readable.sub (Nat.le_refl _) (by decide))
        (fun pos => storeU ▸ hNoEof4 (fun emp => by have := (empty (hBeforePB.symm.trans emp)).1; omega))
      have hDfReadRet : oRead.values[22] = uRet[22] :=
        Musl.Stdio.Direction.within (f := "__stdio_read") (b := 10) (by decide)
          (by rw [Thread.enter_of_func (ReadRequest.syscallSite true).func]; rfl) runRead
      have hDfU : outU.values[22] = oRead.values[22] :=
        Musl.Stdio.Direction.within (f := "__uflow") (b := 3) (by decide)
          (by rw [Thread.enter_of_func Uflow.lookup___uflow]; rfl) runU
      have hDfF : outF.values[22] = outU.values[22] :=
        Musl.Stdio.Direction.within (f := "fgets") (b := 29) (by decide)
          (by rw [Thread.enter_of_func Fgets.lookup]; rfl) runF
      have hDfAll : outF.values[22] = v[22] :=
        hDfF.trans (hDfU.trans (hDfReadRet.trans (out.df.trans (hDfRead.trans hDfInner))))
      have hStoreEq : outF.store = oRead.store := storeF.trans storeU
      have hSpentEq : Loop.pipeSpent l outF.store = Loop.pipeSpent l m := by
        have hSinkEq : outF.store.pipe? l.ports.sink = m.pipe? l.ports.sink := by
          rw [hStoreEq]
          obtain ⟨_, eq1⟩ := kPush10.eq
          obtain ⟨_, eq2⟩ := afterT.frame.eq
          obtain ⟨_, eq3⟩ := kLink32.eq
          obtain ⟨_, eq4⟩ := zeroRead.2.2.1.eq
          exact (show oRead.store.pipe? l.ports.sink = tRet.external.pipe? l.ports.sink by simp [KernelData.pipe?, eq4]).trans
            (out.afterSink.trans (by simp [KernelData.pipe?, eq3, eq2, eq1]))
        have hViewAll : Memory.space outF.store = Memory.space m := by
          simp [Memory.space, storeF, hSpAll]
        exact (stdioInv_of_fgetsKept p stdio (storeF ▸ hFbkAll) hDstB.1 hViewAll
          (by simpa [hStoreEq] using stdio4.pipes) hSinkEq (hStoreEq ▸ stdio4.staticIn)
          (by simpa [hStoreEq] using stdio4.input)).2
      have hWinOut : PipeInputWindow l { l.initial with external := outF.store } rem :=
        pipeInputWindow_of_ext hStoreEq hWinFail
      obtain ⟨consumed, hRes⟩ := Guide.PipeReadResult.nullAfterPrefix (phase := phase) (p := Fgets.dest c)
        (before := { l.initial with external := c.mem }) (after := { l.initial with external := outF.store })
        (pipeInputWindow_of_ext rfl gw.entryWindow) hSplit hWinOut nullF
      have hPopU := Fgets.hardwareReturn outU [] (child.ret ▸ abiU.1)

      obtain ⟨_,_,_,stepsR,lastR⟩ := runRead.under rfl (Uflow.frames (Fgets.frames []))
      obtain ⟨_,_,_,stepsU,lastU⟩ := runU.under rfl (Fgets.frames [])
      obtain ⟨_,_,_,stepsF,lastF⟩ := runF
      exact .failed ((((stepsR.trans (.succ (lastR.trans hPopRead) (.zero _))).trans stepsU).trans
        (.succ (lastU.trans hPopU) (.zero _))).trans stepsF) lastF
        ⟨abiF,hDfAll,⟨_,hRes⟩,hStoreEq ▸ p4,by simpa [hStoreEq] using stdio4,hStoreEq ▸ task4,hSpentEq,
          hStoreEq ▸ sent4,storeF ▸ hFbkAll, by rw [storeF]; exact hSpAll,by rw [storeF]; exact hFsAll⟩
  · have er := hPipe1.symm.trans (p1.stdinEof (by simpa [field] using live)).1
    obtain ⟨rfl,rfl⟩ := empty er
    cases er
    have hEmpty : phase.remaining l = [] := hSplit
    have rc : word wT 0 = 0xffffffff := by rw [afterT.result,child.file,Toread.eofBit,ite_eq_right live]
    obtain ⟨outU,runU,abiU,valU,storeU⟩ := Uflow.stickyReturn wT mT afterT.saved rc
      (afterT.frame.readable (hUflowRoom.read 8 (by decide))) (afterT.frame.readable hInnerRet.1)
      afterT.savedRbx afterT.returnWord hInnerRet.2
    have dfU : outU.values[22] = inner.args[22] :=
      (Musl.Stdio.Direction.within (f := "__uflow") (b := 1) (by decide)
        (by rw [Thread.enter_of_func Uflow.lookup___uflow]; rfl) runU).trans dfT
    obtain ⟨p2, stdio2, task2, fbk2, _, sent2, win2, _, _, _, sp2, fs2⟩ :=
      afterToread_state (phase := phase) g p1 stdio1 task1 sent1 child.sp child.file hUflowRoom
        (lost := []) (suffix := []) (by simp [hEmpty]) hPipe1 afterT
    have hFbkAll : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outU.store :=
      storeU ▸ fbk1.trans fbk2
    have hSpAll : outU.store.currentSpace? = m.currentSpace? :=
      (congrArg KernelData.currentSpace? storeU).trans (sp2.trans sp1)
    have hFsAll : outU.store.fileSystem = m.fileSystem :=
      (congrArg KernelData.fileSystem storeU).trans (fs2.trans fs1)
    have hViewU : Memory.space outU.store = Memory.space inner.mem := by
      have h1 : outU.store.currentSpace? = inner.mem.currentSpace? :=
        (congrArg KernelData.currentSpace? storeU).trans sp2
      simp [Memory.space, h1]
    obtain ⟨frameU, regsU, posU, _⟩ := child.restore hFrame abiU hViewU (saved hFbkAll)
    obtain ⟨outF, runF, abiF, nullF, storeF⟩ := fgetsNullAt frameU regsU posU (by decide) valU
      ((storeU ▸ stdio2.staticIn).readable.sub (Nat.le_refl _) (by decide)) (fun h => (Nat.lt_irrefl 0 h).elim)
    have hDfF : outF.values[22] = outU.values[22] :=
      Musl.Stdio.Direction.within (f := "fgets") (b := 29) (by decide)
        (by rw [Thread.enter_of_func Fgets.lookup]; rfl) runF
    have hDfAll : outF.values[22] = v[22] :=
      hDfF.trans (dfU.trans (hDfInner))
    have hStoreEq : outF.store = mT := storeF.trans storeU
    have hSpentEq : Loop.pipeSpent l outF.store = Loop.pipeSpent l m := by
      have hSinkEq : outF.store.pipe? l.ports.sink = m.pipe? l.ports.sink := by
        rw [hStoreEq]; obtain ⟨_, eq1⟩ := kPush10.eq; obtain ⟨_, eq2⟩ := afterT.frame.eq
        simp [KernelData.pipe?, eq2, eq1]
      have hViewAll : Memory.space outF.store = Memory.space m := by simp [Memory.space, storeF, hSpAll]
      exact (stdioInv_of_fgetsKept p stdio (storeF ▸ hFbkAll) hDstB.1 hViewAll
        (by simpa [hStoreEq] using stdio2.pipes) hSinkEq (hStoreEq ▸ stdio2.staticIn)
        (by simpa [hStoreEq] using stdio2.input)).2
    have hWinOut : ChatInputAt l { l.initial with external := outF.store } phase := by
      unfold ChatInputAt; rw [hEmpty]; simpa only [hStoreEq] using win2
    obtain ⟨consumed, hRes⟩ := Guide.PipeReadResult.nullAtVisit (phase := phase) (p := Fgets.dest c)
      (before := { l.initial with external := c.mem }) (after := { l.initial with external := outF.store })
      (pipeInputWindow_of_ext rfl gw.entryWindow) hWinOut nullF

    have pop := Fgets.hardwareReturn outU [] (child.ret ▸ abiU.1)
    obtain ⟨_,_,_,stepsU,lastU⟩ := runU.under rfl (Fgets.frames [])
    obtain ⟨_,_,_,stepsF,lastF⟩ := runF
    exact .pure (.failed ((((pathCall.trans pathT).trans stepsU).trans (.succ (lastU.trans pop) (.zero _))).trans stepsF) lastF
      ⟨abiF,hDfAll,⟨_,hRes⟩,hStoreEq ▸ p2,by simpa [hStoreEq] using stdio2,hStoreEq ▸ task2,hSpentEq,
        hStoreEq ▸ sent2,storeF ▸ hFbkAll,by rw [storeF]; exact hSpAll,by rw [storeF]; exact hFsAll⟩)

end ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill

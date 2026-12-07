import ProvableZdr.Llama2c.ChatLoop.ChatPersistent
import ProvableZdr.Llama2c.ChatLoop.HeapVisitFacts
import ProvableZdr.Llama2c.ChatLoop.Public.ChatBackReturn
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry
import ProvableZdr.Llama2c.Main.Argv.Stack
import ProvableZdr.Llama2c.CallLegs.RowFrame
import ProvableZdr.Llama2c.Game.Reentry
import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Launch.HeapImage

/-! Terminal `RowReturn` wiring at chat's normal RET successor (`.chatBack`).

    Given the pre-free `ChatPersistent` and `PipeStdioInv` carried through
    `Public.Normal.mainFrame`, the tail `free(tokens)` `HeapPost`, the returned
    `Public.MainFrame`, and the post-RET running VM state, this module
    discharges 10 of the 14 `RowReturn` fields:
    - `atBack`, `popped`, `extra` (via `Public.atChatBackOfReturn` and
      `MainFrame.rowExtra`);
    - `charge`, `files` (`Concrete.StdioInv`), `reentry`, `saved`, `shutdown`,
      `tid`, and `auxv`.

    Only the four trace-indexed walk fields (`heap`, `receipts`, `budget`,
    `kernel`) remain as named inputs. -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Musl.Stdio Public

/-! ### Helper lemmas for static data pages, pipe frames, and saved stack words -/

private theorem mappingAt?_same_page_tr (sp : AddressSpace) {a b : Nat}
    (h : a / BackingStore.pageSize = b / BackingStore.pageSize) :
    sp.mappingAt? a = sp.mappingAt? b := by
  simp only [AddressSpace.mappingAt?, h]

private theorem dataPages_readable {c o J depth request}
    (hp : HeapPost c o J depth request) (hTp : c.tp = 0x418078)
    {p : Ptr} {n : Nat} (hLo : 0x417000 ≤ p.toNat) (hHi : p.toNat + n ≤ 0x419000) :
    Readable o.store p n := by
  have hCtxR := hp.inv.2.1.ctxRW.1
  have hErrR : Readable o.store (errnoAddr 0x418078) 4 := hTp ▸ hp.errno.2.2.1
  have hLim : (0x419000 : Nat) ≤ Memory.userLimit := by decide
  refine ⟨by omega, fun i hi => ?_⟩
  by_cases hPg : (p.toNat + i) / 4096 = 0x417
  · have h0 := hCtxR.2 0 (by unfold ctxSize; decide)
    have hEq := mappingAt?_same_page_tr (Memory.space o.store)
      (a := ctxAddr.toNat + 0) (b := p.toNat + i)
      (by change ctxAddr.toNat / 4096 = (p.toNat + i) / 4096; rw [hPg]; unfold ctxAddr; decide)
    rwa [← hEq]
  · have hPg8 : (p.toNat + i) / 4096 = 0x418 := by omega
    have h0 := hErrR.2 0 (by decide)
    have hEq := mappingAt?_same_page_tr (Memory.space o.store)
      (a := (errnoAddr 0x418078).toNat + 0) (b := p.toNat + i)
      (by change (errnoAddr 0x418078).toNat / 4096 = (p.toNat + i) / 4096; rw [hPg8]; unfold errnoAddr; decide)
    rwa [← hEq]

private theorem dataPages_writable {c o J depth request}
    (hp : HeapPost c o J depth request) (hTp : c.tp = 0x418078)
    {p : Ptr} {n : Nat} (hLo : 0x417000 ≤ p.toNat) (hHi : p.toNat + n ≤ 0x419000) :
    Writable Img.code o.store p n := by
  have hCtxW := hp.inv.2.1.ctxRW.2
  have hErrW : Writable c.E.code o.store (errnoAddr 0x418078) 4 := hTp ▸ hp.errno.2.2.2
  have hLim : (0x419000 : Nat) ≤ Memory.userLimit := by decide
  refine ⟨by omega, fun i hi => ?_, fun a ha => ?_⟩
  · by_cases hPg : (p.toNat + i) / 4096 = 0x417
    · have h0 := hCtxW.2.1 0 (by unfold ctxSize; decide)
      have hEq := mappingAt?_same_page_tr (Memory.space o.store)
        (a := ctxAddr.toNat + 0) (b := p.toNat + i)
        (by change ctxAddr.toNat / 4096 = (p.toNat + i) / 4096; rw [hPg]; unfold ctxAddr; decide)
      rwa [← hEq]
    · have hPg8 : (p.toNat + i) / 4096 = 0x418 := by omega
      have h0 := hErrW.2.1 0 (by decide)
      have hEq := mappingAt?_same_page_tr (Memory.space o.store)
        (a := (errnoAddr 0x418078).toNat + 0) (b := p.toNat + i)
        (by change (errnoAddr 0x418078).toNat / 4096 = (p.toNat + i) / 4096; rw [hPg8]; unfold errnoAddr; decide)
      rwa [← hEq]
  · have hCodeEnd : a.1.toNat < 0x412056 := Main.Argv.codeEnd ha
    exact hp.inj.apart (by omega) (by omega) (.inl (by dsimp only; omega))

private theorem staticFileRep_afterFree {c o J depth request} {p : Ptr} {kind : Musl.Stdio.FileKind}
    (hp : HeapPost c o J depth request) (hTp : c.tp = 0x418078)
    (rep : FileRep c.call.mem p kind)
    (hMem : (p, Musl.Stdio.fileBytes) ∈ c.keep)
    (hFLo : 0x417000 ≤ p.toNat) (hFHi : p.toNat + Musl.Stdio.fileBytes ≤ 0x419000)
    (hBLo : 0x417000 ≤ (kind.buffer p).toNat) (hBHi : (kind.buffer p).toNat + kind.capacity ≤ 0x419000) :
    FileRep o.store p kind :=
  rep.words
    (dataPages_readable hp hTp hFLo hFHi)
    (dataPages_writable hp hTp hFLo hFHi)
    (dataPages_readable hp hTp hBLo hBHi)
    (dataPages_writable hp hTp hBLo hBHi)
    (fun _ _ member => FileHeap.fieldKept hp.keep hMem (repWordsFit _ member).2)

private theorem pipeFrame_afterKernelKept {l : Launch} {m m' : KernelData}
    (old : PipeFrame l { l.initial with external := m })
    (hk : KernelKept m m') :
    PipeFrame l { l.initial with external := m' } := by
  obtain ⟨t, task, ph, k, _, hfound, hExp, hEq, _, _⟩ := hk
  have sameAfterPh : PipeFrame l { l.initial with external := m.setTask t { task with phase := ph } } := by
    have descEq (fd : DescriptorNumber) :
        LinuxUserPrelude.descriptorFile? { l.initial with external := m.setTask t { task with phase := ph } } l.tid fd =
        LinuxUserPrelude.descriptorFile? { l.initial with external := m } l.tid fd := by
      unfold LinuxUserPrelude.descriptorFile?
      by_cases h : l.tid = t
      · subst h; simp only [task?_setTask, hfound, ↓reduceIte]; rfl
      · simp only [task?_setTask, Ne.symm h, ↓reduceIte]; rfl
    have idEq (fd : DescriptorNumber) :
        descriptionId? { l.initial with external := m.setTask t { task with phase := ph } } l.tid fd =
        descriptionId? { l.initial with external := m } l.tid fd := by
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
  have hTasks : m'.tasks = k.tasks := by have := congrArg KernelData.tasks hEq; exact this
  have hFts : m'.fileTables = k.fileTables := by have := congrArg KernelData.fileTables hEq; exact this
  have hOf : m'.openFiles = k.openFiles := by have := congrArg KernelData.openFiles hEq; exact this
  have hPipes : m'.pipes = k.pipes := by have := congrArg KernelData.pipes hEq; exact this
  have descK (fd : DescriptorNumber) :
      LinuxUserPrelude.descriptorFile? { l.initial with external := m' } l.tid fd =
      LinuxUserPrelude.descriptorFile? { l.initial with external := k } l.tid fd := by
    simp only [LinuxUserPrelude.descriptorFile?, KernelData.task?, KernelData.fileTable?, hTasks, hFts, hOf]
  have idK (fd : DescriptorNumber) :
      descriptionId? { l.initial with external := m' } l.tid fd =
      descriptionId? { l.initial with external := k } l.tid fd := by
    simp only [descriptionId?, KernelData.task?, KernelData.fileTable?, hTasks, hFts]
  exact ⟨(descK 0).trans atK.stdin, (descK 1).trans atK.stdout, (descK 2).trans atK.stderr,
    fun fd h => (idK fd).trans (atK.identities fd h),
    by simpa only [KernelData.pipe?, hPipes] using atK.source,
    by simpa only [KernelData.pipeHasWriter, hOf] using atK.closed,
    by simpa only [KernelData.pipe?, hPipes] using atK.sink,
    by simpa only [KernelData.pipeHasReader, KernelData.pipe?, hOf, hPipes] using atK.reader⟩

private theorem pipeFrame_of_external_eq {l : Launch} {s1 s2 : KernelState}
    (h : PipeFrame l s1) (hExt : s2.external = s1.external) : PipeFrame l s2 := by
  have descEq (fd : DescriptorNumber) :
      LinuxUserPrelude.descriptorFile? s2 l.tid fd = LinuxUserPrelude.descriptorFile? s1 l.tid fd := by
    unfold LinuxUserPrelude.descriptorFile?; rw [hExt]
  have idEq (fd : DescriptorNumber) :
      descriptionId? s2 l.tid fd = descriptionId? s1 l.tid fd := by
    unfold descriptionId?; rw [hExt]
  exact ⟨(descEq 0).trans h.stdin, (descEq 1).trans h.stdout, (descEq 2).trans h.stderr,
    fun fd hf => (idEq fd).trans (h.identities fd hf),
    by simpa only [hExt] using h.source,
    by simpa only [hExt] using h.closed,
    by simpa only [hExt] using h.sink,
    by simpa only [hExt] using h.reader⟩

private theorem window_read_saved {m : KernelData} {base : Ptr}
    (win : Llama2c.Calls.Window m (base + 968) 32712 56) {off : Nat}
    (hLo : 920 ≤ off) (hHi : off + 8 ≤ 976) :
    Readable m (base + BitVec.ofNat 64 off) 8 := by
  have hLow := win.low
  have hHiW := win.high
  have hSubNat : ((base + 968) - BitVec.ofNat 64 32712).toNat = (base + 968).toNat - 32712 :=
    win.at_ (Nat.le_refl 32712)
  have hBaseEq : base + BitVec.ofNat 64 off =
      ((base + 968) - BitVec.ofNat 64 32712) + BitVec.ofNat 64 (32712 - 968 + off) := by
    have h968 : (968 : BitVec 64) = BitVec.ofNat 64 968 := rfl
    rw [h968]; bv_omega
  have hFit : ((base + 968) - BitVec.ofNat 64 32712).toNat + (32712 + 56) ≤ Memory.userLimit := by
    rw [hSubNat]; omega
  have hAdd := toNat_add_ofNat hFit (show 32712 - 968 + off < 32712 + 56 by omega)
  have hRdNat : (base + BitVec.ofNat 64 off).toNat = (base + 968).toNat - 32712 + (32712 - 968 + off) := by
    rw [hBaseEq, hAdd, hSubNat]
  exact win.read.sub (by rw [hRdNat, hSubNat]; omega) (by rw [hRdNat, hSubNat]; omega)

private theorem savedWord_bound {m : KernelData} {base : Ptr}
    (win : Llama2c.Calls.Window m (base + 968) 32712 56)
    (hTop : (base + 968).toNat + 56 ≤ AddressSpace.userAddressLimit)
    {off : Nat} (hLo : 920 ≤ off) (hHi : off + 8 ≤ 976) :
    (base + BitVec.ofNat 64 off).toNat + 8 ≤ AddressSpace.userAddressLimit := by
  have hLow := win.low
  have hHiW := win.high
  have hSubNat : ((base + 968) - BitVec.ofNat 64 32712).toNat = (base + 968).toNat - 32712 :=
    win.at_ (Nat.le_refl 32712)
  have hEq : base + BitVec.ofNat 64 off =
      ((base + 968) - BitVec.ofNat 64 32712) + BitVec.ofNat 64 (32712 - 968 + off) := by
    have h968 : (968 : BitVec 64) = BitVec.ofNat 64 968 := rfl
    rw [h968]; bv_omega
  rw [hEq]
  have hFit : ((base + 968) - BitVec.ofNat 64 32712).toNat + (32712 + 56) ≤ Memory.userLimit := by
    rw [hSubNat]; omega
  have hAdd := toNat_add_ofNat hFit (show 32712 - 968 + off < 32712 + 56 by omega)
  rw [hAdd, hSubNat]; omega

private theorem memLoad_of_bytesKept_range {m m' : KernelData} {A : List Range}
    (hKept : BytesKept m m' A) {base : Ptr} {len off bits : Nat}
    (hMem : (base, len) ∈ A) (hFit : off + bits / 8 ≤ len) :
    memLoad m' (base + BitVec.ofNat 64 off) bits = memLoad m (base + BitVec.ofNat 64 off) bits := by
  apply memLoad_congr; intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hKept (base, len) hMem (off + i) (by omega)

/-! ### Remaining pure walk-trace inputs and full `RowReturn` assembly -/

/-- The four trace-indexed walk fields of `RowReturn` that cannot be derived
    locally from chat's native contract and its post-RET machine state. All other ten `RowReturn` fields (`atBack`, `popped`, `charge`,
    `files`, `reentry`, `saved`, `shutdown`, `tid`, `auxv`, `extra`) are
    discharged in `chatNormalRowReturn` below. -/
structure ChatNormalReturnRest (l : Launch) (ds finish : List Decision)
    (H : HeapState) : Prop where
  heap : HeapAt l finish H
  receipts : WalkReceipts l finish ds finish
  budget : BudgetAt l .chatBack H
  kernel : KernelFacts l (atPrefix l finish)

/-- Discharge all ten non-walk-trace fields of `RowReturn` at chat's normal RET
    successor (`.chatBack`), producing `RowReturn l .chat (atPrefix l ds) ds finish J`
    from `ChatNormalReturnRest` (the four walk-trace fields). -/
theorem chatNormalRowReturn {l ds finish H0 exit fault out rs c prior freed J t sorted y suffix}
    (cut : CutState l .chat ds H0)
    (post : Public.Normal (chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault) out rs)
    (hp : HeapPost ⟨c, heapEnv l, prior, 0x418078, chatFinalKeep (atPrefix l ds)⟩ out freed freeScratch none)
    (frame : Public.MainFrame (heapEnv l) l.ports.model 0x418078 J out t sorted)
    (pC : ChatPersistent l (atPrefix l ds) c.mem)
    (stdioC : PipeStdioInv l (FileHeap.owns prior) [] { l.initial with external := c.mem })
    (hInvC : HeapInv (heapEnv l) c.mem prior)
    (hRspC : c.rsp = (chatCaller (atPrefix l ds)).rsp)
    (back : ThreadRel Img.instrs 0 (Main.LegPlans.Site.chat.back out []) (atPrefix l finish))
    (ha : Agrees Img.instrs.lifting y)
    (hr : Running y l.tid (Main.LegPlans.Site.chat.back out []))
    (ex : (Ladder.trace Spec.P l.initial finish).ending = .exhausted)
    (atY : atPrefix l finish = y.machine)
    (hFinishEq : finish = ds ++ suffix)
    (safe : Spec.Llama2c.Safe l.initial (atPrefix l finish) l.tid l.ports)
    (rest : ChatNormalReturnRest l ds finish J) :
    RowReturn l .chat (atPrefix l ds) ds finish J := by
  have hExt : (atPrefix l finish).external = out.store := back.store.symm
  obtain ⟨atBack, popped⟩ := Public.atChatBackOfReturn back post.returned ex
    (atY ▸ hr.current) (atY ▸ hr.user) safe
  -- 1. `charge : CutCharge l (atPrefix l finish)`
  have hCharge : CutCharge l (atPrefix l finish) := by
    have hB : Loop.pipeSpent l out.store ≤ Spec.Llama2c.outMax := post.bounded
    unfold CutCharge stdoutPending stderrPending filePending Spec.Llama2c.pipeBytes
    rw [hExt]
    exact hB
  -- Helper: every range in `FileHeap.staticRanges` is in `chatFinalKeep (atPrefix l ds)`
  have hStaticInKeep {r : Range} (hrS : r ∈ FileHeap.staticRanges) :
      r ∈ chatFinalKeep (atPrefix l ds) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hrS))
  have hKeepLoad {a : Ptr} {len off bits : Nat}
      (hMem : (a, len) ∈ chatFinalKeep (atPrefix l ds)) (hFit : off + bits / 8 ≤ len) :
      memLoad out.store (a + BitVec.ofNat 64 off) bits = memLoad c.mem (a + BitVec.ofNat 64 off) bits :=
    memLoad_of_bytesKept_range hp.keep hMem hFit
  have hKeepLoad0 {a : Ptr} {bits : Nat}
      (hMem : (a, bits / 8) ∈ chatFinalKeep (atPrefix l ds)) :
      memLoad out.store a bits = memLoad c.mem a bits := by
    have h := hKeepLoad (a := a) (len := bits / 8) (off := 0) (bits := bits) hMem (by omega)
    have hZ : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
    rwa [hZ] at h
  have hKeepRead {a : Ptr} {n : Nat} (hn : 1 ≤ n)
      (hMem : (a, n) ∈ chatFinalKeep (atPrefix l ds)) :
      Readable out.store a n := by
    have h := (hp.keepAfterAtLeastOne (a, n) hMem).2
    simpa only [Nat.max_eq_right hn] using h
  -- 2. `files : Concrete.StdioInv l (atPrefix l finish) J`
  have hNoFilesOut : memLoad out.store 0x4177c0 64 = 0 :=
    (hKeepLoad0 (a := 0x4177c0) (bits := 64)
      (hStaticInKeep (by simp [FileHeap.staticRanges]))).trans stdioC.links
  have hFiles : Concrete.StdioInv l (atPrefix l finish) J := by
    have hInRep : FileRep out.store stdin .stdin :=
      staticFileRep_afterFree hp rfl stdioC.staticIn
        (hStaticInKeep (by simp [FileHeap.staticRanges]))
        (by decide) (by decide)
        (by unfold FileKind.buffer; decide) (by unfold FileKind.buffer FileKind.capacity; decide)
    have hOutRep : FileRep out.store stdout .stdout :=
      staticFileRep_afterFree hp rfl stdioC.staticOut
        (hStaticInKeep (by simp [FileHeap.staticRanges]))
        (by decide) (by decide)
        (by unfold FileKind.buffer; decide) (by unfold FileKind.buffer FileKind.capacity; decide)
    have hErrRep : FileRep out.store stderr .stderr :=
      staticFileRep_afterFree hp rfl stdioC.staticErr
        (hStaticInKeep (by simp [FileHeap.staticRanges]))
        (by decide) (by decide)
        (by unfold FileKind.buffer; decide) (by unfold FileKind.buffer FileKind.capacity; decide)
    have hRefs : ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
        (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (BitVec 64 × BitVec 64)),
        Readable out.store pair.1 8 ∧ memLoad out.store pair.1 64 = pair.2 := by
      intro pair hpair
      have old := stdioC.references pair hpair
      have hBlkMem : (0x416fc0, 24) ∈ chatFinalKeep (atPrefix l ds) :=
        hStaticInKeep (by simp [FileHeap.staticRanges])
      have hBlkRd : Readable out.store 0x416fc0 24 := hKeepRead (by decide) hBlkMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨hBlkRd.sub (by decide) (by decide), ?_⟩
        exact (hKeepLoad (a := 0x416fc0) (len := 24) (off := 8) (bits := 64) hBlkMem (by decide)).trans old.2
      · have hm : (0x417108, 8) ∈ chatFinalKeep (atPrefix l ds) :=
          hStaticInKeep (by simp [FileHeap.staticRanges])
        exact ⟨hKeepRead (by decide) hm, (hKeepLoad0 (bits := 64) hm).trans old.2⟩
      · refine ⟨hBlkRd.sub (by decide) (by decide), ?_⟩
        exact (hKeepLoad (a := 0x416fc0) (len := 24) (off := 16) (bits := 64) hBlkMem (by decide)).trans old.2
      · have hm : (0x417208, 8) ∈ chatFinalKeep (atPrefix l ds) :=
          hStaticInKeep (by simp [FileHeap.staticRanges])
        exact ⟨hKeepRead (by decide) hm, (hKeepLoad0 (bits := 64) hm).trans old.2⟩
      · refine ⟨hBlkRd.sub (by decide) (by decide), ?_⟩
        have hEq := hKeepLoad (a := 0x416fc0) (len := 24) (off := 0) (bits := 64) hBlkMem (by decide)
        have hZ : (0x416fc0 : Ptr) + BitVec.ofNat 64 0 = 0x416fc0 := BitVec.add_zero _
        rw [hZ] at hEq
        exact hEq.trans old.2
      · have hm : (0x417008, 8) ∈ chatFinalKeep (atPrefix l ds) :=
          hStaticInKeep (by simp [FileHeap.staticRanges])
        exact ⟨hKeepRead (by decide) hm, (hKeepLoad0 (bits := 64) hm).trans old.2⟩
    have hInput : ∃ consumed ≤ (Spec.Llama2c.stdin l.sys l.user).length,
        Spec.Llama2c.pipeBytes (atPrefix l finish) l.ports.source =
          (Spec.Llama2c.stdin l.sys l.user).drop consumed := by
      obtain ⟨used, buffered, _, hSuff⟩ := post.remaining
      have hSuff' : buffered ++ Spec.Llama2c.pipeBytes { l.initial with external := out.store } l.ports.source =
          (Spec.Llama2c.stdin l.sys l.user).drop used := hSuff
      have hDrop : Spec.Llama2c.pipeBytes { l.initial with external := out.store } l.ports.source =
          (Spec.Llama2c.stdin l.sys l.user).drop (used + buffered.length) := by
        have h := congrArg (List.drop buffered.length) hSuff'
        rw [List.drop_left, List.drop_drop] at h
        exact h
      have hPipeEq : Spec.Llama2c.pipeBytes (atPrefix l finish) l.ports.source =
          Spec.Llama2c.pipeBytes { l.initial with external := out.store } l.ports.source := by
        unfold Spec.Llama2c.pipeBytes; rw [hExt]
      refine ⟨min (used + buffered.length) (Spec.Llama2c.stdin l.sys l.user).length,
        Nat.min_le_right _ _, ?_⟩
      rw [hPipeEq, hDrop]
      by_cases hLe : used + buffered.length ≤ (Spec.Llama2c.stdin l.sys l.user).length
      · rw [Nat.min_eq_left hLe]
      · rw [Nat.min_eq_right (Nat.le_of_not_le hLe),
          List.drop_eq_nil_of_le (Nat.le_of_not_le hLe),
          List.drop_eq_nil_of_le (Nat.le_refl _)]
    have hEof : (field (atPrefix l finish).external stdin 0 32 &&& 16) ≠ 0 →
        Spec.Llama2c.pipeBytes (atPrefix l finish) l.ports.source = [] ∧
          field (atPrefix l finish).external stdin 8 64 = field (atPrefix l finish).external stdin 16 64 := by
      intro hFlag
      have hInMem : (stdin, Musl.Stdio.fileBytes) ∈ chatFinalKeep (atPrefix l ds) :=
        hStaticInKeep (by simp [FileHeap.staticRanges])
      have hF0 : field out.store stdin 0 32 = field c.mem stdin 0 32 :=
        hKeepLoad hInMem (by decide)
      have hF8 : field out.store stdin 8 64 = field c.mem stdin 8 64 :=
        hKeepLoad hInMem (by decide)
      have hF16 : field out.store stdin 16 64 = field c.mem stdin 16 64 :=
        hKeepLoad hInMem (by decide)
      have hPipesEq : out.store.pipes = c.mem.pipes := KernelKept.pipes hp.frame.kernel
      rw [hExt] at hFlag ⊢
      rw [hF0] at hFlag
      obtain ⟨hEmp, hCurEq⟩ := pC.stdinEof hFlag
      refine ⟨?_, by rw [hF8, hF16]; exact hCurEq⟩
      have hSrc : Spec.Llama2c.pipeBytes (atPrefix l finish) l.ports.source =
          Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.source := by
        unfold Spec.Llama2c.pipeBytes KernelData.pipe?; rw [hExt, hPipesEq]
      rw [hSrc]; exact hEmp
    have hEndpoints : PipeFrame l (atPrefix l finish) :=
      pipeFrame_of_external_eq (pipeFrame_afterKernelKept stdioC.pipes hp.frame.kernel) hExt
    have hMThreads : (0x417361, 1) ∈ chatFinalKeep (atPrefix l ds) :=
      hStaticInKeep (by simp [FileHeap.staticRanges])
    have hMLocks : (0x417363, 1) ∈ chatFinalKeep (atPrefix l ds) :=
      hStaticInKeep (by simp [FileHeap.staticRanges])
    have hMListLock : (0x4177b8, 4) ∈ chatFinalKeep (atPrefix l ds) :=
      hStaticInKeep (by simp [FileHeap.staticRanges])
    have hMListHead : (0x4177c0, 8) ∈ chatFinalKeep (atPrefix l ds) :=
      hStaticInKeep (by simp [FileHeap.staticRanges])
    have hScrFloor : 0x416fe0 ≤
        (scratchBase ⟨c, heapEnv l, prior, 0x418078, chatFinalKeep (atPrefix l ds)⟩ freeScratch).toNat := by
      have hSbEq : scratchBase ⟨c, heapEnv l, prior, 0x418078, chatFinalKeep (atPrefix l ds)⟩ freeScratch =
          (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3152 := by
        unfold scratchBase freeScratch
        change c.rsp - BitVec.ofNat 64 2176 = _
        rw [hRspC, chatCaller_rsp]; unfold mainBase; generalize reg (atPrefix l ds) .rsp = r; bv_omega
      have hLowW := pC.window.low
      have hSb := pC.layout.stackBase
      rw [hSbEq, pC.window.at_ (by decide : 3152 ≤ 32712)]
      omega
    have ⟨hRoOut, hGotOut⟩ := Concrete.imageAfterHeap hInvC hp hScrFloor pC.rodata pC.gotFdopen
    exact {
      staticIn := hExt ▸ hInRep
      staticOut := hExt ▸ hOutRep
      staticErr := hExt ▸ hErrRep
      references := hExt ▸ hRefs
      threads := hExt ▸ ⟨hKeepRead (by decide) hMThreads, (hKeepLoad0 (bits := 8) hMThreads).trans stdioC.noThreads.2⟩
      locks := hExt ▸ ⟨hKeepRead (by decide) hMLocks, (hKeepLoad0 (bits := 8) hMLocks).trans stdioC.needLocks.2⟩
      listLock := hExt ▸ ⟨hKeepRead (by decide) hMListLock, (hKeepLoad0 (bits := 32) hMListLock).trans stdioC.listLock.2⟩
      listHead := hExt ▸ ⟨hKeepRead (by decide) hMListHead, dataPages_writable hp rfl (by decide) (by decide)⟩
      files := ⟨[], hExt ▸ hNoFilesOut, .nil, .nil, by decide, by simp, by simp, by simp⟩
      input := hInput
      eof := hEof
      endpoints := hEndpoints
      budget := hCharge
      noFiles := hExt ▸ hNoFilesOut
      rodata := hExt ▸ hRoOut
      gotFdopen := hExt ▸ hGotOut
    }
  -- 3. `reentry : Reentry (atPrefix l finish)`
  have hReentry : Reentry (atPrefix l finish) :=
    atY ▸ Reentry.ofRunning Img.instrs rfl ha hr .chatBack (atY ▸ atBack.1.rip)
  -- 4. `saved : Saved l .chatBack finish`
  have hSaved : Saved l .chatBack finish := by
    obtain ⟨entered, tail0, hDsEq, hAtMain, _, hRspEq, hRetWord, hSavedWords⟩ := cut.saved
    let entryMain := atPrefix l entered
    let base : Ptr := reg entryMain .rsp - 968
    have hBaseEq : mainBase (atPrefix l ds) = base := hRspEq
    have hRetSp : word out.values 4 = base := by
      have h0 : word out.values 4 = mainBase (atPrefix l ds) := by
        have h1 : word out.values 4 = (chatCaller (atPrefix l ds)).rsp + 8 := post.returned.2.1
        rw [h1, chatCaller_rsp]; rfl
      exact h0.trans hBaseEq
    have hWinDs : Llama2c.Calls.Window (atPrefix l ds).external (base + 968) 32712 56 :=
      hBaseEq ▸ cut.extra.locals.heap.window
    have hWinOut : Llama2c.Calls.Window out.store (base + 968) 32712 56 :=
      hRetSp ▸ frame.window
    have hTopB : (base + 968).toNat + 56 ≤ AddressSpace.userAddressLimit :=
      hBaseEq ▸ cut.extra.locals.top
    have hTransportWord : ∀ {off val : Nat}, 920 ≤ off → off + 8 ≤ 976 → val < 2^64 →
        Word (atPrefix l ds) (base + BitVec.ofNat 64 off) 8 val →
        Word (atPrefix l finish) (base + BitVec.ofNat 64 off) 8 val := by
      intro off val hLo hHi hVal hW
      have hRdDs : Readable (atPrefix l ds).external (base + BitVec.ofNat 64 off) 8 :=
        window_read_saved hWinDs hLo hHi
      have hBnd : (base + BitVec.ofNat 64 off).toNat + 8 ≤ AddressSpace.userAddressLimit :=
        savedWord_bound hWinDs hTopB hLo hHi
      have hLoadDs : memLoad (atPrefix l ds).external (base + BitVec.ofNat 64 off) 64 =
          BitVec.ofNat 64 val :=
        Main.BuildTokenizerSampler.loadOfWord hRdDs (by decide) hBnd hW hVal
      have hLoadC : memLoad c.mem (base + BitVec.ofNat 64 off) 64 =
          memLoad (atPrefix l ds).external (base + BitVec.ofNat 64 off) 64 := by
        have hAdd : base + BitVec.ofNat 64 off = (mainBase (atPrefix l ds) + 920) + BitVec.ofNat 64 (off - 920) := by
          rw [hBaseEq]
          have h920 : (920 : BitVec 64) = BitVec.ofNat 64 920 := rfl
          rw [h920, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hLo]
        rw [hAdd]
        exact memLoad_of_bytesKept_range pC.mainSaved List.mem_cons_self (by omega)
      have hLoadOut : memLoad out.store (base + BitVec.ofNat 64 off) 64 =
          memLoad c.mem (base + BitVec.ofNat 64 off) 64 := by
        rw [← hBaseEq]
        exact hKeepLoad (chatFinalKeep_main (atPrefix l ds)) (by omega)
      have hLoadFin : memLoad (atPrefix l finish).external (base + BitVec.ofNat 64 off) 64 =
          BitVec.ofNat 64 val := by
        rw [hExt]; exact hLoadOut.trans (hLoadC.trans hLoadDs)
      have hRdFin : Readable (atPrefix l finish).external (base + BitVec.ofNat 64 off) 8 :=
        hExt ▸ window_read_saved hWinOut hLo hHi
      have hWFin := Main.BuildTokenizerSampler.wordOfLoad hRdFin (by decide) hBnd hLoadFin
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVal] using hWFin
    refine ⟨entered, tail0 ++ suffix, ?_, hAtMain, trivial, ?_, ?_, ?_⟩
    · rw [hFinishEq, hDsEq, List.append_assoc]
    · change reg (atPrefix l finish) .rsp + BitVec.ofNat 64 0 = base
      rw [BitVec.add_zero, popped]
      exact hBaseEq
    · exact hTransportWord (off := 968) (by decide) (by decide) (by decide) hRetWord
    · intro save hsave
      have hBounds : 920 ≤ save.2 ∧ save.2 + 8 ≤ 976 := by
        simp only [savedRegisters, List.mem_cons, List.not_mem_nil, or_false] at hsave
        rcases hsave with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      exact hTransportWord hBounds.1 hBounds.2 (reg entryMain save.1).isLt (hSavedWords save hsave)
  -- 5. `shutdown : ExitReads (atPrefix l finish).external`
  have hExitMem {r : Range} (hrE : r ∈ chatExitRanges) : r ∈ chatFinalKeep (atPrefix l ds) :=
    chatFinalKeep_exit (atPrefix l ds) r hrE
  have hShutdown : ExitReads (atPrefix l finish).external := by
    have hOld := pC.exitReads
    have mFini : (0x416fa8, 8) ∈ chatFinalKeep (atPrefix l ds) := hExitMem (by simp [chatExitRanges])
    have mWeak : (0x416fe0, 8) ∈ chatFinalKeep (atPrefix l ds) := hExitMem (by simp [chatExitRanges])
    have mLock : (0x417328, 4) ∈ chatFinalKeep (atPrefix l ds) := hExitMem (by simp [chatExitRanges])
    have mTid : (0x4180a8, 4) ∈ chatFinalKeep (atPrefix l ds) := hExitMem (by simp [chatExitRanges])
    have mFlag : (0x417320, 1) ∈ chatFinalKeep (atPrefix l ds) := hExitMem (by simp [chatExitRanges])
    rw [hExt]
    exact {
      fini := ⟨hKeepRead (by decide) mFini, (hKeepLoad0 (bits := 64) mFini).trans hOld.fini.2⟩
      weak := ⟨hKeepRead (by decide) mWeak, (hKeepLoad0 (bits := 64) mWeak).trans hOld.weak.2⟩
      lock := ⟨hKeepRead (by decide) mLock, (hKeepLoad0 (bits := 32) mLock).trans hOld.lock.2⟩
      tid := hKeepRead (by decide) mTid
      flag := hKeepRead (by decide) mFlag
    }
  -- 6. `tid : memLoad (atPrefix l finish).external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val`
  have hTid : memLoad (atPrefix l finish).external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := by
    rw [hExt]
    exact (hKeepLoad0 (bits := 32) (hExitMem (by simp [chatExitRanges]))).trans pC.tidWord
  -- 7. `auxv` (vacuous since `frame.owns 9` + `frame.classifier` gives a live allocation in `J`)
  have hAuxv : J.ctx.initDone = 0 →
      Readable (atPrefix l finish).external 0x417368 8 ∧
        Auxv (atPrefix l finish) J (memLoad (atPrefix l finish).external 0x417368 64) := by
    intro hZero
    exfalso
    rcases frame.owns 9 (by decide) with hZ | ⟨n, hAlloc⟩
    · exact frame.classifier hZ
    · exact initDone_ne_zero_of_alloc rest.heap.inv hAlloc hZero
  exact {
    atBack := atBack
    popped := popped
    charge := hCharge
    heap := rest.heap
    receipts := rest.receipts
    budget := rest.budget
    files := hFiles
    kernel := rest.kernel
    reentry := hReentry
    saved := hSaved
    shutdown := hShutdown
    tid := hTid
    auxv := hAuxv
    extra := frame.rowExtra back
  }

end ProvableZdr.Llama2c.ChatLoop

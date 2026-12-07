import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Basic.PageZero
import ProvableZdr.Llama2c.ReadCheckpoint.MappedResult
import ProvableZdr.Llama2c.ReadCheckpoint.MappedHeap
import ProvableZdr.Llama2c.ReadCheckpoint.MappedInvariant
import ProvableZdr.Llama2c.ReadCheckpoint.PageIndices
import ProvableZdr.Llama2c.ReadCheckpoint.SlotGeometry
import LinuxUserProofs.VM.LoadStack

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Mman ProvableZdr.Llama2c.Basic
open ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile ProvableZdr.Llama2c.ReadCheckpoint.Mmap
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Mallocng

private theorem timerPost_kept {a : MmapFile.Activation} {rs : List (KernelState × Decision)}
    (out : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => MmapFile.timerFileSpec.post a { out with store := k } rs) := by
  rintro k file opened state deadline time hf ht hd
    ⟨t, s, d, value, k', cur, hrs, before, call, outc, ret, rax, errno, after, frame⟩
  exact ⟨t, s, d, value, k', cur, hrs, before, call, outc, ret, rax,
    fun h => (memLoad_expiredKernel ..).trans (errno h),
    Musl.CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd,
    ⟨frame.toSurvives.expiredKernel file state deadline time, frame.direction, frame.nextPage, frame.cells⟩⟩

private theorem mmapPost_timers_aux {a : MmapFile.Activation} {o : Fdopen.Out}
    {rs : List (KernelState × Decision)} {k0 k : KernelData}
    (t : TimersExpired k0 k) (h0 : MmapFile.timerFileSpec.post a { o with store := k0 } rs) :
    MmapFile.timerFileSpec.post a { o with store := k } rs := by
  induction t with
  | refl => exact h0
  | @expire m0 m1 file opened state deadline time found target armed _ ih =>
    exact ih (timerPost_kept o m0 file opened state deadline time found target armed h0)

theorem checkpointMmapTimerPost {a : MmapFile.Activation} {o : Fdopen.Out}
    {rs : List (KernelState × Decision)} (post : mmapSpec.post a o rs) :
    MmapFile.timerFileSpec.post a o rs := by
  obtain ⟨nom, hNom, hExp, hEq⟩ := post
  rw [hEq]
  exact mmapPost_timers_aux hExp (by cases nom; exact hNom)

private theorem callsKept_fields {a b : KernelData} {tid : Tid} {writes : List Musl.Range}
    (h : Musl.CallsKeptApart a b tid id writes) :
    b.currentFileTable? = a.currentFileTable? ∧
    b.fileSystem = a.fileSystem ∧
    b.pipes = a.pipes ∧
    (∀ id f ino, a.openFiles.openFiles.get? id = some f → f.target = .file ino →
      b.openFiles.openFiles.get? id = some f) := by
  obtain ⟨⟨task, phase, k, found, times, back⟩, _⟩ := h
  let m := a.setTask tid { task with phase := phase }
  have hTabM : m.currentFileTable? = a.currentFileTable? := by
    unfold KernelData.currentFileTable? KernelData.currentTask? KernelData.fileTable?
    change (a.current.bind m.task?).bind (fun x => a.fileTables.get? x.fileTable) = _
    cases hc : a.current with
    | none => rfl
    | some u =>
      simp only [Option.bind_some]
      by_cases same : u = tid
      · subst same; simp [m, task?_setTask, found]
      · simp [m, task?_setTask, Ne.symm same]
  have hRest := timers_rest times
  have hTabK : k.currentFileTable? = m.currentFileTable? := (expiredSelection times).1
  have hFSK : k.fileSystem = m.fileSystem := (expiredFileFrame times).1
  have hPipesK : k.pipes = m.pipes := by
    have e := congrArg KernelData.pipes hRest; exact e
  rw [back]
  exact ⟨hTabK.trans hTabM, hFSK, hPipesK, fun id f ino hp ht => expiredRegular times hp ht⟩

private theorem mmapKernelFacts {a : MmapFile.Activation} {o : Fdopen.Out}
    {rs : List (KernelState × Decision)} (post : MmapFile.timerFileSpec.post a o rs) :
    o.store.currentFileTable? = a.caller.mem.currentFileTable? ∧
    o.store.fileSystem = a.caller.mem.fileSystem ∧
    o.store.pipes = a.caller.mem.pipes ∧
    (∀ fd ino, DescriptorIs a.caller.mem fd (.file ino) → DescriptorIs o.store fd (.file ino)) := by
  obtain ⟨tid, s, d, value, k', cur, _, before, _, effect, _, _, _, after_, _⟩ := post
  obtain ⟨task, sp, atTask, atSpace, src, choice, _, rfl, rfl⟩ := effect
  obtain ⟨bTab, bFS, bPipes, bOpen⟩ := callsKept_fields before
  obtain ⟨aTab, aFS, aPipes, aOpen⟩ := callsKept_fields after_
  have fields := chosen_fields src task.space choice
  have hMidTab : (chosenEffect s.external task.space src.file.file choice).kernel.currentFileTable? =
      s.external.currentFileTable? := by
    unfold KernelData.currentFileTable? KernelData.fileTable?
    rw [chosen_currentTask src task.space choice, fields.2.2.2.2.2.2.2.1]
  refine ⟨aTab.trans (hMidTab.trans bTab),
    aFS.trans (fields.2.2.2.2.2.2.1.trans bFS),
    aPipes.trans (fields.2.2.2.2.2.2.2.2.2.1.trans bPipes), ?_⟩
  intro fd ino ⟨tbl, entry, desc, sel, hit, openHit, target⟩
  refine ⟨tbl, entry, desc, (aTab.trans (hMidTab.trans bTab)).trans sel, hit, ?_, target⟩
  exact aOpen _ _ _ (fields.1.symm ▸ bOpen _ _ _ openHit target) target

/-- Preserve the checkpoint's null-page hole through the timer-aware wrapper. -/
theorem checkpointMmapZero {a : MmapFile.Activation} {o rs}
    (ready : MmapFile.ReadyWith a True) (post : MmapFile.timerFileSpec.post a o rs)
    (hole : PageZeroUnmapped a.caller.mem)
    (header : (Memory.space a.caller.mem).mappingAt? 0x400000 ≠ none) :
    PageZeroUnmapped o.store := by
  obtain ⟨_, s, _, _, _, cur, _, before, _, effect, _, _, _, after_, _⟩ := post
  obtain ⟨t, sp, task, sel, src, choice, file, _, rfl⟩ := effect
  have view := before.space (fun _ => rfl)
  have actual : Memory.space s.external = sp := by simp only [Memory.space, sel, Option.getD_some]
  have input := view.symm.trans actual
  have found : s.external.space? t.space = some sp := by
    simpa only [KernelData.currentSpace?, task, Option.bind_some] using sel
  apply PageZeroUnmapped.ofSpace _ (after_.space (fun _ => rfl))
  cases choice with
  | failed _ => exact hole.ofSpace view
  | failedAfterUnmap _ replaces => exact ((by decide : fileArgs.replaces ≠ true) replaces).elim
  | allocated addr =>
    obtain ⟨place, eqn⟩ := placementOfCandidate addr.property
    have fr := Space.mmapFileRO task found (ready.valid sp ((before.currentSpace cur).symm.trans sel))
      src.contents src.dense addr.val lengthWord 3
      (fun x _ mp pg hm hp => file ▸ ready.fresh x mp pg (input ▸ hm) hp)
    apply (hole.ofSpace view).afterCheckpoint (base := BitVec.ofNat 64 addr.val)
    · rw [actual]
      exact place
    · rw [view]
      exact header
    · unfold Mmap.outside
      rw [eqn]
      exact fr

private theorem mmapLayoutWith {a : MmapFile.Activation} {o : Fdopen.Out}
    {rs : List (KernelState × Decision)} {timer : Prop}
    (r : MmapFile.ReadyWith a timer) (post : MmapFile.timerFileSpec.post a o rs) :
    ∃ out, o.store.currentSpace? = some out ∧ Space.RegionsOk out ∧
      out.programBreak = (Memory.space a.caller.mem).programBreak ∧
      spaceDataPages out ≤ spaceDataPages (Memory.space a.caller.mem) := by
  obtain ⟨t, s, _, _, _, cur, _, before, _, effect, _, _, _, after_, _⟩ := post
  obtain ⟨task, sp, atTask, atSpace, src, choice, _, _, rfl⟩ := effect
  let dst := (chosenEffect s.external task.space src.file.file choice).kernel
  have sel := (before.currentSpace cur).symm.trans atSpace
  have view : Memory.space a.caller.mem = sp := by simp only [Memory.space, sel, Option.getD_some]
  have valid := r.valid sp sel
  have found : s.external.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, atTask, Option.bind_some] using atSpace
  have target : ∃ out, dst.space? task.space = some out ∧ Space.RegionsOk out ∧
      out.programBreak = sp.programBreak ∧ Space.Budget.wp out ≤ Space.Budget.wp sp := by
    cases choice with
    | failed _ => exact ⟨sp, found, valid, rfl, Nat.le_refl _⟩
    | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
    | allocated addr =>
      obtain ⟨out, hit, ok, brk, budget⟩ := installedRegions (BitVec.ofNat 64 addr.val) 3 found src.contents src.dense
      unfold installed at hit
      rw [(placementOfCandidate addr.property).2] at hit
      exact ⟨out, hit, ok valid, brk, budget⟩
  obtain ⟨out, hit, good, brk, budget⟩ := target
  have now := (chosen_fields src task.space choice).2.2.2.1.trans (before.current.trans cur)
  refine ⟨out, (after_.currentSpace now).trans ?_, good, view ▸ brk, view ▸ budget⟩
  change dst.currentTask?.bind _ = some out
  rw [show dst.currentTask? = some task from (chosen_currentTask src _ choice).trans atTask]
  exact hit

private theorem mmapHeapInvWith {a : MmapFile.Activation} {o : Fdopen.Out}
    {rs : List (KernelState × Decision)} {timer : Prop} {E : HeapEnv} {H : HeapState}
    (r : MmapFile.ReadyWith a timer) (post : MmapFile.timerFileSpec.post a o rs)
    (inv : HeapInv E a.caller.mem H) (inj : AllInjective a.caller.mem)
    (off : ∀ w ∈ [(fbase a.caller.args, 64), (Musl.errnoSlotOf a.caller.args a.caller.mem, 4)], OffHeapRange H w)
    (view : MapsOn a.caller.mem o.store (fun x => (Memory.space a.caller.mem).mappingAt? x ≠ none))
    (text : ∀ x ∈ E.code, (Memory.space a.caller.mem).mappingAt? x.1.toNat ≠ none) :
    HeapInv E o.store H := by
  have tree := (mmapKernelFacts post).2.1
  have layout := mmapLayoutWith r post
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, frame⟩ := post
  let W : List Range := [(fbase a.caller.args, 64), (Musl.errnoSlotOf a.caller.args a.caller.mem, 4)]
  have outside {addr n} (low : addr.toNat + n ≤ Memory.userLimit)
      (away : ∀ w ∈ W, NumDisjoint (addr, n) w) : ∀ w ∈ W, Apart a.caller.mem addr n w.1 w.2 :=
    fun w hw => inj.apart low (off w hw).low (away w hw)
  have codeLoc : ∀ x ∈ E.code, Memory.location (Memory.space o.store) x.1.toNat =
      Memory.location (Memory.space a.caller.mem) x.1.toNat := by
    intro x hx
    unfold Memory.location AddressSpace.resolve
    rw [view _ (text x hx)]
  refine ⟨inv.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f hf
    obtain ⟨rd, held⟩ := inv.2.1.fields f hf
    have miss := outside rd.1 (fun w hw => fieldApart inv.1.layout (off w hw) hf)
    have width : 8 * f.width / 8 = f.width := by omega
    exact ⟨frame.toSurvives.readable rd miss,
      (frame.toSurvives.load (n := 8 * f.width) (by rw [width]; exact Frame.Mapped.of_readable rd)
        (by rw [width]; exact miss)).trans held⟩
  · intro region hr writable
    obtain ⟨rd, wr⟩ := inv.2.1.rw region hr writable
    have miss := outside rd.1 (fun w hw => (off w hw).regions region hr)
    exact ⟨frame.toSurvives.readable rd miss, frame.toSurvives.writable wr miss codeLoc⟩
  · obtain ⟨rd, wr⟩ := inv.2.1.ctxRW
    have miss := outside rd.1 (fun w hw => (off w hw).ctx)
    exact ⟨frame.toSurvives.readable rd miss, frame.toSurvives.writable wr miss codeLoc⟩
  · obtain ⟨sp, hit, _, _, budget⟩ := layout
    have at_ : Memory.space o.store = sp := by simp only [Memory.space, hit, Option.getD_some]
    rw [at_]; exact Nat.le_trans budget inv.2.2.budget
  · intro region hr x lo hi pg offset loc
    have maps := view x (inv.regionMapped hr lo hi)
    have oldloc : Memory.location (Memory.space o.store) x = Memory.location (Memory.space a.caller.mem) x := by
      unfold Memory.location AddressSpace.resolve; rw [maps]
    exact tree ▸ inv.2.2.noFile region hr x lo hi pg offset (oldloc ▸ loc)
  · intro region hr x lo hi
    rw [view x (inv.regionMapped hr lo hi)]
    exact inv.2.2.regionsAnon region hr x lo hi
  · intro range member
    obtain ⟨pos, mapped⟩ := inv.2.2.foreignMapped range member
    exact ⟨pos, fun j hj => view _ (mapped j hj) ▸ mapped j hj⟩
  · intro sp hit
    obtain ⟨out, selected, _, brk, _⟩ := layout
    cases hit.symm.trans selected
    obtain ⟨old, hOld⟩ := r.space
    have was : Memory.space a.caller.mem = old := by simp only [Memory.space, hOld, Option.getD_some]
    rw [brk, was]
    exact inv.2.2.brk old hOld

private theorem fileRep_ofMaps {k m : KernelData} {p : Ptr} {kind : Musl.Stdio.FileKind}
    (rep : FileRep k p kind)
    (maps : MapsOn k m (fun x => (Memory.space k).mappingAt? x ≠ none))
    (codeBytes : ∀ b ∈ Img.code, b.1.toNat + 1 ≤ Memory.userLimit ∧
      Covers (fun x => (Memory.space k).mappingAt? x ≠ none) b.1 1)
    (fields : ∀ off bits, off + bits / 8 ≤ Musl.Stdio.fileBytes → field m p off bits = field k p off bits) :
    FileRep m p kind := by
  have rd {a n} (r : Readable k a n) : Readable m a n :=
    maps.readable (Frame.Mapped.of_readable r).2 r
  have wr {a n} (w : Writable Img.code k a n) : Writable Img.code m a n :=
    maps.writable codeBytes (Frame.Mapped.of_writable w).2 w
  refine ⟨rep.nonnull, rd rep.readable, wr rep.writable,
    (fields 120 32 (by decide)).trans rep.descriptor,
    (fields 168 64 (by decide)).trans rep.getlnUnused,
    (fields 140 32 (by decide)).trans rep.lock,
    fun h => (fields 144 32 (by decide)).trans (rep.stderrLbf h),
    by rw [fields 0 32 (by decide)]; exact rep.flags,
    ?_,
    (fields 88 64 (by decide)).trans rep.buf,
    (fields 96 64 (by decide)).trans rep.size,
    rep.bufLow, rd rep.bufRead, wr rep.bufWrite,
    by rw [fields 8 64 (by decide), fields 16 64 (by decide)]; exact rep.readBounds,
    by rw [fields 56 64 (by decide), fields 40 64 (by decide), fields 32 64 (by decide)]; exact rep.writeBounds,
    by rw [fields 40 64 (by decide), fields 56 64 (by decide)]; exact rep.noPendingWrite,
    by rw [fields 8 64 (by decide), fields 16 64 (by decide)]; exact rep.noPendingRead⟩
  have cb := rep.callbacks
  cases kind <;> simpa only [Callbacks, fields 24 64 (by decide), fields 80 64 (by decide),
    fields 64 64 (by decide), fields 72 64 (by decide)] using cb

private theorem sub992 (x : BitVec 64) : x = (x + 24 + 968) - BitVec.ofNat 64 992 := by bv_omega

set_option maxRecDepth 8192 in
/-- The reader chain supplies the entry frame and call witnesses. -/
theorem afterMmap {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterMmapType l := by
  intro ds0 H0 a v ds ds' x y t outer o rs frame pre args regs entry post pre' ex atY noEntry store physical kernel
  obtain ⟨⟨hArgs, hMem0⟩, hReady⟩ := pre
  have hMem : a.caller.mem = x.machine.external := hMem0.symm
  have hPost : MmapFile.timerFileSpec.post a o rs := checkpointMmapTimerPost post
  have hMaps0 := (mmapResultWith hReady hPost).1
  obtain ⟨hTab0, hFS0, hPipes0, hDesc0⟩ := mmapKernelFacts hPost
  have hSurv0 : Frame.Survives a.caller.mem o.store [(fbase a.caller.args, 64), (Musl.errnoSlotOf a.caller.args a.caller.mem, 4)] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, fr⟩ := hPost
    exact fr.toSurvives
  -- Unpack `frame.files` at phase `.reopened`
  obtain ⟨H, hHeap, hBud, hStdio, hExitTab, hDesc3, hUnmapped, hTab⟩ := frame.files
  have hInvX : HeapInv (heapEnv l) x.machine.external H := frame.at_ ▸ hHeap.inv
  have hInjX : AllInjective x.machine.external := frame.statics.rodata.inj
  have hMaps : MapsOn x.machine.external y.machine.external (fun z => (Memory.space x.machine.external).mappingAt? z ≠ none) := by
    rw [hMem, store] at hMaps0; exact hMaps0
  have hTable : y.machine.external.currentFileTable? = x.machine.external.currentFileTable? := by
    rw [hMem, store] at hTab0; exact hTab0
  have hPipes : y.machine.external.pipes = x.machine.external.pipes := by
    rw [hMem, store] at hPipes0; exact hPipes0
  have hDesc : ∀ fd ino, DescriptorIs x.machine.external fd (.file ino) → DescriptorIs y.machine.external fd (.file ino) := by
    rw [hMem, store] at hDesc0; exact hDesc0
  have hPipeBytes (id : PipeId) : pipeBytes y.machine id = pipeBytes x.machine id := by
    simp only [pipeBytes, KernelData.pipe?, hPipes]
  -- Pin the two write ranges `(fbase v, 64)` and `(0x4180ac, 4)`
  have hFbaseEq : fbase a.caller.args = readerSp l ds0 - 96 - 64 := by
    unfold fbase; rw [args, regs.rsp]
  have hErrnoEq : Musl.errnoSlotOf a.caller.args a.caller.mem = 0x4180ac := by
    change memLoad a.caller.mem (word a.caller.args 53) 64 + 0x34 = 0x4180ac
    rw [hMem, args, regs.fs, frame.statics.tls.2]; decide
  have hSurv : Frame.Survives x.machine.external y.machine.external
      [(readerSp l ds0 - 96 - 64, 64), (0x4180ac, 4)] := by
    rw [hFbaseEq, hErrnoEq, hMem, store] at hSurv0
    exact hSurv0
  -- Stack and address bounds
  have hTopLim : readerStackTop l ≤ AddressSpace.userAddressLimit :=
    l.ok.loaded.choose_spec.choose_spec.2.1.stackBelow
  have hUserLim : AddressSpace.userAddressLimit < Memory.userLimit := by decide
  have hFloor : 0x419000 + 2304 ≤ (readerSp l ds0).toNat := frame.statics.floor
  have hTopSp : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
  have hSp48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [show (48 : BitVec 64) = BitVec.ofNat 64 48 from rfl]
    exact rsp_sub_toNat (by omega)
  have hSp96 : (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 := by
    rw [show (96 : BitVec 64) = BitVec.ofNat 64 96 from rfl]
    exact rsp_sub_toNat (by omega)
  have hSp160 : (readerSp l ds0 - 96 - 64).toNat = (readerSp l ds0).toNat - 160 := by
    rw [show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, rsp_sub_toNat (by rw [hSp96]; omega), hSp96]
    omega
  have hStkWLow : (readerSp l ds0 - 96 - 64).toNat + 64 ≤ Memory.userLimit := by omega
  have hErrLow : (0x4180ac : Ptr).toNat + 4 ≤ Memory.userLimit := by decide
  -- Code mapping coverage in `x.machine.external`
  have hCodeMapped : ∀ b ∈ (heapEnv l).code, (Memory.space x.machine.external).mappingAt? b.1.toNat ≠ none := by
    intro b hb
    obtain ⟨r, hr, lo, hi⟩ := frame.cut0.extra.locals.layout.instructions b hb
    have hcov := (hInvX.2.2.foreignMapped r hr).2 (b.1.toNat - r.1.toNat) (by omega)
    rwa [Nat.add_sub_of_le lo] at hcov
  have hCodeBytes : ∀ b ∈ Img.code, b.1.toNat + 1 ≤ Memory.userLimit ∧
      Covers (fun z => (Memory.space x.machine.external).mappingAt? z ≠ none) b.1 1 := by
    intro b hb
    refine ⟨hReady.entry.codeLow b hb, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simpa only [Nat.add_zero] using hCodeMapped b hb
  -- Helper: preserve `Readable`, `Writable`, and any load/byte ending at `≤ 0x4180ac`
  have hRd {q : BitVec 64} {n : Nat} (rd : Readable x.machine.external q n) :
      Readable y.machine.external q n :=
    hMaps.readable (Frame.Mapped.of_readable rd).2 rd
  have hWr {q : BitVec 64} {n : Nat} (wr : Writable Img.code x.machine.external q n) :
      Writable Img.code y.machine.external q n :=
    hMaps.writable hCodeBytes (Frame.Mapped.of_writable wr).2 wr
  have hLowApart {q : BitVec 64} {n : Nat} (hHi : q.toNat + n ≤ 0x4180ac) :
      ∀ w ∈ [(readerSp l ds0 - 96 - 64, 64), (0x4180ac, 4)], Apart x.machine.external q n w.1 w.2 := by
    have hqLow : q.toNat + n ≤ Memory.userLimit := by unfold Memory.userLimit; omega
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hInjX.apart hqLow hStkWLow (.inl (by dsimp only; rw [hSp160]; omega))
    · exact hInjX.apart hqLow hErrLow (.inl (by change q.toNat + n ≤ 0x4180ac; omega))
  have hLowLoad {q : BitVec 64} {bits : Nat} (rd : Readable x.machine.external q (bits / 8))
      (hHi : q.toNat + bits / 8 ≤ 0x4180ac) :
      memLoad y.machine.external q bits = memLoad x.machine.external q bits :=
    hSurv.load (Frame.Mapped.of_readable rd) (hLowApart hHi)
  have hLowByte {q : BitVec 64} (rd : Readable x.machine.external q 1) (hHi : q.toNat + 1 ≤ 0x4180ac) :
      memByte y.machine.external q = memByte x.machine.external q := by
    have hm : (Memory.space x.machine.external).mappingAt? q.toNat ≠ none := by
      have := (Frame.Mapped.of_readable rd).2 0 (by decide); simpa using this
    exact hSurv.bytes q (by have := rd.1; omega) hm (hLowApart hHi)
  -- 1. `AllInjective y.machine.external` from `InodesUnmapped` + `mmapTimerInjective`
  have hInjY : AllInjective y.machine.external := by
    have hBaseInode (z i pg off) (hit : a.src.pages.get? i = some pg) :
        Memory.location (Memory.space a.caller.mem) z ≠ some (pg, off) := by
      rw [hMem]
      apply hUnmapped z pg off
      apply List.mem_flatMap.mpr
      refine ⟨(a.src.file.file, FileContents.known Spec.Llama2c.ckptLen a.src.pages),
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (hMem ▸ a.src.contents), ?_⟩
      exact List.mem_map.mpr ⟨(i, pg), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit, rfl⟩
    have hUnique := pageIndicesOfLoaded l.ok.loaded (hMem.symm ▸ frame.kernel.fileSystem) a.src.contents
    have hInj0 := mmapTimerInjective hReady hPost (hMem.symm ▸ hInjX) hUnique hBaseInode
    rwa [store] at hInj0
  -- 2. `ReaderKept l ds0 y.machine.external`
  have hKept : ReaderKept l ds0 y.machine.external := by
    intro addr hp hm
    obtain ⟨hMapX, hByteX⟩ := frame.kept addr hp hm
    have hmX : (Memory.space x.machine.external).mappingAt? addr.toNat ≠ none := hMapX ▸ hm
    have hAddrLow : addr.toNat + 1 ≤ Memory.userLimit := by have := hp.2.1; omega
    have hApart : ∀ w ∈ [(readerSp l ds0 - 96 - 64, 64), (0x4180ac, 4)],
        Apart x.machine.external addr 1 w.1 w.2 := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hInjX.apart hAddrLow hStkWLow (.inr (by dsimp only; rw [hSp160]; have := hp.1; omega))
      · exact hInjX.apart hAddrLow hErrLow (.inr (by change 0x4180ac + 4 ≤ addr.toNat; have := hp.1; omega))
    exact ⟨(hSurv.mapping addr (by omega) hmX hApart).trans hMapX,
      (hSurv.bytes addr (by omega) hmX hApart).trans hByteX⟩
  -- 3. `HeapAt l ds' H`
  have hWin0 := frame.cut0.extra.locals.heap.window
  have hWin0Low : 32712 ≤ (readerSp l ds0 + 24 + 968).toNat := hWin0.low
  have hWin0Base : (readerSp l ds0 + 24 + 968 - BitVec.ofNat 64 32712).toNat =
      (readerSp l ds0 + 24 + 968).toNat - 32712 := hWin0.base
  have hTopPtrEq : readerSp l ds0 = (readerSp l ds0 + 24 + 968) - BitVec.ofNat 64 992 := sub992 (readerSp l ds0)
  have hSp0Nat : (readerSp l ds0).toNat = (readerSp l ds0 + 24 + 968).toNat - 992 :=
    (congrArg BitVec.toNat hTopPtrEq).trans (hWin0.at_ (k := 992) (by decide))
  have hOffBoth : ∀ w ∈ [(fbase a.caller.args, 64), (Musl.errnoSlotOf a.caller.args a.caller.mem, 4)],
      OffHeapRange H w := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [hFbaseEq]
      have hWinWithin : Within (readerSp l ds0 - 96 - 64, 64)
          (windowRange (readerSp l ds0 + 24 + 968) 32712 56) := by
        unfold Within windowRange; dsimp only; rw [hSp160, hWin0Base]; omega
      have hStkFor : FileHeap.Foreign (heapEnv l) (readerSp l ds0 - 96 - 64) 64 := by
        obtain ⟨r, hr, lo, hi⟩ := frame.cut0.extra.locals.layout.stackForeign
        exact ⟨r, hr, Nat.le_trans lo hWinWithin.1, Nat.le_trans hWinWithin.2 hi⟩
      have hStackOff0 := frame.cut0.extra.locals.heap.stackOff
      refine ⟨hStkWLow, fun r hr => ?_, ?_, fun f hf => ?_⟩
      · obtain ⟨fx, hfx, lo, hi⟩ := hStkFor
        exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ (hInvX.1.regionsForeign r hr fx hfx)
      · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWinWithin hStackOff0.ctx
      · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWinWithin (hStackOff0.statics f hf)
    · rw [hErrnoEq]
      have hErrOff0 := frame.cut0.extra.locals.heap.errnoOff
      have hErrAddrEq : errnoAddr (0x418078 : Ptr) = 0x4180ac := by decide
      rw [hErrAddrEq] at hErrOff0
      refine ⟨hErrLow, fun r hr => ?_, hErrOff0.ctx, hErrOff0.statics⟩
      have hDataMem : (0x416fa0, 0x1220) ∈ (heapEnv l).foreign := by simp [heapEnv]
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
        (by unfold Within; decide : Within (0x4180ac, 4) ((0x416fa0 : Ptr), 0x1220))
        (hInvX.1.regionsForeign r hr _ hDataMem)
  have hInvY : HeapInv (heapEnv l) y.machine.external H := by
    have hInv0 := mmapHeapInvWith hReady hPost (hMem.symm ▸ hInvX) (hMem.symm ▸ hInjX)
      hOffBoth hMaps0 (hMem.symm ▸ hCodeMapped)
    rwa [store] at hInv0
  have hHeapY : HeapAt l ds' H := by
    obtain ⟨turns, rfl⟩ := pre'
    obtain ⟨fixed, encodes, hist⟩ := hHeap.history
    exact ⟨atY.symm ▸ hInvY, hHeap.base,
      ⟨fixed, encodes, hist.travel turns (OrdinaryTravel.noReturn noEntry frame.outside.noCrossing)⟩⟩
  -- 4. `Concrete.StdioInv`, `ExitFileTable []`, `RodataAtLaunch`, and `ReaderFiles`
  have hFieldLow {q : Ptr} {kind : Musl.Stdio.FileKind} (rep : FileRep x.machine.external q kind)
      (hHi : q.toNat + Musl.Stdio.fileBytes ≤ 0x4180ac)
      (off bits : Nat) (fit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field y.machine.external q off bits = field x.machine.external q off bits := by
    have hAddr : (q + BitVec.ofNat 64 off).toNat = q.toNat + off := by
      have := rep.readable.1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold Memory.userLimit at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have rd : Readable x.machine.external (q + BitVec.ofNat 64 off) (bits / 8) :=
      rep.readable.sub (by rw [hAddr]; omega) (by rw [hAddr]; omega)
    exact hLowLoad rd (by rw [hAddr]; omega)
  have hStaticIn : FileRep y.machine.external Musl.Stdio.stdin .stdin :=
    fileRep_ofMaps hStdio.staticIn hMaps hCodeBytes (hFieldLow hStdio.staticIn (by decide))
  have hStaticOut : FileRep y.machine.external stdout .stdout :=
    fileRep_ofMaps hStdio.staticOut hMaps hCodeBytes (hFieldLow hStdio.staticOut (by decide))
  have hStaticErr : FileRep y.machine.external stderr .stderr :=
    fileRep_ofMaps hStdio.staticErr hMaps hCodeBytes (hFieldLow hStdio.staticErr (by decide))
  have hFieldIn := hFieldLow hStdio.staticIn (by decide)
  have hFieldOut := hFieldLow hStdio.staticOut (by decide)
  have hFieldErr := hFieldLow hStdio.staticErr (by decide)
  have hOut40 : memLoad y.machine.external (0x417220 + 40) 64 = memLoad x.machine.external (0x417220 + 40) 64 :=
    hFieldOut 40 64 (by decide)
  have hOut56 : memLoad y.machine.external (0x417220 + 56) 64 = memLoad x.machine.external (0x417220 + 56) 64 :=
    hFieldOut 56 64 (by decide)
  have hErr40 : memLoad y.machine.external (0x417020 + 40) 64 = memLoad x.machine.external (0x417020 + 40) 64 :=
    hFieldErr 40 64 (by decide)
  have hErr56 : memLoad y.machine.external (0x417020 + 56) 64 = memLoad x.machine.external (0x417020 + 56) 64 :=
    hFieldErr 56 64 (by decide)
  have hRodataY : RodataAtLaunch y.machine.external :=
    ⟨fun q n lo hi => hRd (frame.statics.rodata.access q n lo hi),
     fun q lo hi => (hLowByte (frame.statics.rodata.access q 1 lo (by omega)) (by omega)).trans
       (frame.statics.rodata.byte q lo hi),
     hInjY⟩
  have hHeadZero : memLoad y.machine.external 0x4177c0 64 = 0 :=
    (hLowLoad hStdio.listHead.1 (by decide)).trans hStdio.noFiles
  have hGotFdopenY : memLoad y.machine.external 0x416fd8 64 = 0x40ef2c := by
    have hRdGot : Readable x.machine.external 0x416fd8 8 := by
      have hRd0 := (hStdio.references (0x416fd0, stdout) (by decide)).1
      refine ⟨by decide, fun i hi => ?_⟩
      obtain ⟨mp, found, perm⟩ := hRd0.2 0 (by decide)
      refine ⟨mp, ?_, perm⟩
      change (Memory.space x.machine.external).mapping? ((0x416fd8 + i) / 4096) = some mp
      change (Memory.space x.machine.external).mapping? (0x416fd0 / 4096) = some mp at found
      rw [show (0x416fd8 + i) / 4096 = 0x416fd0 / 4096 by omega]; exact found
    exact (hLowLoad hRdGot (by decide)).trans hStdio.gotFdopen
  have hStdioY : Concrete.StdioInv l y.machine H := by
    refine {
      staticIn := hStaticIn
      staticOut := hStaticOut
      staticErr := hStaticErr
      references := fun pair hp => by
        obtain ⟨rd, eq⟩ := hStdio.references pair hp
        have hHi : pair.1.toNat + 8 ≤ 0x4180ac := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact ⟨hRd rd, (hLowLoad rd hHi).trans eq⟩
      threads := ⟨hRd hStdio.threads.1, (hLowLoad hStdio.threads.1 (by decide)).trans hStdio.threads.2⟩
      locks := ⟨hRd hStdio.locks.1, (hLowLoad hStdio.locks.1 (by decide)).trans hStdio.locks.2⟩
      listLock := ⟨hRd hStdio.listLock.1, (hLowLoad hStdio.listLock.1 (by decide)).trans hStdio.listLock.2⟩
      listHead := ⟨hRd hStdio.listHead.1, hWr hStdio.listHead.2⟩
      files := ⟨[], hHeadZero, .nil, .nil, by decide, by simp, by simp, by simp⟩
      input := by
        obtain ⟨consumed, hLe, hBytes⟩ := hStdio.input
        exact ⟨consumed, hLe, (hPipeBytes l.ports.source).trans hBytes⟩
      eof := by
        intro hEof
        rw [hFieldIn 0 32 (by decide)] at hEof
        obtain ⟨hEmpty, hCur⟩ := hStdio.eof hEof
        exact ⟨(hPipeBytes l.ports.source).trans hEmpty,
          (hFieldIn 8 64 (by decide)).trans (hCur.trans (hFieldIn 16 64 (by decide)).symm)⟩
      endpoints := physical.2
      budget := by
        have hB := hStdio.budget
        unfold CutCharge stdoutPending stderrPending filePending at hB ⊢
        rw [hPipeBytes, hOut40, hOut56, hErr40, hErr56]
        exact hB
      noFiles := hHeadZero
      rodata := hRodataY
      gotFdopen := hGotFdopenY
    }
  have hExitTabY : Llama2c.Main.Exit.ExitFileTable [] y.machine.external := by
    refine {
      list := .inl rfl
      head := hRd hExitTab.head
      headWritable := hWr hExitTab.headWritable
      links := hHeadZero
      refs := fun r hr => by
        obtain ⟨rd, eq⟩ := hExitTab.refs r hr
        have hHi : r.1.toNat + 8 ≤ 0x4180ac := by
          simp only [Musl.Stdio.Exit.refs, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> decide
        exact ⟨hRd rd, (hLowLoad rd hHi).trans eq⟩
      flag := ⟨hRd hExitTab.flag.1, (hLowLoad hExitTab.flag.1 (by decide)).trans hExitTab.flag.2⟩
      stderr := hStaticErr
      objects := by
        rintro p (rfl | rfl | rfl | ⟨_, hf, _⟩)
        · exact ⟨.stdin, hStaticIn⟩
        · exact ⟨.stdout, hStaticOut⟩
        · exact ⟨.stderr, hStaticErr⟩
        · cases hf
      windows := by
        rintro p (rfl | rfl | rfl | ⟨_, hf, _⟩)
        · obtain ⟨_, hDr, hCo⟩ := hExitTab.windows Musl.Stdio.stdin (.inl rfl)
          refine ⟨⟨hStaticIn.readable, hStaticIn.writable, fun a b _ _ => hInjY a b trivial trivial⟩, ?_, ?_⟩
          · unfold ExitFile.drained; rw [hFieldIn 40 64 (by decide), hFieldIn 56 64 (by decide)]; exact hDr
          · unfold ExitFile.consumed; rw [hFieldIn 8 64 (by decide), hFieldIn 16 64 (by decide)]; exact hCo
        · obtain ⟨_, hDr, hCo⟩ := hExitTab.windows stdout (.inr (.inl rfl))
          refine ⟨⟨hStaticOut.readable, hStaticOut.writable, fun a b _ _ => hInjY a b trivial trivial⟩, ?_, ?_⟩
          · unfold ExitFile.drained; rw [hFieldOut 40 64 (by decide), hFieldOut 56 64 (by decide)]; exact hDr
          · unfold ExitFile.consumed; rw [hFieldOut 8 64 (by decide), hFieldOut 16 64 (by decide)]; exact hCo
        · obtain ⟨_, hDr, hCo⟩ := hExitTab.windows stderr (.inr (.inr (.inl rfl)))
          refine ⟨⟨hStaticErr.readable, hStaticErr.writable, fun a b _ _ => hInjY a b trivial trivial⟩, ?_, ?_⟩
          · unfold ExitFile.drained; rw [hFieldErr 40 64 (by decide), hFieldErr 56 64 (by decide)]; exact hDr
          · unfold ExitFile.consumed; rw [hFieldErr 8 64 (by decide), hFieldErr 16 64 (by decide)]; exact hCo
        · cases hf
    }
  have hFilesY : ReaderFiles l H0 .mapped ds' y.machine := by
    refine ⟨H, hHeapY, hBud, hStdioY, hExitTabY, hDesc 3 l.ports.model hDesc3, ?_⟩
    obtain ⟨tbl, hSel, hEmpty⟩ := hTab
    exact ⟨tbl, hTable.trans hSel, hEmpty⟩
  -- 5. `ReaderStatics`
  have hStaticsY : ReaderStatics l ds0 y.machine := by
    have w := frame.statics.mainWindow
    refine {
      stderrPtr := ⟨hRd frame.statics.stderrPtr.1,
        (hLowLoad frame.statics.stderrPtr.1 (by decide)).trans frame.statics.stderrPtr.2⟩
      errnoWrite := hWr frame.statics.errnoWrite
      tls := ⟨hRd frame.statics.tls.1,
        (hLowLoad frame.statics.tls.1 (by decide)).trans frame.statics.tls.2⟩
      noOutput := by
        refine ⟨(hPipeBytes l.ports.sink).trans frame.statics.noOutput.sink, ?_, ?_⟩
        · unfold stdoutPending filePending
          rw [hOut40, hOut56]
          exact frame.statics.noOutput.stdout
        · unfold stderrPending filePending
          rw [hErr40, hErr56]
          exact frame.statics.noOutput.stderr
      rodata := hRodataY
      zero := by
        rw [← store]
        exact checkpointMmapZero hReady hPost (hMem ▸ frame.statics.zero) (hMem ▸ frame.kernel.low.header)
      mainWindow := ⟨w.low, w.high, hRd w.read, hWr w.write, hInjY⟩
      floor := frame.statics.floor
      align := frame.statics.align
      top := frame.statics.top
    }
  exact ⟨frame.ex0, frame.cut0, frame.here0, frame.prefix_.trans pre', ex, atY,
    frame.outside.travel pre' noEntry, hKept, hFilesY, hStaticsY, kernel, physical,
    frame.allocationsAfterNoEntry pre' noEntry⟩

end ProvableZdr.Llama2c.Parts.Checkpoint

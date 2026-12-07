import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekHeap
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekFile
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekResult
import ProvableZdr.Llama2c.Calls.HeapFields
import LinuxUserProofs.VM.LoadStack

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Basic ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Mallocng

private theorem timersExpired_trans {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih h2)

private theorem fseekTimerPost_of_noFault {a : Fseek.Activation} {o : Fdopen.Out}
    {rs : List (KernelState × Decision)} (post : fseekSpec.post a o rs) :
    Fseek.Public.Timer.Post a o rs := by
  obtain ⟨nom, ⟨⟨ret, rax, inner, tail, cRet, cRax, v, cb, eq, mid, child, seek, t1⟩, _⟩, t2, hEq⟩ := post
  rw [hEq]
  exact ⟨ret, rax, inner, tail, cRet, cRax, v, cb, eq, mid, child, seek, timersExpired_trans t1 t2⟩

private theorem descriptorIs_timers {k m : KernelData} (h : TimersExpired k m)
    {fd : Nat} {ino : FileId} (d : DescriptorIs k fd (.file ino)) :
    DescriptorIs m fd (.file ino) := by
  obtain ⟨tbl, entry, desc, sel, hit, openHit, target⟩ := d
  exact ⟨tbl, entry, desc, (expiredSelection h).1.trans sel, hit, expiredRegular h openHit target, target⟩

private theorem descriptorIs_phase {k m : KernelData} {tid : Tid} (p : PhaseChanged k m tid)
    (cur : k.current = some tid) {fd : Nat} {ino : FileId} (d : DescriptorIs k fd (.file ino)) :
    DescriptorIs m fd (.file ino) := by
  obtain ⟨tbl, entry, desc, sel, hit, openHit, target⟩ := d
  have hof : m.openFiles = k.openFiles := by
    have e := congrArg KernelData.openFiles p.eq_tasks; exact e
  exact ⟨tbl, entry, desc, (Close.phase_table p cur).trans sel, hit, hof ▸ openHit, target⟩

private theorem descriptorIs_seekResulting {k : KernelData} (d : Seek.Description k) (w : BitVec 64)
    {fd : Nat} {ino : FileId} (h : DescriptorIs k fd (.file ino)) :
    DescriptorIs (Seek.resulting d w) fd (.file ino) := by
  unfold Seek.resulting
  split
  · exact h
  · obtain ⟨tbl, entry, desc, sel, hit, openHit, target⟩ := h
    refine ⟨tbl, entry, ?_, sel, hit, ?_, ?_⟩
    · by_cases same : d.file.entry.openFileId = entry.openFileId
      · exact { d.file.openFile with offset := d.size }
      · exact desc
    · by_cases same : d.file.entry.openFileId = entry.openFileId
      · simp [same, KernelData.setOpenFileOffset, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?]
      · simp [same, KernelData.setOpenFileOffset, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert]
        simpa [Std.TreeMap.get?_eq_getElem?] using openHit
    · by_cases same : d.file.entry.openFileId = entry.openFileId
      · simp only [same, ↓reduceDIte]
        have hEq : d.file.openFile = desc := Option.some.inj ((same ▸ d.file.openFilePresent).symm.trans openHit)
        rw [hEq]; exact target
      · simp only [same, ↓reduceDIte]; exact target

private theorem fseekKernelFacts {a : Fseek.Activation} {o : Fdopen.Out}
    {rs : List (KernelState × Decision)}
    (ready : Fseek.Public.Timer.Ready a) (post : Fseek.Public.Timer.Post a o rs) :
    o.store.currentSpace? = a.caller.mem.currentSpace? ∧
    o.store.currentFileTable? = a.caller.mem.currentFileTable? ∧
    o.store.fileSystem = a.caller.mem.fileSystem ∧
    o.store.pipes = a.caller.mem.pipes ∧
    FileRep o.store (Fseek.fp a.caller) .checkpoint ∧
    (∀ fd ino, DescriptorIs a.caller.mem fd (.file ino) → DescriptorIs o.store fd (.file ino)) := by
  have hFS : o.store.fileSystem = a.caller.mem.fileSystem := (TimerReader.seekOffset ready post).files
  obtain ⟨_, _, core, tail, _, _, v, inner, eq, mid, child, cb, elapsed⟩ := post
  have h := ready.core tail
  obtain ⟨_, sp, bk, before, tid, args, start, e1, ph1, cur1, _, _, _, _, _, _, _, resumed, ph2, e2⟩ := cb
  change mid.store.currentSpace? = inner.mem.currentSpace? at sp
  change mid.store.backing = inner.mem.backing at bk
  obtain ⟨bCore, hCoreEq⟩ := (Fflush.pushFrame a.caller).eq
  have hCore : core.mem = { a.caller.mem with backing := bCore } := tail.memory.trans hCoreEq
  obtain ⟨bInner, hInnerEq⟩ := (Fseek.linkedFrame core).eq
  have hInner : inner.mem = { core.mem with backing := bInner } := child.memory.trans hInnerEq
  have hFinKb : KeptBytes mid.store (Fseek.final core mid.store) _ :=
    (KeptBytes.store mid.store (Fseek.fp core) (memLoad mid.store (Fseek.fp core) 32 &&& 4294967279)).trans
      (KeptBytes.store _ (Fseek.fp core + 8) (0 : BitVec 128))
  obtain ⟨bFin, hFin⟩ := hFinKb.eq
  let d := (Seek.Timer.afterExpiry (Fseek.seekAct inner eq (Fseek.Public.childActivation a inner).desc).desc e1).afterPhase ph1 cur1
  have curRes : (Seek.resulting d args.arg3).current = some tid :=
    (Seek.resultingMemory d args.arg3).1.trans (ph1.current.trans cur1)
  have hSpace : o.store.currentSpace? = a.caller.mem.currentSpace? := by
    calc o.store.currentSpace?
      _ = (Fseek.final core mid.store).currentSpace? := elapsed.memory.1
      _ = mid.store.currentSpace? := by rw [hFin]; rfl
      _ = inner.mem.currentSpace? := sp
      _ = core.mem.currentSpace? := by rw [hInner]; rfl
      _ = a.caller.mem.currentSpace? := by rw [hCore]; rfl
  have hTable : o.store.currentFileTable? = a.caller.mem.currentFileTable? := by
    have hResTab : (Seek.resulting d args.arg3).currentFileTable? = before.external.currentFileTable? := by
      unfold Seek.resulting; split <;> rfl
    calc o.store.currentFileTable?
      _ = (Fseek.final core mid.store).currentFileTable? := (expiredSelection elapsed).1
      _ = mid.store.currentFileTable? := by rw [hFin]; rfl
      _ = resumed.currentFileTable? := (expiredSelection e2).1
      _ = (Seek.resulting d args.arg3).currentFileTable? := Close.phase_table ph2 curRes
      _ = before.external.currentFileTable? := hResTab
      _ = start.currentFileTable? := Close.phase_table ph1 cur1
      _ = inner.mem.currentFileTable? := (expiredSelection e1).1
      _ = core.mem.currentFileTable? := by rw [hInner]; rfl
      _ = a.caller.mem.currentFileTable? := by rw [hCore]; rfl
  have hPipes : o.store.pipes = a.caller.mem.pipes := by
    have hResP : (Seek.resulting d args.arg3).pipes = before.external.pipes := by
      unfold Seek.resulting; split <;> rfl
    have hpEl : o.store.pipes = (Fseek.final core mid.store).pipes := by
      have e := congrArg KernelData.pipes (timers_rest elapsed); exact e
    have hpE2 : mid.store.pipes = resumed.pipes := by
      have e := congrArg KernelData.pipes (timers_rest e2); exact e
    have hpPh2 : resumed.pipes = (Seek.resulting d args.arg3).pipes := by
      have e := congrArg KernelData.pipes ph2.eq_tasks; exact e
    have hpPh1 : before.external.pipes = start.pipes := by
      have e := congrArg KernelData.pipes ph1.eq_tasks; exact e
    have hpE1 : start.pipes = inner.mem.pipes := by
      have e := congrArg KernelData.pipes (timers_rest e1); exact e
    calc o.store.pipes
      _ = (Fseek.final core mid.store).pipes := hpEl
      _ = mid.store.pipes := by rw [hFin]
      _ = resumed.pipes := hpE2
      _ = (Seek.resulting d args.arg3).pipes := hpPh2
      _ = before.external.pipes := hResP
      _ = start.pipes := hpPh1
      _ = inner.mem.pipes := hpE1
      _ = core.mem.pipes := by rw [hInner]
      _ = a.caller.mem.pipes := by rw [hCore]
  have hFile : FileRep o.store (Fseek.fp a.caller) .checkpoint := by
    rw [child.memory] at sp bk
    have view := congrArg (fun sp : Option AddressSpace => sp.getD {}) sp
    have stream := (seekLinkedFile h.entry h.rep).ofFields view (fun _ _ _ => Musl.memLoad_of_memory sp bk _ _)
    have access := WriteRequest.fileAccessOfSpace h.entry.file (view.trans (Fseek.linkedFrame core).space)
    have file := Fseek.streamFinal stream access
    have after := OffsetFrame.timers elapsed
    have fieldEq (off bits : Nat) : field o.store (Fseek.fp core) off bits =
        field (Fseek.final core mid.store) (Fseek.fp core) off bits :=
      Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 _ _
    rw [← show Fseek.fp core = Fseek.fp a.caller from tail.file]
    exact file.ofFields after.view (fun off bits _ => fieldEq off bits)
  have hDesc : ∀ fd ino, DescriptorIs a.caller.mem fd (.file ino) → DescriptorIs o.store fd (.file ino) := by
    intro fd ino hd
    have hd1 : DescriptorIs core.mem fd (.file ino) := by
      rw [hCore]; exact hd
    have hd2 : DescriptorIs inner.mem fd (.file ino) := by
      rw [hInner]; exact hd1
    have hd3 := descriptorIs_timers e1 hd2
    have hd4 := descriptorIs_phase ph1 cur1 hd3
    have hd5 := descriptorIs_seekResulting d args.arg3 hd4
    have hd6 := descriptorIs_phase ph2 curRes hd5
    have hd7 := descriptorIs_timers e2 hd6
    have hd8 : DescriptorIs (Fseek.final core mid.store) fd (.file ino) := by
      rw [hFin]; exact hd7
    exact descriptorIs_timers elapsed hd8
  exact ⟨hSpace, hTable, hFS, hPipes, hFile, hDesc⟩

private theorem stackForeignOfCut {l : Launch} {ds0 : List Decision} {H0 : HeapState}
    (cut0 : CutState l .checkpoint ds0 H0) :
    let prog := l.ok.loaded.choose
    let choice := l.ok.loaded.choose_spec.choose
    let stk := Loader.layout prog Llama2c.input l.launch choice
    stk.top = readerStackTop l ∧
    readerStackTop l ≤ AddressSpace.userAddressLimit ∧
    stk.bottom ≤ stk.top ∧
    (BitVec.ofNat 64 stk.bottom).toNat = stk.bottom ∧
    (BitVec.ofNat 64 stk.bottom, stk.top - stk.bottom) ∈ (heapEnv l).foreign ∧
    stk.bottom ≤ (readerSp l ds0 + 24 + 968 - BitVec.ofNat 64 32712).toNat ∧
    (readerSp l ds0 + 24 + 968).toNat + 56 ≤ readerStackTop l := by
  let prog := l.ok.loaded.choose
  let choice := l.ok.loaded.choose_spec.choose
  let stk := Loader.layout prog Llama2c.input l.launch choice
  have possible : choice.Possible prog := l.ok.loaded.choose_spec.choose_spec.2.1
  have topLim : stk.top ≤ AddressSpace.userAddressLimit := possible.stackBelow
  have botLe : stk.bottom ≤ stk.top := (layout_bottom_le prog Llama2c.input l.launch choice).2.2
  have botNat : (BitVec.ofNat 64 stk.bottom).toNat = stk.bottom := by
    rw [BitVec.toNat_ofNat]
    have : AddressSpace.userAddressLimit < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have memFor : (BitVec.ofNat 64 stk.bottom, stk.top - stk.bottom) ∈ (heapEnv l).foreign := by
    simp [heapEnv, prog, choice, stk]
  have layout := cut0.extra.locals.layout
  have win := cut0.extra.locals.heap.window
  have baseNat : (reg (atPrefix l ds0) .rsp + 24 + 968 - BitVec.ofNat 64 32712).toNat =
      (reg (atPrefix l ds0) .rsp + 24 + 968).toNat - 32712 := win.base
  have sb : 0x419000 ≤ (reg (atPrefix l ds0) .rsp + 24 + 968).toNat - 32712 := layout.stackBase
  obtain ⟨r, hr, rlo, rhi⟩ := layout.stackForeign
  change r ∈ ([(0x400000,0x190),(0x401000,0x11056),(0x413000,0x2de8),
    (0x416fa0,0x1220),(0x418060,0x150),(BitVec.ofNat 64 stk.bottom,stk.top-stk.bottom)] : List Range) at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; rw [baseNat] at rhi; change _ ≤ 0x400000 + 0x190 at rhi; omega
  · exfalso; rw [baseNat] at rhi; change _ ≤ 0x401000 + 0x11056 at rhi; omega
  · exfalso; rw [baseNat] at rhi; change _ ≤ 0x413000 + 0x2de8 at rhi; omega
  · exfalso; rw [baseNat] at rhi; change _ ≤ 0x416fa0 + 0x1220 at rhi; omega
  · exfalso; rw [baseNat] at rhi; change _ ≤ 0x418060 + 0x150 at rhi; omega
  · dsimp only at rlo rhi
    rw [botNat] at rlo rhi
    have hlow := win.low
    rw [baseNat] at rhi
    refine ⟨rfl, topLim, botLe, botNat, memFor, rlo, ?_⟩
    change (reg (atPrefix l ds0) .rsp + 24 + 968).toNat + 56 ≤ stk.top
    omega

private theorem sub992 (x : BitVec 64) : x = (x + 24 + 968) - BitVec.ofNat 64 992 := by bv_omega

set_option maxRecDepth 8192 in
/-- The reader chain supplies the entry frame and call witnesses. -/
theorem afterFseek {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFseekType l := by
  intro ds0 H0 fp H a v ds ds' x y t outer o rs frame pre file args regs entry post pre' ex atY noEntry store physical kernel
  obtain ⟨⟨hArgs, hMem0⟩, hReady⟩ := pre
  have hMem : a.caller.mem = x.machine.external := hMem0.symm
  have hPost : Fseek.Public.Timer.Post a o rs := fseekTimerPost_of_noFault post
  have hSurv0 := TimerReader.fseekSurvives hReady hPost
  have hSeekFields := TimerReader.seekFields hReady hPost
  obtain ⟨hSpace0, hTable0, hFS0, hPipes0, hFile0, hDesc0⟩ := fseekKernelFacts hReady hPost
  have hRspA : a.caller.rsp = readerSp l ds0 - 96 := by
    change word a.caller.args 4 = _; rw [args]; exact regs.rsp
  have hFpA : word a.caller.args 7 = fp := file
  have hSurv : Basic.Frame.Survives x.machine.external y.machine.external
      [(readerSp l ds0 - 96 - 32, 32), (fp, Musl.Stdio.fileBytes)] := by
    rw [hMem, store, hRspA, hFpA] at hSurv0
    exact hSurv0
  have hSpace : y.machine.external.currentSpace? = x.machine.external.currentSpace? := by
    rw [hMem, store] at hSpace0; exact hSpace0
  have hView : Memory.space y.machine.external = Memory.space x.machine.external :=
    congrArg (·.getD {}) hSpace
  have hTable : y.machine.external.currentFileTable? = x.machine.external.currentFileTable? := by
    rw [hMem, store] at hTable0; exact hTable0
  have hFS : y.machine.external.fileSystem = x.machine.external.fileSystem := by
    rw [hMem, store] at hFS0; exact hFS0
  have hPipes : y.machine.external.pipes = x.machine.external.pipes := by
    rw [hMem, store] at hPipes0; exact hPipes0
  have hFile : FileRep y.machine.external fp .checkpoint := by
    rw [store, file] at hFile0; exact hFile0
  have hLinks : ∀ off ∈ [104, 112], field y.machine.external fp off 64 = field x.machine.external fp off 64 := by
    rw [hMem, store, file] at hSeekFields; exact hSeekFields.2
  have hDesc : ∀ fd ino, DescriptorIs x.machine.external fd (.file ino) → DescriptorIs y.machine.external fd (.file ino) := by
    rw [hMem, store] at hDesc0; exact hDesc0
  have hPipeBytes (id : PipeId) : pipeBytes y.machine id = pipeBytes x.machine id := by
    simp only [pipeBytes, KernelData.pipe?, hPipes]
  -- Unpack `frame.files` at phase `.fileOpen fp H`
  obtain ⟨p, hJ, hB16, hHeap, hBud, hFpVal, hFpNe, hDesc3, hStdio, hStdinConsumed, hStdoutDrained, hStdinEof, hGotFdopen, hTab⟩ :=
    frame.files
  have hInvX : HeapInv (heapEnv l) x.machine.external H := frame.at_ ▸ hHeap.inv
  have hInjX : AllInjective x.machine.external := frame.statics.rodata.inj
  have hOwned : (fp, allocationBytes) ∈ H.allocs := (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.1
  have hFpLow : fp.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := file ▸ hReady.entry.file.read.1
  have hFpWithin : Within (fp, Musl.Stdio.fileBytes) (fp, allocationBytes) :=
    ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩
  -- Stack geometry from `cut0` and `frame.statics`
  obtain ⟨hTopEq, hTopLim, hBotLe, hBotNat, hStkMem, hBotLo, hTopHi⟩ := stackForeignOfCut frame.cut0
  have hWin0 := frame.cut0.extra.locals.heap.window
  have hWin0Low : 32712 ≤ (readerSp l ds0 + 24 + 968).toNat := hWin0.low
  have hWin0High : (readerSp l ds0 + 24 + 968).toNat + 56 ≤ Memory.userLimit := hWin0.high
  have hTopPtrEq : readerSp l ds0 = (readerSp l ds0 + 24 + 968) - BitVec.ofNat 64 992 := sub992 (readerSp l ds0)
  have hSp0Nat : (readerSp l ds0).toNat = (readerSp l ds0 + 24 + 968).toNat - 992 :=
    (congrArg BitVec.toNat hTopPtrEq).trans (hWin0.at_ (k := 992) (by decide))
  have hFloor : 0x419000 + 2304 ≤ (readerSp l ds0).toNat := frame.statics.floor
  have hTopSp : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
  have hUserLim : AddressSpace.userAddressLimit < Memory.userLimit := by decide
  have hSp48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [show (48 : BitVec 64) = BitVec.ofNat 64 48 from rfl]
    exact rsp_sub_toNat (by omega)
  have hSp96 : (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 := by
    rw [show (96 : BitVec 64) = BitVec.ofNat 64 96 from rfl]
    exact rsp_sub_toNat (by omega)
  have hSp128 : (readerSp l ds0 - 96 - 32).toNat = (readerSp l ds0).toNat - 128 := by
    rw [show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, rsp_sub_toNat (by rw [hSp96]; omega), hSp96]
    omega
  have hStkWLow : (readerSp l ds0 - 96 - 32).toNat + 32 ≤ Memory.userLimit := by omega
  have hWin0Base : (readerSp l ds0 + 24 + 968 - BitVec.ofNat 64 32712).toNat =
      (readerSp l ds0 + 24 + 968).toNat - 32712 := hWin0.base
  -- Static read preservation for any range in `.rodata` or `.data/.bss`
  have hStaticApart {q : BitVec 64} {n : Nat}
      (hReg : (0x413000 ≤ q.toNat ∧ q.toNat + n ≤ 0x415de8) ∨ (0x416fa0 ≤ q.toNat ∧ q.toNat + n ≤ 0x4181c0)) :
      ∀ w ∈ [(readerSp l ds0 - 96 - 32, 32), (fp, Musl.Stdio.fileBytes)], Apart x.machine.external q n w.1 w.2 := by
    have hqLow : q.toNat + n ≤ Memory.userLimit := by
      unfold Memory.userLimit; rcases hReg with ⟨_, hi⟩ | ⟨_, hi⟩ <;> omega
    have hFor : FileHeap.Foreign (heapEnv l) q n := by
      rcases hReg with ⟨lo, hi⟩ | ⟨lo, hi⟩
      · exact ⟨(0x413000, 0x2de8), by simp [heapEnv], lo, by change q.toNat + n ≤ 0x413000 + 0x2de8; omega⟩
      · exact ⟨(0x416fa0, 0x1220), by simp [heapEnv], lo, by change q.toNat + n ≤ 0x416fa0 + 0x1220; omega⟩
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · apply hInjX.apart hqLow hStkWLow
      left; dsimp only; rw [hSp128]
      rcases hReg with ⟨_, hi⟩ | ⟨_, hi⟩ <;> omega
    · apply hInjX.apart hqLow hFpLow
      have hDis := (alloc_foreign hInvX hOwned hFor).symm
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hFpWithin hDis
  have hStaticLoad {q : BitVec 64} {bits : Nat}
      (rd : Readable x.machine.external q (bits / 8))
      (hReg : (0x413000 ≤ q.toNat ∧ q.toNat + bits / 8 ≤ 0x415de8) ∨
        (0x416fa0 ≤ q.toNat ∧ q.toNat + bits / 8 ≤ 0x4181c0)) :
      memLoad y.machine.external q bits = memLoad x.machine.external q bits :=
    hSurv.load (Basic.Frame.Mapped.of_readable rd) (hStaticApart hReg)
  have hStaticByte {q : BitVec 64}
      (rd : Readable x.machine.external q 1)
      (hReg : (0x413000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x415de8) ∨
        (0x416fa0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x4181c0)) :
      memByte y.machine.external q = memByte x.machine.external q := by
    have hm : (Memory.space x.machine.external).mappingAt? q.toNat ≠ none := by
      have := (Basic.Frame.Mapped.of_readable rd).2 0 (by decide)
      simpa using this
    exact hSurv.bytes q (by have := rd.1; omega) hm (hStaticApart hReg)
  have hRd {q : BitVec 64} {n : Nat} (rd : Readable x.machine.external q n) :
      Readable y.machine.external q n := ⟨rd.1, Accessible.of_space' hView rd.2⟩
  have hWr {q : BitVec 64} {n : Nat} (wr : Writable Img.code x.machine.external q n) :
      Writable Img.code y.machine.external q n :=
    ⟨wr.1, Accessible.of_space' hView wr.2.1, fun b hb => Apart.of_space' hView (wr.2.2 b hb)⟩
  -- 1. `ReaderKept`
  have hKept : ReaderKept l ds0 y.machine.external := by
    intro addr hp hm
    obtain ⟨hMapX, hByteX⟩ := frame.kept addr hp hm
    have hmX : (Memory.space x.machine.external).mappingAt? addr.toNat ≠ none := hMapX ▸ hm
    have hAddrLow : addr.toNat + 1 ≤ Memory.userLimit := by
      have := hp.2.1; omega
    have hAddrFor : FileHeap.Foreign (heapEnv l) addr 1 := by
      refine ⟨_, hStkMem, ?_, ?_⟩
      · rw [hBotNat]; rw [hWin0Base] at hBotLo; have := hp.1; omega
      · rw [hBotNat]; rw [hTopEq] at hBotLe ⊢; have := hp.2.1; omega
    have hApart : ∀ w ∈ [(readerSp l ds0 - 96 - 32, 32), (fp, Musl.Stdio.fileBytes)],
        Apart x.machine.external addr 1 w.1 w.2 := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · apply hInjX.apart hAddrLow hStkWLow
        right; dsimp only; rw [hSp128]; have := hp.1; omega
      · apply hInjX.apart hAddrLow hFpLow
        have hDis := (alloc_foreign hInvX hOwned hAddrFor).symm
        exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hFpWithin hDis
    exact ⟨(hSurv.mapping addr (by omega) hmX hApart).trans hMapX,
      (hSurv.bytes addr (by omega) hmX hApart).trans hByteX⟩
  -- 2. `HeapAt l ds' H`
  have hOffStk : OffHeapRange H (readerSp l ds0 - 96 - 32, 32) := by
    have hWinWithin : Within (readerSp l ds0 - 96 - 32, 32)
        (windowRange (readerSp l ds0 + 24 + 968) 32712 56) := by
      unfold Within windowRange; dsimp only
      rw [hSp128, hWin0Base]; omega
    have hStkFor : FileHeap.Foreign (heapEnv l) (readerSp l ds0 - 96 - 32) 32 := by
      obtain ⟨r, hr, lo, hi⟩ := frame.cut0.extra.locals.layout.stackForeign
      exact ⟨r, hr, Nat.le_trans lo hWinWithin.1, Nat.le_trans hWinWithin.2 hi⟩
    have hStackOff0 := frame.cut0.extra.locals.heap.stackOff
    refine ⟨hStkWLow, fun r hr => ?_, ?_, fun f hf => ?_⟩
    · obtain ⟨fx, hfx, lo, hi⟩ := hStkFor
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ (hInvX.1.regionsForeign r hr fx hfx)
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWinWithin hStackOff0.ctx
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWinWithin (hStackOff0.statics f hf)
  have hInvY : HeapInv (heapEnv l) y.machine.external H := by
    refine ⟨hInvX.1, ⟨?_, fun r hr rw_ => ⟨hRd (hInvX.2.1.rw r hr rw_).1, hWr (hInvX.2.1.rw r hr rw_).2⟩,
      ⟨hRd hInvX.2.1.ctxRW.1, hWr hInvX.2.1.ctxRW.2⟩⟩, ?_⟩
    · intro f hf
      obtain ⟨rd, held⟩ := hInvX.2.1.fields f hf
      have hWidth : 8 * f.width / 8 = f.width := by omega
      have hAp : ∀ w ∈ [(readerSp l ds0 - 96 - 32, 32), (fp, Musl.Stdio.fileBytes)],
          Apart x.machine.external f.addr f.width w.1 w.2 := by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hInjX.apart rd.1 hStkWLow (fieldApart hInvX.1.layout hOffStk hf)
        · exact hInjX.apart rd.1 hFpLow (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hFpWithin
            (hInvX.1.allocsApart (fp, allocationBytes) hOwned f hf).symm)
      refine ⟨hRd rd, ?_⟩
      exact (hSurv.load (n := 8 * f.width) (by rw [hWidth]; exact Basic.Frame.Mapped.of_readable rd)
        (by rw [hWidth]; exact hAp)).trans held
    · refine ⟨hView ▸ hInvX.2.2.budget, ?_, ?_, ?_, ?_⟩
      · intro r hr z lo hi pg off loc
        rw [hView] at loc; rw [hFS]
        exact hInvX.2.2.noFile r hr z lo hi pg off loc
      · intro r hr z lo hi
        rw [hView]; exact hInvX.2.2.regionsAnon r hr z lo hi
      · intro r hr
        exact ⟨(hInvX.2.2.foreignMapped r hr).1, fun i hi => hView ▸ (hInvX.2.2.foreignMapped r hr).2 i hi⟩
      · intro sp hit
        rw [hSpace] at hit; exact hInvX.2.2.brk sp hit
  have hHeapY : HeapAt l ds' H := by
    obtain ⟨turns, rfl⟩ := pre'
    obtain ⟨fixed, encodes, hist⟩ := hHeap.history
    exact ⟨atY.symm ▸ hInvY, hHeap.base,
      ⟨fixed, encodes, hist.travel turns (OrdinaryTravel.noReturn noEntry frame.outside.noCrossing)⟩⟩
  -- 3. `PipeStdioInv` and `ReaderFiles`
  have hFieldStatic {q : Ptr} {kind : Musl.Stdio.FileKind} (rep : FileRep x.machine.external q kind)
      (hLo : 0x416fa0 ≤ q.toNat) (hHi : q.toNat + Musl.Stdio.fileBytes ≤ 0x4181c0)
      (off bits : Nat) (fit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field y.machine.external q off bits = field x.machine.external q off bits := by
    have hAddr : (q + BitVec.ofNat 64 off).toNat = q.toNat + off := by
      have := rep.readable.1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold Memory.userLimit at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have rd : Readable x.machine.external (q + BitVec.ofNat 64 off) (bits / 8) :=
      rep.readable.sub (by rw [hAddr]; omega) (by rw [hAddr]; omega)
    exact hStaticLoad rd (.inr ⟨by rw [hAddr]; omega, by rw [hAddr]; omega⟩)
  have hStaticIn : FileRep y.machine.external Musl.Stdio.stdin .stdin :=
    hStdio.staticIn.ofFields hView (hFieldStatic hStdio.staticIn (by decide) (by decide))
  have hStaticOut : FileRep y.machine.external stdout .stdout :=
    hStdio.staticOut.ofFields hView (hFieldStatic hStdio.staticOut (by decide) (by decide))
  have hStaticErr : FileRep y.machine.external stderr .stderr :=
    hStdio.staticErr.ofFields hView (hFieldStatic hStdio.staticErr (by decide) (by decide))
  have hFieldIn := hFieldStatic hStdio.staticIn (by decide) (by decide)
  have hFieldOut := hFieldStatic hStdio.staticOut (by decide) (by decide)
  have hFieldErr := hFieldStatic hStdio.staticErr (by decide) (by decide)
  have hOut40 : memLoad y.machine.external (0x417220 + 40) 64 = memLoad x.machine.external (0x417220 + 40) 64 :=
    hFieldOut 40 64 (by decide)
  have hOut56 : memLoad y.machine.external (0x417220 + 56) 64 = memLoad x.machine.external (0x417220 + 56) 64 :=
    hFieldOut 56 64 (by decide)
  have hErr40 : memLoad y.machine.external (0x417020 + 40) 64 = memLoad x.machine.external (0x417020 + 40) 64 :=
    hFieldErr 40 64 (by decide)
  have hErr56 : memLoad y.machine.external (0x417020 + 56) 64 = memLoad x.machine.external (0x417020 + 56) 64 :=
    hFieldErr 56 64 (by decide)
  have hDesc3Y : DescriptorIs y.machine.external 3 (.file l.ports.model) := hDesc 3 l.ports.model hDesc3
  have hHeadEq : memLoad y.machine.external 0x4177c0 64 = memLoad x.machine.external 0x4177c0 64 :=
    hStaticLoad hStdio.listHead.1 (.inr (by decide))
  have hStdioY : PipeStdioInv l (FileHeap.owns H) [⟨fp, .checkpoint⟩] y.machine := by
    refine {
      staticIn := hStaticIn
      staticOut := hStaticOut
      staticErr := hStaticErr
      references := fun pair hp => by
        obtain ⟨rd, eq⟩ := hStdio.references pair hp
        have hReg : 0x416fa0 ≤ pair.1.toNat ∧ pair.1.toNat + 8 ≤ 0x4181c0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact ⟨hRd rd, (hStaticLoad rd (.inr hReg)).trans eq⟩
      pipes := physical.2
      stderrLbf := (hFieldErr 144 32 (by decide)).trans hStdio.stderrLbf
      noThreads := ⟨hRd hStdio.noThreads.1, (hStaticLoad hStdio.noThreads.1 (.inr (by decide))).trans hStdio.noThreads.2⟩
      needLocks := ⟨hRd hStdio.needLocks.1, (hStaticLoad hStdio.needLocks.1 (.inr (by decide))).trans hStdio.needLocks.2⟩
      listLock := ⟨hRd hStdio.listLock.1, (hStaticLoad hStdio.listLock.1 (.inr (by decide))).trans hStdio.listLock.2⟩
      listHead := ⟨hRd hStdio.listHead.1, hWr hStdio.listHead.2⟩
      links := by
        obtain ⟨hH, hPrev, hNext⟩ := hStdio.links
        refine ⟨hHeadEq.trans hH, (hLinks 104 (by decide)).trans hPrev, (hLinks 112 (by decide)).trans hNext⟩
      distinct := hStdio.distinct
      kinds := hStdio.kinds
      two := hStdio.two
      heapFiles := fun f hf => by
        obtain rfl := List.mem_singleton.mp hf
        exact ⟨.inl rfl, hOwned, hFile, hDesc3Y⟩
      slotsApart := fun f hf g hg ne => Apart.of_space' hView (hStdio.slotsApart f hf g hg ne)
      staticApart := fun f hf r hr => Apart.of_space' hView (hStdio.staticApart f hf r hr)
      input := by
        obtain ⟨n, buffered, hBuf, hRem⟩ := hStdio.input
        have hP8 := hFieldIn 8 64 (by decide)
        have hP16 := hFieldIn 16 64 (by decide)
        refine ⟨n, buffered, ⟨?_, ?_, ?_⟩, by rw [hPipeBytes]; exact hRem⟩
        · rw [hP8, hP16]; exact hBuf.extent
        · intro hne; rw [hP8]; exact hRd (hBuf.readable hne)
        · intro i hi
          rw [hP8]
          have hne : buffered ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hRdBuf := hBuf.readable hne
          have hRb := hStdio.staticIn.readBounds
          have hInRng : 0x416fa0 ≤ (field x.machine.external Musl.Stdio.stdin 8 64 + BitVec.ofNat 64 i).toNat ∧
              (field x.machine.external Musl.Stdio.stdin 8 64 + BitVec.ofNat 64 i).toNat + 1 ≤ 0x4181c0 := by
            rcases hRb with ⟨hz8, hz16⟩ | ⟨lo, midLe, hiLe⟩
            · have := hBuf.extent; rw [hz8, hz16] at this; omega
            · have hAddr := toNat_add_ofNat hRdBuf.1 hi
              have := hBuf.extent
              have hBufNat : (0x4177e8 : Ptr).toNat = 0x4177e8 := by decide
              change (0x4177e8 : Ptr).toNat ≤ _ at lo
              change _ ≤ (0x4177e8 : Ptr).toNat + 1024 at hiLe
              rw [hBufNat] at lo hiLe
              rw [hAddr]; omega
          have hRdI : Readable x.machine.external (field x.machine.external Musl.Stdio.stdin 8 64 + BitVec.ofNat 64 i) 1 :=
            hRdBuf.sub (by rw [toNat_add_ofNat hRdBuf.1 hi]; omega)
              (by rw [toNat_add_ofNat hRdBuf.1 hi]; omega)
          exact (hStaticLoad hRdI (.inr hInRng)).trans (hBuf.bytes i hi)
      budget := by
        have hB := hStdio.budget
        unfold CutCharge stdoutPending stderrPending filePending at hB ⊢
        rw [hPipeBytes, hOut40, hOut56, hErr40, hErr56]
        exact hB
    }
  have hGotFdopenY : memLoad y.machine.external 0x416fd8 64 = 0x40ef2c := by
    have hRdGot : Readable x.machine.external 0x416fd8 8 := by
      have hRd0 := (hStdio.references (0x416fd0, stdout) (by decide)).1
      refine ⟨by decide, fun i hi => ?_⟩
      obtain ⟨mp, found, perm⟩ := hRd0.2 0 (by decide)
      refine ⟨mp, ?_, perm⟩
      change (Memory.space x.machine.external).mapping? ((0x416fd8 + i) / 4096) = some mp
      change (Memory.space x.machine.external).mapping? (0x416fd0 / 4096) = some mp at found
      rw [show (0x416fd8 + i) / 4096 = 0x416fd0 / 4096 by omega]; exact found
    exact (hStaticLoad hRdGot (.inr (by decide))).trans hGotFdopen
  have hFilesY : ReaderFiles l H0 (.fileOpen fp H) ds' y.machine := by
    refine ⟨p, hJ, hB16, hHeapY, hBud, hFpVal, hFpNe, hDesc3Y, hStdioY, ?_, ?_, ?_, hGotFdopenY, ?_⟩
    · unfold ExitFile.consumed; rw [hFieldIn 8 64 (by decide), hFieldIn 16 64 (by decide)]; exact hStdinConsumed
    · unfold ExitFile.drained; rw [hFieldOut 40 64 (by decide), hFieldOut 56 64 (by decide)]; exact hStdoutDrained
    · intro hEof; rw [hFieldIn 0 32 (by decide)] at hEof; rw [hPipeBytes]; exact hStdinEof hEof
    · obtain ⟨tbl, hSel, hEmpty⟩ := hTab
      exact ⟨tbl, hTable.trans hSel, hEmpty⟩
  -- 4. `ReaderStatics`
  have hStaticsY : ReaderStatics l ds0 y.machine := by
    refine {
      stderrPtr := ⟨hRd frame.statics.stderrPtr.1,
        (hStaticLoad frame.statics.stderrPtr.1 (.inr (by decide))).trans frame.statics.stderrPtr.2⟩
      errnoWrite := hWr frame.statics.errnoWrite
      tls := ⟨hRd frame.statics.tls.1,
        (hStaticLoad frame.statics.tls.1 (.inr (by decide))).trans frame.statics.tls.2⟩
      noOutput := by
        refine ⟨(hPipeBytes l.ports.sink).trans frame.statics.noOutput.sink, ?_, ?_⟩
        · unfold stdoutPending filePending
          rw [hOut40, hOut56]
          exact frame.statics.noOutput.stdout
        · unfold stderrPending filePending
          rw [hErr40, hErr56]
          exact frame.statics.noOutput.stderr
      rodata := ⟨fun q n lo hi => hRd (frame.statics.rodata.access q n lo hi),
        fun q lo hi => (hStaticByte (frame.statics.rodata.access q 1 lo (by omega)) (.inl ⟨lo, by omega⟩)).trans
          (frame.statics.rodata.byte q lo hi),
        frame.statics.rodata.inj.of_space hView⟩
      zero := by rw [hView]; exact frame.statics.zero
      mainWindow := frame.statics.mainWindow.of_space hView
      floor := frame.statics.floor
      align := frame.statics.align
      top := frame.statics.top
    }
  exact ⟨frame.ex0, frame.cut0, frame.here0, frame.prefix_.trans pre', ex, atY,
    frame.outside.travel pre' noEntry, hKept, hFilesY, hStaticsY, kernel, physical,
    frame.allocationsAfterNoEntry pre' noEntry⟩

end ProvableZdr.Llama2c.Parts.Checkpoint

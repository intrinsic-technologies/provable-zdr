import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites.Call
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileMalloc
import ProvableZdr.Llama2c.Musl.Stdio.FcloseDescriptor
import ProvableZdr.Llama2c.Musl.Stdio.FcloseRetained
import ProvableZdr.Llama2c.Musl.Stdio.FcloseKernel
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Mallocng.ScratchDepth.Interior Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

private theorem toldFile' {l p pages above α obs base acc out}
    (seen : ToldAt (l := l) (α := α) p pages above obs base acc out) :
    word out.values 3 = word p.mid.values 0 := by
  obtain ⟨n, o, r, c, tell, _, _, opened, nz, first, walk, _, _, _, _, _, told, _⟩ := seen
  obtain ⟨_, d, group, _, _, reads, it, _, fread, route, _⟩ := walk
  obtain ⟨w, args, seek, mid, tArgs, test, _, move, callee, _, sought, callTell, tcallee⟩ := route
  obtain ⟨w₀, test₀, firstMove, _⟩ := first
  have firstFp : Fread.fp c = word o.values 0 :=
    firstMove.2.2.2.1.trans (congrArg (Value.get 64) (test₀.get 0 (by decide) (by decide)))
  have bx : word w 3 = Fread.fp d := (congrArg (Value.get 64) (test.get 3 (by decide) (by decide))).trans
    ((TimerItem.returnedABI fread).1.2.2.1.trans it.rbx)
  have seekBx : word seek.caller.args 3 = word w 3 := callee ▸
    congrArg (Value.get 64) (move.2.2.2.2.get 3 (by decide) (by decide))
  have tellBx : word tell.caller.args 3 = word mid.values 3 := tcallee ▸
    congrArg (Value.get 64) (callTell.2.2.get 3 (by decide) (by decide))
  exact told.1.1.2.2.1.trans (tellBx.trans (sought.1.1.2.2.1.trans (seekBx.trans
    (bx.trans (reads.space.2.2.trans (firstFp.trans (opened.same.trans opened.initialized.1.symm)))))))

private theorem keptPipes {m k : KernelData} {W} (fr : KeptBytes m k W) : k.pipes = m.pipes := by
  obtain ⟨_, rfl⟩ := fr.eq; rfl

private theorem timerPipes {m k : KernelData} (el : TimersExpired m k) : k.pipes = m.pipes := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem phasePipes {a b : KernelData} {t} (e : PhaseChanged a b t) : b.pipes = a.pipes := by
  obtain ⟨_, _, _, _, _, rfl⟩ := e; rfl

private theorem phaseOpenFiles {a b : KernelData} {t} (e : PhaseChanged a b t) : b.openFiles = a.openFiles := by
  obtain ⟨_, _, _, _, _, rfl⟩ := e; rfl

private theorem closeOutcomePipe {k dst : KernelData} {args : RawArguments} {inode : FileId}
    (eff : CloseOutcome k args 0 dst) (nk : NoKvm k)
    (live : DescriptorIs k (args.arg1.setWidth 32).toNat (.file inode))
    {id q} (found : dst.pipe? id = some q) :
    k.pipe? id = some q := by
  obtain ⟨t, e, op, tab, atFd, opened, target⟩ := live
  generalize hraw : (0 : Ptr) = raw at eff
  cases eff with
  | badf => contradiction
  | @closed task actual erased current selected selectedFd _ _ =>
    have tabEq := Option.some.inj (selected.symm.trans tab)
    subst actual
    have entryEq := Option.some.inj (selectedFd.symm.trans atFd)
    subst erased
    let cl := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have safe : NoKvm cl := ⟨nk.files, nk.vms⟩
    have seen : cl.openFiles.openFiles.get? e.openFileId = some op := opened
    change (if cl.openFileHeld e.openFileId then cl else releasedFileResources cl e.openFileId).pipe? id = some q at found
    split at found
    · exact found
    · simp only [releasedFileResources, releaseDriver_noKvm safe e.openFileId, seen, target, OpenTarget.testPipe,
        KernelData.dropUnopenedPipes, KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter'] at found
      exact (Option.filter_eq_some_iff.mp found).1

theorem fclosePipe {a tid o rs} (ready : Fclose.Timer.Ready a)
    (post : Fclose.Timer.Outcome a tid o rs) {id q} (found : o.store.pipe? id = some q) :
    a.caller.mem.pipe? id = some q := by
  obtain ⟨_, _, _, mid, records, _, _, inner, result, H', _, closed, hook, heap, late, _, _, _, _⟩ := post
  obtain ⟨f, cb, flush, close, _, cpost⟩ := closed.calls
  obtain ⟨start, nominal, beforeTimer, core, afterTimer, eqMid⟩ := cpost
  obtain ⟨_, _, before, ans, id', args, k', m, _, cur, phase, _, arg, _, eff, back, _, _, _, _, _, nomStore, _, _⟩ := core
  have cready := ready.close f cb flush close
  have first := phase.current.symm.trans cur
  have frSpill := Close.spillFrame cb
  obtain ⟨_, eqSpill⟩ := frSpill.eq
  have ttl : before.external.currentFileTable? = cb.mem.currentFileTable? :=
    (Close.phase_table phase first).trans ((expiredSelection beforeTimer).1.trans (by rw [eqSpill]; rfl))
  have num : args.arg1.setWidth 32 = (a.cb cb).fd := by
    rw [arg]; rcases cready.allowed with h | h <;> rw [h] <;> rfl
  have liveBefore : DescriptorIs before.external (args.arg1.setWidth 32).toNat (.file (a.cb cb).file) := by
    rw [num]
    obtain ⟨tab, entry, op, sel, atFd, seen, tgt⟩ := cready.live
    refine ⟨tab, entry, op, ttl.trans sel, atFd, ?_, tgt⟩
    rw [phaseOpenFiles phase]
    exact expiredRegular beforeTimer (by rw [eqSpill]; exact seen) tgt
  have nkBefore : NoKvm before.external :=
    phase.noKvm (expiredNoKvm beforeTimer (by rw [eqSpill]; exact ⟨cready.kvm.files, cready.kvm.vms⟩))
  obtain ⟨_, frRel⟩ := Fclose.releaseFrame hook
  have hNom : nominal.store.pipes = m.pipes := by
    rw [nomStore]; exact keptPipes (KeptBytes.store m (cb.rsp - 16) (0x40ef27 : Ptr))
  have afterPipes : o.store.pipes = k'.pipes :=
    (timerPipes late).trans (heap.frame.pipes.trans ((keptPipes frRel).trans
      ((timerPipes afterTimer).trans (hNom.trans (phasePipes back)))))
  have beforePipes : before.external.pipes = a.caller.mem.pipes :=
    (phasePipes phase).trans ((timerPipes beforeTimer).trans ((keptPipes frSpill).trans
      (keptPipes (Fclose.flushFrame flush close))))
  have atK : k'.pipe? id = some q := by unfold KernelData.pipe? at found ⊢; rwa [afterPipes] at found
  have atBefore := closeOutcomePipe eff nkBefore liveBefore atK
  unfold KernelData.pipe? at atBefore ⊢; rwa [beforePipes] at atBefore

private theorem closeCallbackMem {a : Close.Activation} {mid rs}
    (post : Close.timerSpec.post a mid rs) :
    Memory.space mid.store = Memory.space a.caller.mem ∧
      ∀ (addr : Ptr) bits, addr.toNat + bits / 8 ≤ Memory.userLimit →
        Apart a.caller.mem addr (bits / 8) (a.caller.rsp - 16) 8 →
        memLoad mid.store addr bits = memLoad a.caller.mem addr bits := by
  obtain ⟨start, nominal, beforeTimer, core, afterTimer, _⟩ := post
  obtain ⟨_, _, before, _, _, _, _, m, _, cur, phase, _, _, _, _, _, _, _, _, mSp, mBk, nomStore, _, _⟩ := core
  have init := Close.spillFrame a.caller
  have phMem := phase.memory (phase.current.symm.trans cur)
  have spEq : m.currentSpace? = (Close.saved a.caller).currentSpace? :=
    mSp.trans (phMem.1.trans beforeTimer.memory.1)
  have bkEq : m.backing = (Close.saved a.caller).backing :=
    mBk.trans (phMem.2.trans beforeTimer.memory.2.1)
  have viewM : Memory.space m = Memory.space a.caller.mem :=
    (congrArg (·.getD {}) spEq).trans init.space
  have last : KeptBytes m nominal.store [(a.caller.rsp - 16, 8)] :=
    nomStore ▸ KeptBytes.store m (a.caller.rsp - 16) (0x40ef27 : Ptr)
  have viewNom : Memory.space nominal.store = Memory.space a.caller.mem :=
    last.space.trans viewM
  refine ⟨(congrArg (·.getD {}) afterTimer.memory.1).trans viewNom, ?_⟩
  intro addr bits low apart
  apply (Musl.memLoad_of_memory afterTimer.memory.1 afterTimer.memory.2.1 addr bits).trans
  apply (last.load low (fun r hr => List.mem_singleton.mp hr ▸ Apart.of_space' viewM apart)).trans
  exact (Musl.memLoad_of_memory spEq bkEq addr bits).trans
    (init.load low (fun r hr => List.mem_singleton.mp hr ▸ apart))

private theorem block16Ctrl {l : Launch} {x : State image} {v k}
    (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) v k [])) :
    (argsOf (LinuxUser.Machine.ThreadContext.capture x.machine))[39] = v[39] := by
  rw [argsOf_get, LinuxUserProofs.VM.Reg.ofContext_capture]
  exact ((running_relation ag run).boundary.at_knows 39 39 (by
    change (39, 39) ∈ entryMap (Fn.read_checkpoint.live 16); decide +kernel)).2.symm

private theorem block17Ctrl {l : Launch} {x : State image} {v k}
    (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (block 17 (Fn.read_checkpoint.b17 place_read_checkpoint) v k [])) :
    (argsOf (LinuxUser.Machine.ThreadContext.capture x.machine))[39] = v[39] := by
  rw [argsOf_get, LinuxUserProofs.VM.Reg.ofContext_capture]
  exact ((running_relation ag run).boundary.at_knows 39 39 (by
    change (39, 39) ∈ entryMap (Fn.read_checkpoint.live 17); decide +kernel)).2.symm

private theorem foreignReadableOfWF {E : HeapEnv} {c : HeapCall} {o H' depth request}
    (hE : c.E = E) (wfIn : HeapWF E c.H) (post : HeapPost c o H' depth request)
    {p : Ptr} {n : Nat} (f : FileHeap.Foreign E p n) (rd : Readable c.call.mem p n) :
    Readable o.store p n := by
  subst hE
  obtain ⟨fx, hfx, flo, fhi⟩ := f
  refine ⟨rd.1, fun i hi => ?_⟩
  have addr := toNat_add_ofNat rd.1 hi
  have off : OffHeap c.H H' (p + BitVec.ofNat 64 i).toNat := by
    intro r hr inside
    have sep := (List.mem_append.mp hr).elim
      (fun h => wfIn.regionsForeign r h fx hfx)
      (fun h => post.inv.1.regionsForeign r h fx hfx)
    change r.base.toNat + r.len ≤ fx.1.toNat ∨ fx.1.toNat + fx.2 ≤ r.base.toNat at sep
    rw [addr] at inside
    omega
  have mp := post.frame.mappings (p + BitVec.ofNat 64 i).toNat off
  rw [addr] at mp
  obtain ⟨m, found, perm⟩ := rd.2 i hi
  exact ⟨m, by rw [mp]; exact found, perm⟩

private theorem foreignLoadOfWF {E : HeapEnv} {c : HeapCall} {o H' depth request}
    (hE : c.E = E) (wfIn : HeapWF E c.H) (post : HeapPost c o H' depth request)
    (tpEq : c.tp = 0x418078) (floor : 0x4180ac ≤ (scratchBase c depth).toNat)
    {p : Ptr} {bits : Nat} (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + bits / 8 ≤ 0x4180ac)
    (inData : (0x416fa0, 0x1220) ∈ E.foreign)
    (gapCtx : NumDisjoint (p, bits / 8) (ctxAddr, ctxSize))
    (rd : Readable c.call.mem p (bits / 8)) :
    memLoad o.store p bits = memLoad c.call.mem p bits := by
  subst hE
  apply memLoad_congr
  intro i hi'
  have addr := toNat_add_ofNat rd.1 hi'
  apply post.frame.bytes
  · rw [addr]; have := rd.1; omega
  · intro r hr inside
    have sep := (List.mem_append.mp hr).elim
      (fun h => wfIn.regionsForeign r h (0x416fa0, 0x1220) inData)
      (fun h => post.inv.1.regionsForeign r h (0x416fa0, 0x1220) inData)
    change r.base.toNat + r.len ≤ 0x416fa0 ∨ 0x416fa0 + 0x1220 ≤ r.base.toNat at sep
    rw [addr] at inside
    omega
  · intro w member
    simp only [ownWrites, scratch, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · change ¬ (ctxAddr.toNat ≤ _ ∧ _ < ctxAddr.toNat + ctxSize)
      rw [addr]
      change p.toNat + bits / 8 ≤ ctxAddr.toNat ∨ ctxAddr.toNat + ctxSize ≤ p.toNat at gapCtx
      omega
    · change ¬ ((errnoAddr c.tp).toNat ≤ _ ∧ _ < (errnoAddr c.tp).toNat + 4)
      rw [addr, tpEq]
      change ¬ (0x4180ac ≤ p.toNat + i ∧ p.toNat + i < 0x4180ac + 4)
      omega
    · change ¬ ((scratchBase c depth).toNat ≤ _ ∧ _ < (scratchBase c depth).toNat + depth)
      rw [addr]; omega

private theorem fcloseFlushApart {c f : Call} {rsp fp : Ptr}
    (hSp : c.rsp = rsp) (hFp : Fclose.fp c = fp)
    (hLow : 56 ≤ rsp.toNat) (hHigh : rsp.toNat ≤ Memory.userLimit)
    (fpLow : fp.toNat + allocationBytes ≤ Memory.userLimit)
    (inj : AllInjective c.mem)
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    {p : Ptr} {n : Nat} (pLow : p.toNat + n ≤ Memory.userLimit)
    (offStack : p.toNat + n ≤ rsp.toNat - 56 ∨ rsp.toNat ≤ p.toNat)
    (offFile : NumDisjoint (p, n) (fp, allocationBytes)) :
    ∀ r ∈ Fclose.flushRanges c f, Apart c.mem p n r.1 r.2 := by
  have fSp : f.rsp = rsp - 32 := by
    rw [flush.sp, ← hSp]; unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
  have fFp : Fflush.fp f = fp := flush.file.trans hFp
  have subNat {k : Nat} (hk : k ≤ 56) : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := by
    have hk' : (BitVec.ofNat 64 k).toNat = k := by simp [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hk']
  have slotApart {k : Nat} (hk1 : 8 ≤ k) (hk2 : k ≤ 56) :
      Apart c.mem p n (rsp - BitVec.ofNat 64 k) 8 := by
    apply inj.apart pLow (by rw [subNat hk2]; omega)
    unfold NumDisjoint; dsimp only; rw [subNat hk2]; omega
  have hAlloc : 64 ≤ allocationBytes := by decide
  intro r hr
  simp only [Fclose.flushRanges, StackWords.ranges, Fflush.spills, Fflush.clearWrites,
    List.map, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- c slot 1: rsp - 8
    have eq : StackWords.slot c (1 : Fflush.Slot) = rsp - 8 := by rw [← hSp]; unfold StackWords.slot; dsimp
    rw [eq]; exact slotApart (by decide) (by decide)
  · -- c slot 2: rsp - 16
    have eq : StackWords.slot c (2 : Fflush.Slot) = rsp - 16 := by rw [← hSp]; unfold StackWords.slot; dsimp
    rw [eq]; exact slotApart (by decide) (by decide)
  · -- c slot 3: rsp - 24
    have eq : StackWords.slot c (3 : Fflush.Slot) = rsp - 24 := by rw [← hSp]; unfold StackWords.slot; dsimp; bv_omega
    rw [eq]; exact slotApart (by decide) (by decide)
  · -- childSlot c: rsp - 32
    have eq : Fclose.childSlot c = rsp - 32 := by rw [← hSp]; unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
    rw [eq]; exact slotApart (by decide) (by decide)
  · -- f slot 1: rsp - 40
    have eq : StackWords.slot f (1 : Fflush.Slot) = rsp - 40 := by unfold StackWords.slot; rw [fSp]; dsimp; bv_omega
    rw [eq]; exact slotApart (by decide) (by decide)
  · -- f slot 2: rsp - 48
    have eq : StackWords.slot f (2 : Fflush.Slot) = rsp - 48 := by unfold StackWords.slot; rw [fSp]; dsimp; bv_omega
    rw [eq]; exact slotApart (by decide) (by decide)
  · -- f slot 3: rsp - 56
    have eq : StackWords.slot f (3 : Fflush.Slot) = rsp - 56 := by unfold StackWords.slot; rw [fSp]; dsimp; bv_omega
    rw [eq]; exact slotApart (by decide) (by decide)
  · -- fp + 56, 8
    rw [fFp]
    have a56 : (fp + 56).toNat = fp.toNat + 56 := toNat_add_ofNat fpLow (by decide : 56 < allocationBytes)
    apply inj.apart pLow (by dsimp only; rw [a56]; omega)
    unfold NumDisjoint at offFile ⊢; dsimp only at offFile ⊢; rw [a56]; omega
  · -- fp + 32, 16
    rw [fFp]
    have a32 : (fp + 32).toNat = fp.toNat + 32 := toNat_add_ofNat fpLow (by decide : 32 < allocationBytes)
    apply inj.apart pLow (by dsimp only; rw [a32]; omega)
    unfold NumDisjoint at offFile ⊢; dsimp only at offFile ⊢; rw [a32]; omega
  · -- fp + 8, 16
    rw [fFp]
    have a8 : (fp + 8).toNat = fp.toNat + 8 := toNat_add_ofNat fpLow (by decide : 8 < allocationBytes)
    apply inj.apart pLow (by dsimp only; rw [a8]; omega)
    unfold NumDisjoint at offFile ⊢; dsimp only at offFile ⊢; rw [a8]; omega
  · -- childSlot c: rsp - 32
    have eq : Fclose.childSlot c = rsp - 32 := by rw [← hSp]; unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
    rw [eq]; exact slotApart (by decide) (by decide)

private theorem fcloseReleaseApart {c : Call} {rsp : Ptr}
    (hSp : c.rsp = rsp) (hLow : 56 ≤ rsp.toNat) (hHigh : rsp.toNat ≤ Memory.userLimit)
    (inj : AllInjective c.mem)
    {p : Ptr} {n : Nat} (pLow : p.toNat + n ≤ Memory.userLimit)
    (offStack : p.toNat + n ≤ rsp.toNat - 56 ∨ rsp.toNat ≤ p.toNat)
    (offHead : NumDisjoint (p, n) (ListAdd.head, 8)) :
    ∀ r ∈ Fclose.releaseRanges c 0 0 (Fclose.fp c), Apart c.mem p n r.1 r.2 := by
  have subNat {k : Nat} (hk : k ≤ 56) : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := by
    have hk' : (BitVec.ofNat 64 k).toNat = k := by simp [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hk']
  have slotApart {k : Nat} (hk1 : 8 ≤ k) (hk2 : k ≤ 56) :
      Apart c.mem p n (rsp - BitVec.ofNat 64 k) 8 := by
    apply inj.apart pLow (by rw [subNat hk2]; omega)
    unfold NumDisjoint; dsimp only; rw [subNat hk2]; omega
  intro r hr
  simp only [Fclose.releaseRanges, Fclose.hooks, Fclose.neighborRange, ite_true,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · have eq : Fclose.childSlot c = rsp - 32 := by rw [← hSp]; unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
    rw [eq]; exact slotApart (by decide) (by decide)
  · have eq : Fclose.childSlot c - 16 = rsp - 48 := by rw [← hSp]; unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
    rw [eq]; exact slotApart (by decide) (by decide)
  · exact inj.apart pLow (by decide : ListAdd.head.toNat + 8 ≤ Memory.userLimit) offHead
  · have eq : Fclose.childSlot c = rsp - 32 := by rw [← hSp]; unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
    rw [eq]; exact slotApart (by decide) (by decide)

theorem buildClosedEntry {l ds0 H0 p pages} {out : Fdopen.Out} {ds x k w z o rs q}
    (atX : AtThread l ds0 H0 (.fileOpen (word p.mid.values 0) p.J) ds x
      (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) out.values out.store []))
    (fo : ReaderFopenContext l ds0 H0 p.a)
    (ctx : B16CloseContext l p (reg (atPrefix l ds0) .rdi))
    (history : ∀ m, TimersExpired out.store m →
      ToldAt p pages 488 (fun _ _ => ([] : List Unit)) [] [] {out with store := m})
    (slotEq : slot out.values = readerSp l ds0 - 96)
    (lay : layout l ds0 out.values out.store)
    (parsed : parsedHeader l ds0 x.machine)
    (src : sourceAt l ds0 x.machine)
    (h₀ : TimersExpired out.store k)
    (move : FileArgs out.values w)
    (post : (Fclose.Timer.spec l.tid).post
      (checkpointFileContextWith (closeCall {out with store := k} w) l.ports.model p.a.E p.J p.a.tp
        (reg (atPrefix l ds0) .rdi)) o rs)
    (frame' : ReaderFrame l ds0 H0 .closed q z.machine)
    (extra' : ReaderExtra l ds0 z.machine.external)
    (sent' : ReaderSentinels l ds0 z.machine.external)
    (ag' : Agrees instrs.lifting z)
    (run' : Running z l.tid (Returned o))
    (only' : OnlyTask z.machine l.tid) :
    closedEntryAt l q z (Returned o) := by
  let sp := readerSp l ds0
  let out' : Fdopen.Out := {out with store := k}
  let c : Call := closeCall out' w
  let pathPtr : Ptr := reg (atPrefix l ds0) .rdi
  let a : Fclose.Context := checkpointFileContextWith c l.ports.model p.a.E p.J p.a.tp pathPtr
  have stX : out.store = x.machine.external := (running_relation atX.agrees atX.running).store
  have stZ : o.store = z.machine.external := (running_relation ag' run').store
  have told := history k h₀
  have site' := ctx told
  have admits := site'.admits w move
  have ready : Fclose.Timer.Ready a := admits.2.1
  have afterClose := admits.2.2 o rs post
  obtain ⟨k0, _, hpa⟩ := fo
  have hE : p.a.E = heapEnv l := by rw [hpa]; rfl
  have hTp : p.a.tp = 0x418078 := by rw [hpa]; rfl
  have cSp : c.rsp = sp - 96 := move.2.1.trans slotEq
  have cFp : Fclose.fp c = word p.mid.values 0 := move.1.trans (toldFile' (out := out') told)
  -- Basic stack bounds
  have hFloor : 0x419000 + 2304 ≤ sp.toNat := atX.frame.statics.floor
  have hTop : sp.toNat ≤ AddressSpace.userAddressLimit := atX.frame.statics.top
  have hLim : AddressSpace.userAddressLimit + 488 ≤ Memory.userLimit := by decide
  have hUserLim : Memory.userLimit ≤ 2 ^ 47 := by decide
  have spSub96 : (sp - 96).toNat = sp.toNat - 96 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ sp.toNat; omega))
  have cRspNat : c.rsp.toNat = sp.toNat - 96 := by rw [cSp, spSub96]
  -- AllInjective on k and c.mem
  obtain ⟨_, winX, _⟩ := atX.frame.statics.window
  have spK : Memory.space k = Memory.space x.machine.external := by
    rw [← stX]; exact congrArg (·.getD {}) h₀.memory.1
  have frClose : KeptBytes k c.mem (closeWrites out.values) := closeFrame out.values k
  have spC : Memory.space c.mem = Memory.space x.machine.external := frClose.space.trans spK
  have injK : AllInjective k := winX.injective.of_space spK
  have injC : AllInjective c.mem := winX.injective.of_space spC
  -- HeapWF for p.J and disjointness of FILE allocation from (c.rsp, 488) and data segment
  have wfJ : HeapWF (heapEnv l) p.J := hE ▸ p.heap.inv.1
  have fpInJ : (Fclose.fp c, allocationBytes) ∈ p.J.allocs := ready.owned
  have fpLow : (Fclose.fp c).toNat + allocationBytes ≤ Memory.userLimit := by
    obtain ⟨r, hr, _, lo, hi⟩ := wfJ.allocsGroup _ fpInJ
    dsimp only at lo hi
    have rLow := wfJ.regionsLow r hr
    omega
  have fopenRsp : p.a.caller.rsp = sp - 96 := by
    rw [hpa]
    change (checkpointReaderCall (atPrefix l ds0)).rsp - 96 = sp - 96
    rw [(checkpointReaderCall_regs atX.frame.cut0).1]
    rfl
  have stackInKeep : (c.rsp, 488) ∈ ((p.a.wrap p.inner).heap p.args).keep := by
    change (c.rsp, 488) ∈ p.a.keep
    rw [cSp, ← fopenRsp, hpa]
    unfold checkpointFopenContext checkpointOpenKeep openKeep
    simp
  have stackOffFile : NumDisjoint (c.rsp, 488) (Fclose.fp c, allocationBytes) := by
    have apartRegions := (p.heap.keepAfter (c.rsp, 488) stackInKeep).1
    obtain ⟨r, hr, _, lo, hi⟩ := wfJ.allocsGroup _ fpInJ
    dsimp only at lo hi
    have d := apartRegions r hr
    unfold NumDisjoint at d ⊢
    change (c.rsp).toNat + 488 ≤ r.base.toNat ∨ r.base.toNat + r.len ≤ (c.rsp).toNat at d
    dsimp only; omega
  have inData : (0x416fa0, 0x1220) ∈ (heapEnv l).foreign := by
    unfold heapEnv; simp
  have dataOffFile {q : Ptr} {n : Nat} (qLo : 0x416fa0 ≤ q.toNat) (qHi : q.toNat + n ≤ 0x4180ac) :
      NumDisjoint (q, n) (Fclose.fp c, allocationBytes) := by
    obtain ⟨r, hr, _, lo, hi⟩ := wfJ.allocsGroup _ fpInJ
    dsimp only at lo hi
    have sep := wfJ.regionsForeign r hr (0x416fa0, 0x1220) inData
    change r.base.toNat + r.len ≤ 0x416fa0 ∨ 0x416fa0 + 0x1220 ≤ r.base.toNat at sep
    unfold NumDisjoint; dsimp only; omega
  have sp384 : (sp + 384).toNat = sp.toNat + 384 := by
    rw [BitVec.toNat_add]; change (sp.toNat + 384) % 2 ^ 64 = sp.toNat + 384; omega
  -- Helper: from out.store (x.machine.external) to c.mem
  have loadC {p' : Ptr} {bits : Nat} (pLow : p'.toNat + bits / 8 ≤ Memory.userLimit)
      (offSize : NumDisjoint (p', bits / 8) (sp + 384, 8))
      (offSlot : NumDisjoint (p', bits / 8) (sp - 96, 8)) :
      memLoad c.mem p' bits = memLoad out.store p' bits := by
    apply (frClose.load_disj injK pLow _).trans
      (Musl.memLoad_of_memory h₀.memory.1 h₀.memory.2.1 p' bits)
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · change (word out.values 13).toNat + 8 ≤ Memory.userLimit ∧ NumDisjoint (p', bits / 8) (word out.values 13, 8)
      rw [lay.2.2.1]
      exact ⟨by rw [sp384]; omega, offSize⟩
    · obtain rfl := List.mem_singleton.mp hr
      change (slot out.values).toNat + 8 ≤ Memory.userLimit ∧ NumDisjoint (p', bits / 8) (slot out.values, 8)
      rw [slotEq]
      exact ⟨by rw [spSub96]; omega, offSlot⟩
  -- Unpack post for memory preservation across fclose
  have ⟨oRet, _, oDF, mid, records, _, _, inner, result, H', _, closed, hook, heap, late, _, _, _, _⟩ := post
  obtain ⟨f, cb, flush, close, _, cpost⟩ := closed.calls
  have front := Fclose.flushFrame flush close
  obtain ⟨cbSpace, cbLoad⟩ := closeCallbackMem cpost
  have rel := Fclose.releaseRangesFrame hook
  have viewMid : Memory.space mid.store = Memory.space c.mem := cbSpace.trans front.space
  have viewInner : Memory.space inner.mem = Memory.space c.mem := rel.space.trans viewMid
  -- Helper: from c.mem to inner.mem
  have loadInner {p' : Ptr} {bits : Nat} (pLow : p'.toNat + bits / 8 ≤ Memory.userLimit)
      (offStack : p'.toNat + bits / 8 ≤ c.rsp.toNat - 56 ∨ c.rsp.toNat ≤ p'.toNat)
      (offFile : NumDisjoint (p', bits / 8) (Fclose.fp c, allocationBytes))
      (offHead : NumDisjoint (p', bits / 8) (ListAdd.head, 8)) :
      memLoad inner.mem p' bits = memLoad c.mem p' bits := by
    have cbSp : cb.rsp - 16 = c.rsp - 48 := by
      rw [close.sp]; unfold Fclose.childSlot Fflush.childSlot StackWords.slot; change (c.rsp - 32) - 16 = c.rsp - 48; bv_omega
    have sub48 : (c.rsp - 48).toNat = c.rsp.toNat - 48 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [cRspNat]; change 48 ≤ _; omega))]
      rfl
    have apartCb : Apart c.mem p' (bits / 8) (cb.rsp - 16) 8 := by
      rw [cbSp]
      apply injC.apart pLow (by rw [sub48, cRspNat]; omega)
      unfold NumDisjoint; dsimp only; rw [sub48]; omega
    apply (rel.load pLow (fun r hr => Apart.of_space' viewMid
      (fcloseReleaseApart rfl (by rw [cRspNat]; omega) (by rw [cRspNat]; omega) injC pLow offStack offHead r hr))).trans
    apply (cbLoad p' bits pLow (Apart.of_space' front.space apartCb)).trans
    exact front.load pLow (fcloseFlushApart rfl rfl (by rw [cRspNat]; omega)
      (by rw [cRspNat]; omega) fpLow injC flush pLow offStack offFile)
  -- Helper: from inner.mem to o.store for kept ranges
  have keepLoad {ptr : Ptr} {len off bits : Nat}
      (hk : (ptr, len) ∈ a.keep) (fits : off + bits / 8 ≤ len) :
      field o.store ptr off bits = field inner.mem ptr off bits :=
    (Musl.memLoad_of_memory late.memory.1 late.memory.2.1 (ptr + BitVec.ofNat 64 off) bits).trans
      (FileHeap.fieldKept heap.keep hk fits)
  have keepRead {ptr : Ptr} {len : Nat} (hk : (ptr, len) ∈ a.keep) :
      Readable o.store ptr len :=
    Musl.Stdio.Exit.readableOfSpace (congrArg (·.getD {}) late.memory.1) (heap.keepAfter (ptr, len) hk).2
  -- Membership of (c.rsp, 488) and (0x417324, 4) in a.keep
  have stackKeep : (c.rsp, 488) ∈ a.keep := by
    change (c.rsp, 488) ∈ checkpointCloseKeep c.rsp pathPtr
    unfold checkpointCloseKeep closeKeep; simp
  have gsKeep : ((0x417324 : Ptr), 4) ∈ a.keep := by
    change ((0x417324 : Ptr), 4) ∈ checkpointCloseKeep c.rsp pathPtr
    unfold checkpointCloseKeep closeKeep; simp
  -- Upper stack field preservation: for 8 ≤ off, off + bits/8 ≤ 480
  have stackField {off bits : Nat} (lo : 8 ≤ off) (hi : off + bits / 8 ≤ 480) :
      memLoad o.store (c.rsp + BitVec.ofNat 64 off) bits = memLoad out.store (c.rsp + BitVec.ofNat 64 off) bits := by
    have addr : (c.rsp + BitVec.ofNat 64 off).toNat = c.rsp.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, cRspNat]; omega
    have pLow : (c.rsp + BitVec.ofNat 64 off).toNat + bits / 8 ≤ Memory.userLimit := by
      rw [addr, cRspNat]; omega
    apply (keepLoad stackKeep (by omega : off + bits / 8 ≤ 488)).trans
    apply (loadInner pLow (.inr (by rw [addr]; omega)) _ _).trans
    · exact loadC pLow
        (.inl (by change (c.rsp + BitVec.ofNat 64 off).toNat + bits / 8 ≤ (sp + 384).toNat; rw [addr, cRspNat, sp384]; omega))
        (.inr (by change (sp - 96).toNat + 8 ≤ (c.rsp + BitVec.ofNat 64 off).toNat; rw [addr, cRspNat, spSub96]; omega))
    · exact NumDisjoint.within
        (by unfold Within; dsimp only; rw [addr]; omega : Within (c.rsp + BitVec.ofNat 64 off, bits / 8) (c.rsp, 488))
        ⟨Nat.le_refl _, Nat.le_refl _⟩ stackOffFile
    · have hHead : ListAdd.head.toNat + 8 ≤ 0x419000 := by decide
      exact .inr (by change ListAdd.head.toNat + 8 ≤ (c.rsp + BitVec.ofNat 64 off).toNat; rw [addr, cRspNat]; omega)
  -- Specific stack words
  have spillEq : memLoad o.store ((sp - 96) + 16) 64 = sp + 136 := by
    rw [← cSp]
    exact (stackField (off := 16) (bits := 64) (by decide) (by decide)).trans (cSp ▸ lay.2.2.2.2.2.2.2.1)
  have clsEq : memLoad o.store ((sp - 96) + 27) 8 = 0 := by
    rw [← cSp]
    exact (stackField (off := 27) (bits := 8) (by decide) (by decide)).trans (by rw [cSp, stX]; exact parsed.2.1)
  have cfgRead : Readable o.store (sp + 104) 28 := by
    have rd := keepRead stackKeep
    have addrEq : sp + 104 = c.rsp + BitVec.ofNat 64 200 := by rw [cSp]; bv_omega
    rw [addrEq]
    have a200 : (c.rsp + BitVec.ofNat 64 200).toNat = c.rsp.toNat + 200 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, cRspNat]; omega
    exact rd.sub (by rw [a200]; omega) (by rw [a200]; omega)
  have cfgAt : CheckpointConfigAt z.machine (sp + 104) := by
    refine ⟨stZ ▸ cfgRead, ?_⟩
    intro off val hmem
    have hBounds : ∀ pair ∈ ([(0,4096), (4,11008), (8,32), (12,32),
        (16,32), (20,32000), (24,4096)] : List (Nat × Nat)), pair.1 ≤ 24 := by decide
    have hOff : off ≤ 24 := hBounds (off, val) hmem
    have addrEq : (sp + 104) + BitVec.ofNat 64 off = c.rsp + BitVec.ofNat 64 (200 + off) := by
      rw [cSp, BitVec.ofNat_add]; bv_omega
    rw [← stZ, addrEq]
    exact (stackField (off := 200 + off) (bits := 32) (by omega) (by omega)).trans
      (by rw [← addrEq, stX]; exact parsed.1.2 off val hmem)
  -- Group size global (0x417324, 4)
  have gsRead : Readable o.store 0x417324 4 := keepRead gsKeep
  have gsLoad : memLoad o.store 0x417324 32 = 64 := by
    have h1 := keepLoad gsKeep (off := 0) (bits := 32) (by decide)
    simp only [Musl.Stdio.field, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h1
    apply h1.trans
    apply (loadInner (by decide) (.inl (by change 0x417324 + 4 ≤ c.rsp.toNat - 56; rw [cRspNat]; omega))
      (dataOffFile (by decide) (by decide)) (by unfold NumDisjoint; decide)).trans
    exact (loadC (by decide)
      (.inl (by change 0x417324 + 4 ≤ (sp + 384).toNat; rw [sp384]; omega))
      (.inl (by change 0x417324 + 4 ≤ (sp - 96).toNat; rw [spSub96]; omega))).trans
      (by rw [stX]; exact parsed.2.2.2)
  -- ExitReads and tidWord via HeapPost + foreign memory
  have innerRsp : inner.rsp = sp - 128 := by
    rw [hook.sp, show Fclose.childSlot c = c.rsp - 32 by unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega, cSp]
    bv_omega
  have scratchFloor : 0x4180ac ≤ (scratchBase (a.heap inner) freeScratch).toNat := by
    change 0x4180ac ≤ (inner.rsp - BitVec.ofNat 64 freeScratch).toNat
    rw [innerRsp]
    have sub128 : (sp - 128).toNat = sp.toNat - 128 :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 128 ≤ sp.toNat; omega))
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [sub128]; unfold freeScratch; change 2176 ≤ _; omega)), sub128]
    unfold freeScratch; change 0x4180ac ≤ sp.toNat - 128 - 2176; omega
  have staticRead {q' : Ptr} {n : Nat} (qLo : 0x416fa0 ≤ q'.toNat) (qHi : q'.toNat + n ≤ 0x4180ac)
      (rdX : Readable x.machine.external q' n) : Readable o.store q' n := by
    have rdInner : Readable inner.mem q' n :=
      Musl.Stdio.Exit.readableOfSpace (viewInner.trans spC) rdX
    have rdRes : Readable result.store q' n :=
      foreignReadableOfWF hE wfJ heap ⟨(0x416fa0, 0x1220), inData, qLo, by change q'.toNat + n ≤ 0x416fa0 + 0x1220; omega⟩ rdInner
    exact Musl.Stdio.Exit.readableOfSpace (congrArg (·.getD {}) late.memory.1) rdRes
  have staticLoad {q' : Ptr} {bits : Nat} (qLo : 0x416fa0 ≤ q'.toNat) (qHi : q'.toNat + bits / 8 ≤ 0x4180ac)
      (gapCtx : NumDisjoint (q', bits / 8) (ctxAddr, ctxSize))
      (gapHead : NumDisjoint (q', bits / 8) (ListAdd.head, 8))
      (rdX : Readable x.machine.external q' (bits / 8)) :
      memLoad o.store q' bits = memLoad x.machine.external q' bits := by
    have rdInner : Readable inner.mem q' (bits / 8) :=
      Musl.Stdio.Exit.readableOfSpace (viewInner.trans spC) rdX
    have hLate := Musl.memLoad_of_memory late.memory.1 late.memory.2.1 q' bits
    have hHeap := foreignLoadOfWF hE wfJ heap hTp scratchFloor qLo qHi inData gapCtx rdInner
    have qLim : q'.toNat + bits / 8 ≤ Memory.userLimit := Nat.le_trans qHi (by decide)
    have hIn := loadInner qLim (.inl (by rw [cRspNat]; omega))
      (dataOffFile qLo qHi) gapHead
    have hC := loadC (p' := q') (bits := bits) qLim
      (.inl (by change q'.toNat + bits / 8 ≤ (sp + 384).toNat; rw [sp384]; omega))
      (.inl (by change q'.toNat + bits / 8 ≤ (sp - 96).toNat; rw [spSub96]; omega))
    exact hLate.trans (hHeap.trans (hIn.trans (hC.trans (by rw [stX]))))
  have readsZ : ExitReads z.machine.external := by
    rw [← stZ]
    refine ⟨⟨staticRead (by decide) (by decide) atX.reads.fini.1,
        (staticLoad (by decide) (by decide) (by unfold NumDisjoint; decide +kernel) (by unfold NumDisjoint; decide +kernel) atX.reads.fini.1).trans atX.reads.fini.2⟩,
      ⟨staticRead (by decide) (by decide) atX.reads.weak.1,
        (staticLoad (by decide) (by decide) (by unfold NumDisjoint; decide +kernel) (by unfold NumDisjoint; decide +kernel) atX.reads.weak.1).trans atX.reads.weak.2⟩,
      ⟨staticRead (by decide) (by decide) atX.reads.lock.1,
        (staticLoad (by decide) (by decide) (by unfold NumDisjoint; decide +kernel) (by unfold NumDisjoint; decide +kernel) atX.reads.lock.1).trans atX.reads.lock.2⟩,
      staticRead (by decide) (by decide) atX.reads.tid,
      staticRead (by decide) (by decide) atX.reads.flag⟩
  have tidZ : memLoad z.machine.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := by
    rw [← stZ]
    exact (staticLoad (by decide) (by decide) (by unfold NumDisjoint; decide +kernel)
      (by unfold NumDisjoint; decide +kernel) atX.reads.tid).trans atX.tidWord
  -- Pipes / sourceAt
  have srcZ : sourceAt l ds0 z.machine := by
    obtain ⟨qPipe, hqZ⟩ := frame'.physical.2.source
    have hqC : c.mem.pipe? l.ports.source = some qPipe :=
      fclosePipe ready post (stZ.symm ▸ hqZ)
    have hqX : x.machine.external.pipe? l.ports.source = some qPipe := by
      unfold KernelData.pipe? at hqC ⊢
      rw [keptPipes frClose, timerPipes h₀, stX] at hqC
      exact hqC
    have eqPipe : Spec.Llama2c.pipeBytes z.machine l.ports.source =
        Spec.Llama2c.pipeBytes x.machine l.ports.source := by
      unfold Spec.Llama2c.pipeBytes
      rw [hqZ, hqX]
    exact eqPipe.trans src
  -- Registers & MXCSR control
  have keptWord (i : Nat) (hi : i < Reg.count) (hnot : i ∉ [4, 7]) :
      word w i hi = word out.values i hi := congrArg (Value.get 64) (move.2.2.get i hi hnot)
  have oSaved := oRet.2.2
  have slotO : slot o.values = sp - 96 := by
    unfold slot; rw [oRet.2.1, cSp]; bv_omega
  have ctrlZ : Prelude.Execution.CallingConvention.mxcsrControlBits
      ((argsOf (LinuxUser.Machine.ThreadContext.capture z.machine))[39].get 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80 := by
    rw [block17Ctrl ag' run']
    have h1 : Prelude.Execution.CallingConvention.mxcsrControlBits (o.values[39].get 32) =
        Prelude.Execution.CallingConvention.mxcsrControlBits (w[39].get 32) :=
      congrArg Prod.snd oSaved.2.2.2.2.2.2
    have h2 : w[39] = out.values[39] := move.2.2.get 39 (by decide) (by decide)
    have h3 := atX.control
    rw [block16Ctrl atX.agrees atX.running] at h3
    rw [h1, h2]; exact h3
  -- Assemble closedEntryAt
  refine ⟨ds0, H0, o.values, o.store, rfl,
    ⟨frame', ag', run', only', ctrlZ, readsZ, tidZ⟩,
    slotO,
    ⟨oSaved.2.1.trans ((keptWord 5 (by decide) (by decide)).trans lay.1),
      oSaved.2.2.1.trans ((keptWord 12 (by decide) (by decide)).trans lay.2.1),
      oSaved.2.2.2.1.trans ((keptWord 13 (by decide) (by decide)).trans lay.2.2.1),
      oSaved.2.2.2.2.1.trans ((keptWord 14 (by decide) (by decide)).trans lay.2.2.2.1),
      oSaved.2.2.2.2.2.1.trans ((keptWord 15 (by decide) (by decide)).trans lay.2.2.2.2.1),
      (congrArg Prod.fst oSaved.2.2.2.2.2.2).trans ((keptWord 53 (by decide) (by decide)).trans lay.2.2.2.2.2.1),
      oDF.1, spillEq, sentinels_iff.mpr (stZ ▸ sent')⟩,
    pathAt_iff_extra.mpr (stZ ▸ extra'),
    ⟨cfgAt, stZ ▸ clsEq, stZ ▸ gsRead, stZ ▸ gsLoad⟩,
    afterClose.1,
    srcZ,
    afterClose.2⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites

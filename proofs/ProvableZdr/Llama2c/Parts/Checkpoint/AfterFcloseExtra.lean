import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFcloseExtra.Contract

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
open ProvableZdr.Llama2c.Basic ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth ProvableZdr.Mallocng.ScratchDepth.Interior

/-- `fclose` keeps `ReaderExtra`.

    Proof: The `fclose` stores are its stack window, the FILE and the heap (`free`); `close` and heap release map no file page.
    Replay `fclose` with its nested `free(FILE)` under `Free.fileFreePagesSpec`
    (`AfterFcloseExtra.fcloseFileContract`): `fflush`, `__stdio_close` and the unlink write
    only stack slots below `sp0` and FILE fields (in a heap region, apart from the
    path word by `ReaderPathApart`); `FileFreeBytes` keeps the off-heap path bytes,
    and `RetiredPages` keeps or removes each mapping, so the path stays mapped and
    no inode page appears. -/
theorem afterFcloseExtra {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFcloseExtraType l := by
  intro ds0 H0 fp H a v ds ds' x y t outer o rs frame extra apart pre context regs entry post
    ret ex atY outside store physical kernel
  -- 1. Replay the walk under the FILE-pages free contract.
  have stack : word v 4 = reg x.machine .rsp := by
    have enter := entry.enter
    have run := entry.running
    rw [Thread.enterFn_of_func Fclose.lookup] at enter
    cases enter
    exact congrArg (Value.get 64) ((running_relation entry.agrees run).boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.fclose.live 0); decide +kernel)).2
  have floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    rw [← stack, regs.rsp]
    have low := frame.statics.floor
    have enough : (96 : BitVec 64) ≤ readerSp l ds0 := BitVec.le_def.mpr (by change 96 ≤ _; omega)
    rw [BitVec.toNat_sub_of_le enough]
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0).toNat - 96
    omega
  obtain ⟨_, _, one, _, _⟩ := frame.kernel.staged
  have walked := fcloseWalked (entry := ds) pre frame.kernel.quiet.current frame.kernel.noKvm
    entry.enter entry.agrees entry.running entry.only floor frame.kernel.socketAbsent one.zombies
  obtain ⟨pd, z, u, i, rs', inside, log, runZ, retZ, _, _⟩ := ret
  obtain ⟨mid, recs, heapCalls, wRegs, inner, result, _, closed, hook, filePost, lateTimers⟩ :=
    walked.firstRet (AfterFcloseExtra.fcloseFileContract l.tid) pre
      entry.enter entry.running entry.only (fun _ _ h => h.elim)
      (AfterFcloseExtra.fcloseFile_expiryKeeps l.tid a) inside log runZ retZ
  obtain ⟨freePost, fileBytes, pages⟩ := filePost
  -- 2. Geometry: the path word is above `sp0 + 992`, every stack store below `sp0`.
  obtain ⟨_, _, _, hHeap, _, _, _, _, hStdio, _⟩ := frame.files
  have inv : HeapInv (heapEnv l) x.machine.external H := frame.at_ ▸ hHeap.inv
  have owned : (fp, allocationBytes) ∈ H.allocs :=
    (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.1
  have fpRd : Readable a.caller.mem fp Musl.Stdio.fileBytes :=
    pre.1.2 ▸ (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.2.1.readable
  obtain ⟨above, wWin, _⟩ := frame.statics.window
  have wCall : Llama2c.Calls.Window a.caller.mem a.caller.rsp 2208 above := by
    rw [context.rsp, ← pre.1.2]; exact wWin
  let p := reg (atPrefix l ds0) .rdi
  have spFloor : 0x419000 + 2304 ≤ (readerSp l ds0).toNat := frame.statics.floor
  have spTop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
  have uLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have uLim64 : AddressSpace.userAddressLimit + 1048 < 2 ^ 64 := by decide
  have hTop992 : (readerSp l ds0 + 24 + 968).toNat = (readerSp l ds0).toNat + 992 := by
    have hB : (readerSp l ds0 + 24).toNat = (readerSp l ds0).toNat + 24 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change (readerSp l ds0).toNat + 24 < _; omega)
    rw [BitVec.toNat_add, hB]
    exact Nat.mod_eq_of_lt (by change (readerSp l ds0).toNat + 24 + 968 < _; omega)
  have pathSlot := frame.cut0.extra.modelPath
  have pLow : (readerSp l ds0).toNat + 992 ≤ p.toNat := by
    have h := pathSlot.2.2.2.2.1
    change (readerSp l ds0 + 24 + 968).toNat ≤ p.toNat at h
    omega
  have pHigh : p.toNat + 8 ≤ AddressSpace.userAddressLimit := pathSlot.2.2.2.2.2.1
  have pLim : p.toNat + 64 / 8 ≤ Memory.userLimit := by
    change p.toNat + 8 ≤ Memory.userLimit; omega
  have rspNat : a.caller.rsp.toNat = (readerSp l ds0).toNat - 96 := by
    rw [context.rsp]; exact rsp_sub_toNat (k := 96) (by omega)
  -- A stack range below the caller's `rsp` misses the path word.
  have stackClear : ∀ k n : Nat, k ≤ 2208 → n ≤ k →
      (a.caller.rsp - BitVec.ofNat 64 k).toNat + n ≤ Memory.userLimit ∧
        NumDisjoint (p, 64 / 8) (a.caller.rsp - BitVec.ofNat 64 k, n) := by
    intro k n hk hn
    have at_ := wCall.at_ hk
    refine ⟨by rw [at_]; omega, .inr ?_⟩
    change (a.caller.rsp - BitVec.ofNat 64 k).toNat + n ≤ p.toNat
    rw [at_]; omega
  -- A FILE field misses the path word (the FILE is in a heap region of `H`).
  have fileClear : ∀ off len : Nat, off + len ≤ Musl.Stdio.fileBytes → off < Musl.Stdio.fileBytes →
      (fp + BitVec.ofNat 64 off).toNat + len ≤ Memory.userLimit ∧
        NumDisjoint (p, 64 / 8) (fp + BitVec.ofNat 64 off, len) := by
    intro off len hEnd hOffLt
    have hOffNat : (fp + BitVec.ofNat 64 off).toNat = fp.toNat + off :=
      toNat_add_ofNat fpRd.1 hOffLt
    obtain ⟨r, hr, _, lo, hi⟩ := inv.1.allocsGroup _ owned
    have sep : NumDisjoint (p, 8) r.range := apart r.range (List.mem_map_of_mem hr)
    have fpLim := fpRd.1
    change r.base.toNat ≤ fp.toNat at lo
    change fp.toNat + allocationBytes ≤ r.base.toNat + r.len at hi
    change p.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.len ≤ p.toNat at sep
    refine ⟨by rw [hOffNat]; omega, ?_⟩
    change p.toNat + 8 ≤ (fp + BitVec.ofNat 64 off).toNat ∨
      (fp + BitVec.ofNat 64 off).toNat + len ≤ p.toNat
    rw [hOffNat]
    unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *
    omega
  -- 3. `fflush`, `__stdio_close` and the unlink keep the path word and the mappings.
  obtain ⟨f, cb, flush, close, _, closePost⟩ := closed.calls
  have hFlush := Fclose.flushFrame flush close
  obtain ⟨hSpaceMid, hCloseRead⟩ := AfterFcloseExtra.closeTimerReadFrame closePost
  have hSpaceMidCall : Memory.space mid.store = Memory.space a.caller.mem :=
    hSpaceMid.trans hFlush.space
  have hRel := Fclose.releaseRangesFrame hook
  have hSpaceInner : Memory.space inner.mem = Memory.space a.caller.mem :=
    hRel.space.trans hSpaceMidCall
  have hLoadCb : memLoad cb.mem p 64 = memLoad a.caller.mem p 64 := by
    apply hFlush.load_disj wCall.injective pLim
    intro w hw
    have hfSp : f.rsp = a.caller.rsp - 32 := flush.sp
    have hfFp : Fflush.fp f = fp := flush.file.trans context.file
    simp only [Fclose.flushRanges, StackWords.ranges, Fflush.spills, Fflush.clearWrites,
      Fclose.childSlot, Fflush.childSlot, hfFp, List.map, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stackClear 8 8 (by decide) (by decide)
    · exact stackClear 16 8 (by decide) (by decide)
    · exact stackClear 24 8 (by decide) (by decide)
    · exact stackClear 32 8 (by decide) (by decide)
    · have hEq : StackWords.slot f (1 : Fflush.Slot) = a.caller.rsp - BitVec.ofNat 64 40 := by
        unfold StackWords.slot; rw [hfSp]; dsimp; bv_omega
      rw [hEq]; exact stackClear 40 8 (by decide) (by decide)
    · have hEq : StackWords.slot f (2 : Fflush.Slot) = a.caller.rsp - BitVec.ofNat 64 48 := by
        unfold StackWords.slot; rw [hfSp]; dsimp; bv_omega
      rw [hEq]; exact stackClear 48 8 (by decide) (by decide)
    · have hEq : StackWords.slot f (3 : Fflush.Slot) = a.caller.rsp - BitVec.ofNat 64 56 := by
        unfold StackWords.slot; rw [hfSp]; dsimp; bv_omega
      rw [hEq]; exact stackClear 56 8 (by decide) (by decide)
    · exact fileClear 56 8 (by decide) (by decide)
    · exact fileClear 32 16 (by decide) (by decide)
    · exact fileClear 8 16 (by decide) (by decide)
    · exact stackClear 32 8 (by decide) (by decide)
  have hLoadMid : memLoad mid.store p 64 = memLoad cb.mem p 64 := by
    have hCbSub : cb.rsp - 16 = a.caller.rsp - BitVec.ofNat 64 48 := by
      rw [close.sp]; unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
    apply hCloseRead p 64 pLim
    rw [hCbSub]
    have c48 := stackClear 48 8 (by decide) (by decide)
    exact Apart.of_space' hFlush.space (wCall.injective.apart pLim c48.1 c48.2)
  have hLoadInner : memLoad inner.mem p 64 = memLoad mid.store p 64 := by
    apply hRel.load_disj (wCall.injective.of_space hSpaceMidCall) pLim
    intro w hw
    rw [context.previous, context.next, context.head] at hw
    simp only [Fclose.releaseRanges, Fclose.hooks, Fclose.neighborRange, Fclose.childSlot,
      Fflush.childSlot, context.file, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact stackClear 32 8 (by decide) (by decide)
    · have hEq : StackWords.slot a.caller (4 : Fflush.Slot) - 16 = a.caller.rsp - BitVec.ofNat 64 48 := by
        unfold StackWords.slot; dsimp; bv_omega
      rw [hEq]; exact stackClear 48 8 (by decide) (by decide)
    · refine ⟨by decide, .inr ?_⟩
      change (0x4177c0 : Nat) + 8 ≤ p.toNat
      omega
    · exact stackClear 32 8 (by decide) (by decide)
  have innerRd : Readable inner.mem p 8 :=
    Musl.Stdio.Exit.readableOfSpace hSpaceInner (pre.1.2 ▸ extra.pathRead)
  -- 4. The nested `free(FILE)`: bytes off the heap and outside its scratch are kept;
  --    each mapping is kept or removed (`RetiredPages`).
  obtain ⟨H', postH, _, _⟩ := Free.fileFreePages_scratch_le ⟨freePost, fileBytes, pages⟩
  have hInnerRsp : inner.rsp = readerSp l ds0 - 128 := by
    rw [hook.sp]
    unfold Fclose.childSlot Fflush.childSlot StackWords.slot
    rw [context.rsp]; dsimp; bv_omega
  have innerRspNat : inner.rsp.toNat = (readerSp l ds0).toNat - 128 := by
    rw [hInnerRsp]; exact rsp_sub_toNat (k := 128) (by omega)
  have offHeap : ∀ j < 8, OffHeap a.H a.H (p.toNat + j) := by
    intro j hj r hr inside
    have hmem : r ∈ H.regions := context.heap ▸ (List.mem_append.mp hr).elim id id
    have sep : NumDisjoint (p, 8) r.range := apart r.range (List.mem_map_of_mem hmem)
    change p.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.len ≤ p.toNat at sep
    omega
  have hLoadResult : memLoad result.store p 64 = memLoad inner.mem p 64 := by
    apply memLoad_congr
    intro j hj
    have hj8 : j < 8 := by omega
    have addr := toNat_add_ofNat innerRd.1 hj8
    apply fileBytes
    · rw [addr]; omega
    · rw [addr]; exact offHeap j hj8
    · left
      intro w hw
      simp only [ownWrites, scratch, scratchBase, List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [addr]
      rcases hw with rfl | rfl | rfl
      · intro hit
        dsimp only at hit
        have : (ctxAddr : BitVec 64).toNat + ctxSize < 0x419000 := by decide
        omega
      · intro hit
        dsimp only at hit
        change (errnoAddr a.tp).toNat ≤ _ ∧ _ < (errnoAddr a.tp).toNat + 4 at hit
        rw [context.tp] at hit
        have : (errnoAddr 0x418078).toNat + 4 < 0x419000 := by decide
        omega
      · intro hit
        dsimp only at hit
        change (inner.rsp - BitVec.ofNat 64 Free.fileFreeScratch).toNat ≤ _ ∧
          _ < (inner.rsp - BitVec.ofNat 64 Free.fileFreeScratch).toNat + Free.fileFreeScratch at hit
        have sub : (inner.rsp - BitVec.ofNat 64 Free.fileFreeScratch).toNat =
            inner.rsp.toNat - Free.fileFreeScratch :=
          rsp_sub_toNat (by unfold Free.fileFreeScratch; omega)
        rw [sub] at hit
        unfold Free.fileFreeScratch at hit
        omega
  have mapEq : ∀ j < 8, (Memory.space result.store).mappingAt? (p.toNat + j) =
      (Memory.space inner.mem).mappingAt? (p.toNat + j) := by
    intro j hj
    rcases pages (p.toNat + j) with same | gone
    · exact same
    · apply postH.frame.mappings
      intro r hr inside
      rcases List.mem_append.mp hr with h0 | h1
      · exact offHeap j hj r (List.mem_append_left _ h0) inside
      · obtain ⟨mp, found, _, _⟩ := postH.inv.2.2.regionsAnon r h1 _ inside.1 inside.2
        change (Memory.space result.store).mappingAt? (p.toNat + j) = some mp at found
        rw [gone] at found
        cases found
  have resultRd : Readable result.store p 8 := by
    refine ⟨innerRd.1, fun j hj => ?_⟩
    obtain ⟨mp, found, perm⟩ := innerRd.2 j hj
    exact ⟨mp, (mapEq j hj).trans found, perm⟩
  -- 5. File-system pages: the tree is the launch's throughout, and no inode page appears.
  have tmFiles := (expiredFileFrame lateTimers).1
  have fsInner : inner.mem.fileSystem = a.caller.mem.fileSystem := by
    rw [← postH.frame.files.1, ← tmFiles, store, kernel.fileSystem, ← frame.kernel.fileSystem,
      pre.1.2]
  have innerInodes : InodesUnmapped inner.mem :=
    (pre.1.2 ▸ extra.unmapped : InodesUnmapped a.caller.mem).of_view hSpaceInner fsInner
  have resultInodes : InodesUnmapped result.store := by
    intro q pg off member loc
    rw [postH.frame.files.1] at member
    unfold Memory.location AddressSpace.resolve at loc
    rcases pages q with same | gone
    · rw [same] at loc
      apply innerInodes q pg off member
      unfold Memory.location AddressSpace.resolve
      exact loc
    · rw [gone] at loc
      simp at loc
  -- 6. The late timer expiries keep memory, mappings and the tree.
  have tmSpace : Memory.space o.store = Memory.space result.store :=
    congrArg (·.getD {}) lateTimers.memory.1
  have finalLoad : memLoad o.store p 64 = memLoad (atPrefix l ds0).external p 64 := by
    rw [Musl.memLoad_of_memory lateTimers.memory.1 lateTimers.memory.2.1, hLoadResult, hLoadInner,
      hLoadMid, hLoadCb, ← pre.1.2]
    exact extra.pathLoad
  have finalRd : Readable o.store p 8 := Musl.Stdio.Exit.readableOfSpace tmSpace resultRd
  rw [← store]
  exact ⟨finalRd, finalLoad,
    AtFopenExtra.pathBytesOfLoad (checkpointPathWord frame.cut0.extra frame.cut0.kernel.toKernelStore)
      finalLoad finalRd,
    resultInodes.of_view tmSpace tmFiles⟩

end ProvableZdr.Llama2c.Parts.Checkpoint

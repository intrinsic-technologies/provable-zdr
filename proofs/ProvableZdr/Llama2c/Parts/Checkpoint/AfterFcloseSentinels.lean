import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.Musl.Stdio.FcloseRetained
import ProvableZdr.Mallocng.ScratchDepth.FreePublic
import ProvableZdr.Mallocng.ScratchDepth.FileSite

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
open ProvableZdr.Llama2c.Basic ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth ProvableZdr.Mallocng.ScratchDepth.Interior

namespace AfterFcloseSentinels

/-- `fclose` contract exposing the nested `free`'s tight 112-byte mapped-free
    postcondition (`Free.mappedFreeSpec`) at the same physical return. -/
private def fcloseMappedSpec (tid : Tid) : CallsSpec false where
  Ctx := Fclose.Context
  pre a v m := (Fclose.Timer.spec tid).pre a v m ∧
    ∀ d : HeapCall, d.H = a.H → Free.MappedAllocation d (Fclose.fp a.caller)
  post a o rs :=
    ∃ mid records heapCalls w inner result,
      rs = records ++ heapCalls ∧
      Fclose.Timer.Closed a tid mid records ∧
      Fclose.HookArgs .file a.caller (a.beforeFree mid) w inner ∧
      (Free.mappedFreeSpec (FileHeap.rule tid)).post (a.heap inner) result heapCalls ∧
      TimersExpired result.store o.store

private theorem closeCallback {a o rs tid} (h : Close.TimerReady a)
    (post : Close.timerSpec.post a o rs) (t : CallsTaskEntry a.caller.mem tid) :
    a.caller.Returns o ∧ word o.values 0 = 0 ∧ o.values[22] = a.caller.args[22] ∧
    CallsTaskEntry o.store tid ∧ ∃ e, rs = [e] ∧ CallRecord.Completed tid 3 (a.fd.signExtend 64) 0 e := by
  obtain ⟨start, nominal, before, nominalPost, after_, eq⟩ := post
  obtain ⟨abi, zero, site, ans, id, args, k, m, log, cur, phase, _, _, _, result, back, _, _, _, _, _, store, record, df⟩ := nominalPost
  have initial := Fclose.taskStore t (Close.spillFrame a.caller)
  have startTask := initial.of_tasks before.memory.2.2.1 before.memory.2.2.2
  have same := Option.some.inj (cur.symm.trans (phase.current.trans startTask.current)); subst id
  obtain ⟨_, saved⟩ := (Close.spillFrame a.caller).eq
  have nk := phase.noKvm (expiredNoKvm before (by rw [saved]; exact ⟨h.kvm.files, h.kvm.vms⟩))
  obtain ⟨current, tasks, _, _⟩ := result.kept nk
  have dst : CallsTaskEntry m tid := ⟨back.current.trans (current.trans cur),
    ((startTask.alone.phaseChanged phase).of_tasks tasks).phaseChanged back⟩
  have nominalTask : CallsTaskEntry nominal.store tid := by
    rw [store]; exact Fclose.taskStore dst (KeptBytes.store _ _ _)
  refine ⟨?_, ?_, ?_, nominalTask.of_tasks after_.memory.2.2.1 after_.memory.2.2.2, _, log, record⟩
  all_goals rw [eq]; assumption

private theorem fcloseMappedContract (tid : Tid) :
    SatisfiesCalls image "fclose" (fcloseMappedSpec tid) := by
  obtain ⟨cost, free⟩ := Mallocng.free_mapped_scratch_le (FileHeap.rule tid) 0
  intro _
  refine ⟨cost + 135, fun a v m _ pre s => ?_⟩
  obtain ⟨⟨⟨rfl, rfl⟩, current, h⟩, hOwner⟩ := pre
  obtain ⟨t, f, cb, u, ent, enter, path, flush, close, bp, dfCb⟩ := Fclose.startDF h.start s
  have ready := h.close f cb flush close
  have activation : Close.timerSpec.pre (a.cb cb) cb.args cb.mem := ⟨⟨rfl, rfl⟩, ready⟩
  obtain ⟨g, callee, run⟩ := Close.timerBudget 0 (a.cb cb) cb.args cb.mem (Nat.le_refl _) activation
    (Fclose.frame 3 Fclose.closePC :: s)
  have same := Option.some.inj (enter.symm.trans callee); subst g
  refine ⟨t, ent, ?_⟩
  intro K L id cur alone α obs base
  have eq := Option.some.inj (cur.symm.trans current); subst id
  have tasks := Fclose.startTask (show CallsTaskEntry a.caller.mem tid from ⟨cur, alone⟩) flush close
  have tail_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseMappedSpec tid) a s tid obs base)
      (29 + (cost + 65)) base u := by
    apply (run K L tid tasks.current tasks.alone α obs base).thenNext (b := cost + 65)
    intro events state end_
    rcases end_ with ((⟨F, mid, rs, hf, last, stack, out_, post, rfl⟩ | ⟨_, _, stop, _⟩) | ⟨_, _, fault, _⟩)
    · have returned : ReturnThread image (Fclose.frame 3 Fclose.closePC :: s) mid state := ⟨F, hf, last, stack, out_⟩
      have wr := (h.start.callback f flush).2.2
      obtain ⟨ret, zero, df, tasksAfter, record⟩ := closeCallback ready post tasks
      have res := close.closeResume wr ret s
      have reg := close.live ret
      have status := ret.2.2.2.1.trans bp
      have closed : Fclose.Timer.Closed a tid mid rs := ⟨⟨f, cb, flush, close, bp, post⟩, record⟩
      obtain ⟨rep, room⟩ := h.release tid mid rs closed
      obtain ⟨inner, w, t2, enter2, path2, args, r, bp2, flag⟩ :=
        Fclose.releasePathDF reg rep h.regular zero room s
      rw [status] at bp2
      obtain ⟨preFree, footer, _⟩ := h.heap tid mid rs closed inner w args r bp2 (flag.trans (df.trans dfCb))
      have arg : word inner.args 7 = Fclose.fp a.caller := args.arg _ rfl
      have task2 := Fclose.freeTask tasksAfter args
      have mappedPre : (Free.mappedFreeSpec (FileHeap.rule tid)).pre (a.heap inner) inner.args inner.mem :=
        ⟨preFree, .inr (by rw [arg]; exact hOwner (a.heap inner) rfl), FileHeap.heapRule task2.current⟩
      obtain ⟨g2, ent2, run2⟩ := free (a.heap inner) inner.args inner.mem (Nat.le_refl _)
        mappedPre (Fclose.frame 22 Fclose.Hook.file.pc :: s)
      have same2 := Option.some.inj (enter2.symm.trans ent2); subst g2
      have tail2 : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseMappedSpec tid) a s tid obs base)
          (cost + 7) (base ++ callsObserved obs rs) t2 := by
        apply (run2 K L tid task2.current task2.alone α obs (base ++ callsObserved obs rs)).thenNext (b := 7)
        intro events2 state2 boundary
        rcases boundary.returnOrStop with ⟨out2, heapEvents, returned2, postFree, rfl⟩ | ⟨_, _, stop2, _⟩
        · obtain ⟨o, H', finish_, _, _, store2, _, heap, _, _, _⟩ :=
            Fclose.afterFree footer preFree.inv args r postFree.1
          have pc := args.guard room.free
          have resume2 : Thread.ret image (Fclose.frame 22 Fclose.Hook.file.pc :: s) out2 =
              .next (Fclose.block 22 Fn.fclose.b22 out2.values out2.store s) := by
            have tag : out2.tag = some ⟨64, Fclose.Hook.file.pc⟩ :=
              heap.returns.1.trans (congrArg (fun p => some (⟨64, p⟩ : Value)) pc)
            rw [Thread.ret_call_of_accepts (guard := some ⟨64, Fclose.Hook.file.pc⟩)
              (by rw [tag]; decide), Thread.enter_of_func Fclose.lookup]; rfl
          apply CallsStep.step (returned2.step.trans resume2)
          apply CallReturn.segmentReturning finish_ rfl s (fun loc => loc "fclose" _ 22 _ Fclose.lookup rfl)
          intro z actual elapsed ending
          apply CallsEnd.of_returnThread (rs := rs ++ heapEvents) ending
          · exact ⟨mid, rs, heapEvents, w, inner, out2, rfl, closed, args, postFree, store2 ▸ elapsed⟩
          · simp [callsObserved, List.flatMap_append, List.append_assoc]
        · exact False.elim stop2
      obtain ⟨j2, cap2, steps2⟩ := path2
      have after_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseMappedSpec tid) a s tid obs base)
          (cost + 64) (base ++ callsObserved obs rs)
          (Fclose.block 3 Fn.fclose.b3 mid.values mid.store s) :=
        (CallsInvariant.steps (fun loc => loc "fclose" _ 3 _ Fclose.lookup rfl) steps2 tail2).mono (by omega)
      exact CallsStep.step (returned.step.trans res) after_
    · exact False.elim stop
    · exact False.elim fault
  obtain ⟨j, cap, steps⟩ := path
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail_).mono (by omega)

private theorem fcloseMapped_expiryKeeps (tid : Tid) (a : Fclose.Context)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) :
    ExpiryKeeps (fun k => (fcloseMappedSpec tid).post a { o with store := k } rs) := by
  intro k file opened st dl tm found target armed ⟨mid, recs, heapCalls, w, inner, res, hrs, hcl, hhook, hpost, hexp⟩
  exact ⟨mid, recs, heapCalls, w, inner, res, hrs, hcl, hhook, hpost, hexp.appendExpiry tm found target armed⟩

private theorem closeTimerReadFrame {a : Close.Activation} {o rs} (h : Close.timerSpec.post a o rs) :
    Memory.space o.store = Memory.space a.caller.mem ∧
    ∀ p bits, p.toNat + bits / 8 ≤ Memory.userLimit →
      Apart a.caller.mem p (bits / 8) (a.caller.rsp - 16) 8 →
      memLoad o.store p bits = memLoad a.caller.mem p bits := by
  obtain ⟨start, nominal, beforeExp, postFrom, afterExp, _⟩ := h
  obtain ⟨_, _, before, _, tid, _, k, m, _, cur, ph, _, _, _, _, _, _, _, _, selected, backing, store, _, _⟩ := postFrom
  have init := Close.spillFrame a.caller
  have finish_ := KeptBytes.store m (a.caller.rsp - 16) (0x40ef27 : Ptr)
  have phase := ph.memory (ph.current.symm.trans cur)
  have sp : m.currentSpace? = (Close.saved a.caller).currentSpace? :=
    selected.trans (phase.1.trans beforeExp.memory.1)
  have bk : m.backing = (Close.saved a.caller).backing :=
    backing.trans (phase.2.trans beforeExp.memory.2.1)
  have viewM : Memory.space m = Memory.space a.caller.mem :=
    (congrArg (·.getD {}) sp).trans init.space
  have viewNom : Memory.space nominal.store = Memory.space a.caller.mem := by
    rw [store]; exact finish_.space.trans viewM
  have viewO : Memory.space o.store = Memory.space a.caller.mem :=
    (congrArg (·.getD {}) afterExp.memory.1).trans viewNom
  refine ⟨viewO, fun p bits low away => ?_⟩
  rw [Musl.memLoad_of_memory afterExp.memory.1 afterExp.memory.2.1, store]
  apply (finish_.load low (by simpa using Apart.of_space' viewM away)).trans
  exact (Musl.memLoad_of_memory sp bk p bits).trans (init.load low (by simpa using away))

private theorem memLoad8_of_byte {k m : KernelData} {q : BitVec 64}
    (h : memByte k q = memByte m q) : memLoad k q 8 = memLoad m q 8 := by
  apply memLoad_congr
  intro j hj
  have : j = 0 := by omega
  subst this
  simpa using h

end AfterFcloseSentinels

/-- `fclose` keeps `ReaderSentinels`.

    Proof: replay `fclose`'s `Musl.Stdio.Interior.Walked` return under the tight mapped-free
    contract (`Free.mappedFreeSpec`, via `owner`), preserve both sentinel bytes
    across `fflush`, `__stdio_close` and list unlink, and close the nested
    `free` with `ScratchDepth.file_free_sentinels`. -/
theorem afterFcloseSentinels {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFcloseSentinelsType l := by
  intro ds0 H0 fp H a v ds ds' x y t outer o rs frame sent pre context owner regs entry post
    ret ex atY outside store physical kernel
  -- 1. Extract the tight mapped-free postcondition at the same physical return `o`.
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
  have hOwner : ∀ d : HeapCall, d.H = a.H → Free.MappedAllocation d (Fclose.fp a.caller) := by
    intro d hd
    rw [context.file]
    exact owner d (hd.trans context.heap)
  obtain ⟨pd, z, u, i, rs', inside, log, runZ, retZ, _, _⟩ := ret
  obtain ⟨mid, recs, heapCalls, wRegs, inner, result, _, closed, hook, mappedPost, lateTimers⟩ :=
    walked.firstRet (AfterFcloseSentinels.fcloseMappedContract l.tid) ⟨pre, hOwner⟩
      entry.enter entry.running entry.only (fun _ _ h => h.elim)
      (AfterFcloseSentinels.fcloseMapped_expiryKeeps l.tid a) inside log runZ retZ
  -- 2. Stack and heap geometry at the `fclose` entry.
  obtain ⟨_, _, _, hHeap, _, _, _, _, hStdio, _⟩ := frame.files
  have inv : HeapInv (heapEnv l) x.machine.external H := frame.at_ ▸ hHeap.inv
  have owned : (fp, allocationBytes) ∈ H.allocs :=
    (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.1
  have fpRd : Readable a.caller.mem fp Musl.Stdio.fileBytes :=
    pre.1.2 ▸ (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.2.1.readable
  obtain ⟨above, wWin, _⟩ := frame.statics.window
  have wCall : Llama2c.Calls.Window a.caller.mem a.caller.rsp 2208 above := by
    rw [context.rsp, ← pre.1.2]; exact wWin
  let sp := readerSp l ds0
  let B : BitVec 64 := sp + 24
  have spFloor : 0x419000 + 2304 ≤ sp.toNat := frame.statics.floor
  have spTop : sp.toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
  have uLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have uLim64 : AddressSpace.userAddressLimit + 1048 < 2 ^ 64 := by decide
  have hB : B.toNat = sp.toNat + 24 := by
    change (sp + 24).toNat = _
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change sp.toNat + 24 < _; omega)
  have hTop992 : (sp + 24 + 968).toNat = sp.toNat + 992 := by
    rw [BitVec.toNat_add, show (sp + 24).toNat = sp.toNat + 24 from hB]
    exact Nat.mod_eq_of_lt (by change sp.toNat + 24 + 968 < _; omega)
  have localsTop : (sp + 24 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit :=
    frame.cut0.extra.locals.top
  have win0 : Llama2c.Calls.Window (atPrefix l ds0).external (sp + 24 + 968) 32712 56 :=
    frame.cut0.extra.locals.heap.window
  obtain ⟨rStack, hStackMem, hStackLo, hStackHi⟩ := frame.cut0.extra.locals.layout.stackForeign
  have hForeignAndOff : ∀ d : Nat, 1097 ≤ d → d ≤ 1609 →
      let p := a.caller.rsp - BitVec.ofNat 64 d
      FileHeap.Foreign (heapEnv l) p 1 ∧ OffHeap H H p.toNat := by
    intro d lo hi
    dsimp only
    have base : a.caller.rsp - BitVec.ofNat 64 d = sp + 24 + 968 - BitVec.ofNat 64 (1088 + d) := by
      rw [context.rsp]
      change readerSp l ds0 - 96 - BitVec.ofNat 64 d =
        readerSp l ds0 + 24 + 968 - BitVec.ofNat 64 (1088 + d)
      simp [BitVec.ofNat_add]; bv_omega
    have hAt : (a.caller.rsp - BitVec.ofNat 64 d).toNat = (sp + 24 + 968).toNat - (1088 + d) := by
      rw [base]; exact win0.at_ (k := 1088 + d) (by omega)
    have hLo' : rStack.1.toNat ≤ (a.caller.rsp - BitVec.ofNat 64 d).toNat := by
      change rStack.1.toNat ≤ (sp + 24 + 968 - BitVec.ofNat 64 32712).toNat at hStackLo
      rw [win0.base] at hStackLo
      rw [hAt]; omega
    have hHi' : (a.caller.rsp - BitVec.ofNat 64 d).toNat + 1 ≤ rStack.1.toNat + rStack.2 := by
      change (sp + 24 + 968 - BitVec.ofNat 64 32712).toNat + (32712 + 56) ≤ _ at hStackHi
      rw [win0.base] at hStackHi
      rw [hAt]; omega
    refine ⟨⟨rStack, hStackMem, hLo', hHi'⟩, fun regR hregR => ?_⟩
    have hmem : regR ∈ H.regions := (List.mem_append.mp hregR).elim id id
    have hdisj := inv.1.regionsForeign regR hmem rStack hStackMem
    change regR.base.toNat + regR.len ≤ rStack.1.toNat ∨ rStack.1.toNat + rStack.2 ≤ regR.base.toNat at hdisj
    omega
  -- 3. Preserve both sentinel bytes from `a.caller.mem` through `fflush`, `__stdio_close` and unlink to `inner.mem`.
  obtain ⟨f, cb, flush, close, _, closePost⟩ := closed.calls
  have hFlush := Fclose.flushFrame flush close
  obtain ⟨hSpaceMid, hCloseRead⟩ := AfterFcloseSentinels.closeTimerReadFrame closePost
  have hSpaceMidCall : Memory.space mid.store = Memory.space a.caller.mem :=
    hSpaceMid.trans hFlush.space
  have hRel := Fclose.releaseRangesFrame hook
  have hBeforeFree : ∀ d : Nat, 1097 ≤ d → d ≤ 1609 →
      let p := a.caller.rsp - BitVec.ofNat 64 d
      memLoad inner.mem p 8 = memLoad a.caller.mem p 8 := by
    intro d lo hi
    dsimp only
    let p := a.caller.rsp - BitVec.ofNat 64 d
    have hRdP : Readable a.caller.mem p 1 := wCall.readAt (k := d) (n := 1) (by omega) (by omega)
    have hForeign := (hForeignAndOff d lo hi).1
    have hDisjAlloc : NumDisjoint (p, 1) (fp, allocationBytes) :=
      (alloc_foreign inv owned hForeign).symm
    have hApartFpOff {off len : Nat} (hEnd : off + len ≤ Musl.Stdio.fileBytes) (hOffLt : off < Musl.Stdio.fileBytes) :
        Apart a.caller.mem p 1 (fp + BitVec.ofNat 64 off) len := by
      have hOffNat : (fp + BitVec.ofNat 64 off).toNat = fp.toNat + off :=
        toNat_add_ofNat fpRd.1 hOffLt
      have hSub : Within (fp + BitVec.ofNat 64 off, len) (fp, allocationBytes) := by
        change fp.toNat ≤ _ ∧ (fp + BitVec.ofNat 64 off).toNat + len ≤ fp.toNat + allocationBytes
        rw [hOffNat]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *; omega
      exact wCall.injective.apart hRdP.1 (by rw [hOffNat]; have := fpRd.1; omega)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub hDisjAlloc)
    have hApartStack {k' n' : Nat} (hk' : k' ≤ 56) (hn' : n' ≤ 8) :
        Apart a.caller.mem p 1 (a.caller.rsp - BitVec.ofNat 64 k') n' :=
      wCall.apartAt (k := d) (n := 1) (k' := k') (n' := n') (by omega) (by omega) (by omega) (by omega) (by omega)
    -- Hop 1: `a.caller.mem` -> `cb.mem` (`fflush`)
    have hLoadCb : memLoad cb.mem p 8 = memLoad a.caller.mem p 8 := by
      apply hFlush.load hRdP.1
      intro w hw
      have hfSp : f.rsp = a.caller.rsp - 32 := flush.sp
      have hfFp : Fflush.fp f = fp := flush.file.trans context.file
      simp only [Fclose.flushRanges, StackWords.ranges, Fflush.spills, Fflush.clearWrites,
        Fclose.childSlot, Fflush.childSlot, hfFp, List.map, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hApartStack (k' := 8) (n' := 8) (by decide) (by decide)
      · exact hApartStack (k' := 16) (n' := 8) (by decide) (by decide)
      · exact hApartStack (k' := 24) (n' := 8) (by decide) (by decide)
      · exact hApartStack (k' := 32) (n' := 8) (by decide) (by decide)
      · have hEq : StackWords.slot f (1 : Fflush.Slot) = a.caller.rsp - BitVec.ofNat 64 40 := by
          unfold StackWords.slot; rw [hfSp]; dsimp; bv_omega
        rw [hEq]; exact hApartStack (k' := 40) (n' := 8) (by decide) (by decide)
      · have hEq : StackWords.slot f (2 : Fflush.Slot) = a.caller.rsp - BitVec.ofNat 64 48 := by
          unfold StackWords.slot; rw [hfSp]; dsimp; bv_omega
        rw [hEq]; exact hApartStack (k' := 48) (n' := 8) (by decide) (by decide)
      · have hEq : StackWords.slot f (3 : Fflush.Slot) = a.caller.rsp - BitVec.ofNat 64 56 := by
          unfold StackWords.slot; rw [hfSp]; dsimp; bv_omega
        rw [hEq]; exact hApartStack (k' := 56) (n' := 8) (by decide) (by decide)
      · exact hApartFpOff (off := 56) (len := 8) (by decide) (by decide)
      · exact hApartFpOff (off := 32) (len := 16) (by decide) (by decide)
      · exact hApartFpOff (off := 8) (len := 16) (by decide) (by decide)
      · exact hApartStack (k' := 32) (n' := 8) (by decide) (by decide)
    -- Hop 2: `cb.mem` -> `mid.store` (`__stdio_close`)
    have hLoadMid : memLoad mid.store p 8 = memLoad cb.mem p 8 := by
      have hCbSub : cb.rsp - 16 = a.caller.rsp - BitVec.ofNat 64 48 := by
        rw [close.sp]; unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
      apply hCloseRead p 8 hRdP.1
      change Apart cb.mem p 1 (cb.rsp - 16) 8
      rw [hCbSub]
      exact Apart.of_space' hFlush.space (hApartStack (k' := 48) (n' := 8) (by decide) (by decide))
    -- Hop 3: `mid.store` -> `inner.mem` (unlink + hook calls before `free(FILE)`)
    have hLoadInner : memLoad inner.mem p 8 = memLoad mid.store p 8 := by
      apply hRel.load hRdP.1
      intro w hw
      rw [context.previous, context.next, context.head] at hw
      simp only [Fclose.releaseRanges, Fclose.hooks, Fclose.neighborRange, Fclose.childSlot,
        Fflush.childSlot, context.file, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      apply Apart.of_space' hSpaceMidCall
      rcases hw with rfl | rfl | rfl | rfl
      · exact hApartStack (k' := 32) (n' := 8) (by decide) (by decide)
      · have hEq : StackWords.slot a.caller (4 : Fflush.Slot) - 16 = a.caller.rsp - BitVec.ofNat 64 48 := by
          unfold StackWords.slot; dsimp; bv_omega
        rw [hEq]; exact hApartStack (k' := 48) (n' := 8) (by decide) (by decide)
      · apply wCall.apartOut (k := d) (n := 1) (by omega) (by omega) (by decide)
        right
        have hSub96 : a.caller.rsp.toNat = sp.toNat - 96 := by
          rw [context.rsp]; exact rsp_sub_toNat (k := 96) (by have := frame.statics.floor; omega)
        rw [hSub96]
        change (0x4177c0 : Nat) + 8 ≤ _
        omega
      · exact hApartStack (k' := 32) (n' := 8) (by decide) (by decide)
    exact hLoadInner.trans (hLoadMid.trans hLoadCb)
  -- 4. Preserve both sentinel bytes across the tight mapped `free(FILE)` via `file_free_sentinels`.
  have hFreeRsp : (a.heap inner).call.rsp = B - BitVec.ofNat 64 152 := by
    change inner.rsp = readerSp l ds0 + 24 - BitVec.ofNat 64 152
    rw [hook.sp]
    unfold Fclose.childSlot Fflush.childSlot StackWords.slot
    rw [context.rsp]; dsimp; bv_omega
  have hFirstEq : B - 1729 = a.caller.rsp - BitVec.ofNat 64 1609 := by
    change readerSp l ds0 + 24 - 1729 = _; rw [context.rsp]; bv_omega
  have hSecondEq : B - 1217 = a.caller.rsp - BitVec.ofNat 64 1097 := by
    change readerSp l ds0 + 24 - 1217 = _; rw [context.rsp]; bv_omega
  have hFreeSent := file_free_sentinels mappedPost (B := B) (offset := 152) (.inl rfl)
    hFreeRsp (by omega) (by omega) (by
      intro j hj
      dsimp only
      have hOff : OffHeap (a.heap inner).H (a.heap inner).H (B - BitVec.ofNat 64 j).toNat := by
        change OffHeap a.H a.H _
        rw [context.heap]
        rcases List.mem_cons.mp hj with rfl | hj
        · change OffHeap H H (B - 1729).toNat
          rw [hFirstEq]; exact (hForeignAndOff 1609 (by decide) (by decide)).2
        · obtain rfl := List.mem_singleton.mp hj
          change OffHeap H H (B - 1217).toNat
          rw [hSecondEq]; exact (hForeignAndOff 1097 (by decide) (by decide)).2
      have hOut : OutsideAll [(ctxAddr, ctxSize), (errnoAddr (a.heap inner).tp, 4)]
          (B - BitVec.ofNat 64 j).toNat := by
        have hSub : (B - BitVec.ofNat 64 j).toNat = B.toNat - j := by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact rsp_sub_toNat (k := 1729) (by omega)
          · obtain rfl := List.mem_singleton.mp hj
            exact rsp_sub_toNat (k := 1217) (by omega)
        have hjLe : j ≤ 1729 := by
          rcases List.mem_cons.mp hj with rfl | hj
          · decide
          · obtain rfl := List.mem_singleton.mp hj; decide
        intro w hw
        change w ∈ [(ctxAddr, ctxSize), (errnoAddr a.tp, 4)] at hw
        rw [context.tp] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rw [hSub]
        rcases hw with rfl | rfl
        · intro hit
          dsimp only at hit
          have : (ctxAddr : BitVec 64).toNat + ctxSize < 0x419000 := by decide
          omega
        · intro hit
          dsimp only at hit
          have : (errnoAddr 0x418078).toNat + 4 < 0x419000 := by decide
          omega
      exact ⟨hOff, hOut⟩)
  -- 5. Combine with the post-free timer expirations (`lateTimers`) and `store`.
  constructor
  · change memLoad y.machine.external (B - 1729) 8 = 0
    rw [← store, Musl.memLoad_of_memory lateTimers.memory.1 lateTimers.memory.2.1,
      AfterFcloseSentinels.memLoad8_of_byte hFreeSent.1, hFirstEq,
      hBeforeFree 1609 (by decide) (by decide), ← hFirstEq, ← pre.1.2]
    exact sent.first
  · change memLoad y.machine.external (B - 1217) 8 = 0
    rw [← store, Musl.memLoad_of_memory lateTimers.memory.1 lateTimers.memory.2.1,
      AfterFcloseSentinels.memLoad8_of_byte hFreeSent.2, hSecondEq,
      hBeforeFree 1097 (by decide) (by decide), ← hSecondEq, ← pre.1.2]
    exact sent.second

end ProvableZdr.Llama2c.Parts.Checkpoint

import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticWriteTurn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessageSource
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessageFrame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenReplyMemory
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenPost
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.DirectGeometry

/-! End-to-end proof of the tokenizer's failed-open diagnostic exit from block
24 through `fprintf(stderr, "couldn't load %s\n", path)` (16,348 prefix
instructions, 1 writev syscall, 1 writev reply, 72 return instructions to block
25) and `exit(1)` (165 instructions + armed-timer expiries), total budget
`16587 + armedCount`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio PipeWrite WriteRequest Llama2c.Calls Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Llama2c.Main.Exit Llama2c.Main.BuildTokenizerSampler Mallocng

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

/-- Instruction budget from `build_tokenizer` block 24 through `fprintf` and `exit(1)`:
    `16348` (block 24 to writev) + `1` (syscall) + `1` (reply) + `72` (return to block 25) + `165` (exit(1)). -/
abbrev failedOpenBudget : Nat := 16587

/-- Amended failed-open diagnostic interface at block 24.
    Compared to `OpenPost.FailedOpenExit`:
    * uses `DiagnosticFinishAt failedOpenBudget` (`16587 + armedCount`) instead
      of the post-`fprintf` block-25 budget `165 + armedCount`;
    * adds the per-state frame hypotheses required to charge the 17-byte stderr
      writev (`Pristine`) and to format the retained `rbx` pathname (`above` and
      `CString ... "/t"`, matching `PathKeep.failedOpenCString`). -/
def FailedOpenExit (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop :=
  ∀ {ds J} {z : State image} {w},
    TokFrame l entry H₀ ds J z.machine 72 → HeapAt l ds J →
    AllocatorReplies.PhysicalFacts l z.machine → Concrete.StdioInv l z.machine J →
    Pristine l z.machine →
    (reg (atPrefix l entry) .rsp + 8 + 968).toNat ≤ (Llama2c.word w 3).toNat →
    ProvableZdr.Llama2c.CString z.machine.external (Llama2c.word w 3) (Musl.Stdio.Formats.ascii "/t") →
    (Ladder.trace P l.initial ds).ending = .exhausted → atPrefix l ds = z.machine →
    Agrees instrs.lifting z →
    Running z l.tid (Build.block 24 Fn.build_tokenizer.b24 w z.machine.external entryStack) →
    OnlyTask z.machine l.tid →
    DiagnosticFinishAt failedOpenBudget l ds (atPrefix l entry) z.machine

private theorem liveOpen : ∀ i ∈ ([4, 22, 53] : List Nat),
    (i, i) ∈ entryMap (Fn.build_tokenizer.live 24) := by
  decide +kernel

private theorem block24Val {y : State image} {tid v m}
    (active : AtThread tid y (Build.block 24 Fn.build_tokenizer.b24 v m entryStack))
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([4, 22, 53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = v[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i (liveOpen i member)).2.symm

private theorem expiredPipes {a b : KernelData} (h : TimersExpired a b) : b.pipes = a.pipes := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem stdioToV5 {l s J} (stdio : Concrete.StdioInv l s J)
    (emptyIn : field s.external stdin 8 64 = field s.external stdin 16 64) :
    PipeStdioInv l (FileHeap.owns J) [] s := by
  obtain ⟨consumed, _, inputEq⟩ := stdio.input
  refine {
    staticIn := stdio.staticIn
    staticOut := stdio.staticOut
    staticErr := stdio.staticErr
    references := stdio.references
    pipes := stdio.endpoints
    stderrLbf := stdio.staticErr.stderrLbf rfl
    noThreads := stdio.threads
    needLocks := stdio.locks
    listLock := stdio.listLock
    listHead := stdio.listHead
    links := stdio.noFiles
    distinct := .nil
    kinds := .nil
    two := by decide
    heapFiles := by simp
    slotsApart := by simp
    staticApart := by simp
    input := ⟨consumed, [], ⟨by simp [emptyIn], by simp, by simp⟩, by simpa using inputEq⟩
    budget := stdio.budget
  }

/-- End-to-end proof of `FailedOpenExit` from block 24 through `fprintf`,
    its `writev` syscall/reply, block 25, and `exit(1)`. -/
theorem failedOpenExit {l : Launch} {entry : List Decision} {H₀ : HeapState}
    (abi : (reg (atPrefix l entry) .rsp + 8 + 968).toNat % 16 = 8)
    (top : (reg (atPrefix l entry) .rsp + 8 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit) :
    FailedOpenExit l entry H₀ := by
  intro ds J z w frame _ phys stdio pristine above path _ at_ ag run only
  have act : AtThread l.tid z (Build.block 24 Fn.build_tokenizer.b24 w z.machine.external entryStack) := ⟨ag, run⟩
  let base : BitVec 64 := reg (atPrefix l entry) .rsp + 8 + 968
  let callerArgs : Regs := Vector.ofFn fun i => if i.val = 4 then ⟨64, base⟩ else ⟨64, 0⟩
  let caller : Call := ⟨callerArgs, z.machine.external⟩
  have callerRsp : caller.rsp = base := by
    unfold Call.rsp Llama2c.word
    simp [caller, callerArgs]
  have spEq : Llama2c.word w 4 = base - BitVec.ofNat 64 1048 := by
    have w4 : Llama2c.word w 4 = reg z.machine .rsp := by
      have eq := congrArg (Value.get 64) (block24Val act 4 (by decide) (by decide))
      exact eq.symm.trans (argsOf_get64 _ 4 (by decide))
    rw [w4, frame.rsp]; unfold base; bv_omega
  have fsEq : Llama2c.word w 53 = 0x418078 := by
    have eq := congrArg (Value.get 64) (block24Val act 53 (by decide) (by decide))
    exact eq.symm.trans frame.fs
  have dfEq : w[22].get 1 = 0 := by
    have eq := congrArg (Value.get 1) (block24Val act 22 (by decide) (by decide))
    exact eq.symm.trans frame.df
  have stdoutZero : stdoutPending z.machine = 0 := by
    have h := pristine.output; omega
  have stdioV5 : PipeStdioInv l (FileHeap.owns J) [] z.machine :=
    stdioToV5 stdio frame.beforeChat.empty
  have diagRet : DiagnosticReturn l .openFile 0 w z.machine.external 0 :=
    DiagnosticReturn.ofRow frame.heap frame.layout spEq (by decide) fsEq stdioV5
      frame.beforeChat.empty stdoutZero (fun h => nomatch h) frame.shutdown frame.tid
  have diagKern : DiagnosticKernel l z.machine.external := DiagnosticKernel.ofRow frame.kernel
  let o0 : Build.Out := ⟨w, none, z.machine.external⟩
  have errRef := stdio.references (0x416fc0, stderr) (by simp)
  obtain ⟨p, vf, mid, inner, u11, entryP, past, pcP, rspP, memP, keptP, flushRoom, flush, _, _,
      writevFor, span16348, liveBuffer, winMid, footerMid, wordAtMid, writeMid, prep⟩ :=
    PrintRegion.openMessageWritevSpan caller w o0 entryStack
      (callerRsp.symm ▸ spEq) (callerRsp.symm ▸ frame.heap.window)
      (callerRsp.symm ▸ abi) (callerRsp.symm ▸ frame.layout.stackBase)
      (callerRsp.symm ▸ above) path stdio.staticErr stdio.rodata errRef.1 errRef.2 dfEq
  obtain ⟨inputW, lowRet, shape17, regs11, w11, u11Eq, sys11, req11, _⟩ :=
    openMessagePacket flushRoom flush writevFor
  subst u11Eq
  obtain ⟨Wprep, editsPrep⟩ := prep.edits
  have pushInner : KeptBytes mid.store inner.mem [(Vfprintf.coreSlot vf, 8)] :=
    flush.memory ▸ KeptBytes.store ..
  have allEdits := editsPrep.trans pushInner
  obtain ⟨bInner, eqInner⟩ := allEdits.eq
  obtain ⟨sp, sel0, _⟩ := frame.kernel.toKernelStore.space
  have selInner : inner.mem.currentSpace? = some sp := by rw [eqInner]; exact sel0
  have allocInner : ∀ a bp off, Memory.location (Memory.space inner.mem) a = some (bp, off) →
      bp < inner.mem.backing.nextPage := fun a bp off found => by
    rw [allEdits.nextPage]
    exact frame.kernel.toKernelStore.allocatedMappings a bp off (by rwa [allEdits.space] at found)
  have pRspUser : p.rsp.toNat ≤ AddressSpace.userAddressLimit := by
    have pEq : p.rsp = base - BitVec.ofNat 64 1056 := by
      rw [rspP]; unfold Build.slot; rw [spEq]; bv_omega
    have atBase := frame.heap.window.at_ (k := 1056) (by decide)
    rw [pEq, atBase]; omega
  obtain ⟨src, winInner⟩ :=
    openMessageSource past winMid flush flushRoom liveBuffer writevFor pRspUser selInner allocInner
  have innerFs : Llama2c.word inner.args 53 = 0x418078 :=
    (congrArg Prod.fst flush.ctrl).trans
      ((congrArg Prod.fst past.child.saved.2.2.2.2.2.2).trans
        ((congrArg (Value.get 64) (keptP.get 53 (by decide) (by decide))).trans fsEq))
  have innerRspNat : inner.rsp.toNat = (Vfprintf.coreSlot vf).toNat := congrArg BitVec.toNat flush.sp
  have innerLow : 0x419000 ≤ inner.rsp.toNat - 992 := by
    have fl := prep.floor; omega
  have innerReadLow : ∀ a : Ptr, ∀ n : Nat, a.toNat + n / 8 ≤ 0x419000 →
      NumDisjoint (a, n / 8) (stderr, Musl.Stdio.fileBytes) →
      memLoad inner.mem a n = memLoad z.machine.external a n := by
    intro a n bound offErr
    have lim := Nat.le_trans bound (by decide : 0x419000 ≤ Memory.userLimit)
    have fl := prep.floor
    have hiSlot := flushRoom.stack.high
    have pastPush : memLoad inner.mem a n = memLoad mid.store a n := by
      apply pushInner.load_disj flushRoom.stack.injective lim
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨hiSlot, .inl (by change a.toNat + n / 8 ≤ (Vfprintf.coreSlot vf).toNat; omega)⟩
    exact pastPush.trans (prep.reads a n bound offErr)
  have errnoInner : Musl.errnoSlot inner.mem (Llama2c.word inner.args 53) = 0x4180ac := by
    rw [Musl.errnoSlot, innerFs, innerReadLow 0x418078 64 (by decide) (.inr (by decide)), frame.heap.errno.2.1]
    decide
  have tlsInner : Tls inner.mem (Llama2c.word inner.args 53) inner.rsp 992 8 :=
    ⟨by rw [innerFs]; exact allEdits.readable frame.heap.errno.1,
     by rw [innerFs]; exact ⟨by decide, .inl (Nat.le_trans (by decide) innerLow)⟩,
     by rw [errnoInner]; exact allEdits.writable frame.heap.errno.2.2.2,
     by rw [errnoInner]; exact ⟨by decide, .inl (Nat.le_trans (by decide) innerLow)⟩⟩
  have scratch : Scratch inner := directScratch winInner (by decide) tlsInner
  have preparedErrno : Musl.errnoSlot (prepared inner) (Llama2c.word inner.args 53) = 0x4180ac := by
    unfold Musl.errnoSlot at errnoInner ⊢
    rw [winInner.loadOut (WriteRequest.frame inner) (slotsIn inner rfl (by decide) (by decide) _) tlsInner.fsOut]
    exact errnoInner
  have count17 : byteCount inner = 17 := by
    rw [← entries_sum, shape17]; rfl
  have fits17 : (Llama2c.pipeBytes z.machine l.ports.sink).length + 17 ≤ Spec.Llama2c.outMax := by
    have h := pristine.output
    have small : 17 ≤ Spec.Llama2c.outMax := by decide
    omega
  have pipeEnv : PipeWrite.Environment inner 2 l.ports.sink := by
    refine ⟨?_, count17 ▸ (by decide), ?_, ?_, ?_⟩
    · rw [count17, eqInner]
      let atInner : KernelState := {z.machine with external := {z.machine.external with backing := bInner}}
      have fd : PipeFrame l atInner :=
        ⟨stdio.endpoints.stdin, stdio.endpoints.stdout, stdio.endpoints.stderr, stdio.endpoints.identities,
         stdio.endpoints.source, stdio.endpoints.closed, stdio.endpoints.sink, stdio.endpoints.reader⟩
      exact Sink.ofFrame fd run.current (.inr rfl) fits17
    · rw [eqInner]; exact frame.kernel.pipeQuiet.1.current
    · rw [eqInner]; exact fun t _ => frame.kernel.toKernelStore.noHandler t _
    · rw [eqInner]; exact ⟨frame.kernel.toKernelStore.noKvm.files, frame.kernel.toKernelStore.noKvm.vms⟩
  have reserve17 : ∀ {s prior} (_ : s.external.current = some l.tid)
      (_ : TimersExpired (prepared inner) prior) (_ : PhaseChanged prior s.external l.tid),
      (Llama2c.pipeBytes s l.ports.sink).length + stdoutPending s + 17 ≤ Spec.Llama2c.outMax := by
    intro s prior cur times phase
    have physM := phase.memory (phase.current.symm.trans cur)
    obtain ⟨bPrep, eqPrep⟩ := (allEdits.trans (WriteRequest.frame inner)).eq
    have pipeEq : s.external.pipes = z.machine.external.pipes :=
      (congrArg KernelData.pipes phase.eq_tasks).trans ((expiredPipes times).trans (by rw [eqPrep]))
    have sinkEq : Llama2c.pipeBytes s l.ports.sink = Llama2c.pipeBytes z.machine l.ports.sink := by
      simp only [Llama2c.pipeBytes, KernelData.pipe?, pipeEq]
    have loadOut (a : Ptr) (bound : a.toNat + 8 ≤ 0x419000) (offErr : NumDisjoint (a, 8) (stderr, Musl.Stdio.fileBytes)) :
        memLoad s.external a 64 = memLoad z.machine.external a 64 := by
      rw [Musl.memLoad_of_memory (physM.1.trans times.memory.1) (physM.2.trans times.memory.2.1)]
      rw [winInner.loadOut (WriteRequest.frame inner) (slotsIn inner rfl (by decide) (by decide) _)
        ⟨Nat.le_trans bound (by decide), .inl (Nat.le_trans bound innerLow)⟩]
      exact innerReadLow a 64 bound offErr
    have stdoutEq : stdoutPending s = stdoutPending z.machine := by
      unfold stdoutPending filePending
      rw [loadOut (0x417220 + 40) (by decide) (.inr (by decide)),
          loadOut (0x417220 + 56) (by decide) (.inr (by decide))]
    rw [sinkEq, stdoutEq]
    have h := pristine.output
    have small : 17 ≤ Spec.Llama2c.outMax := by decide
    omega
  have travel0 : TravelReady l z.machine :=
    ⟨phys.safe, diagKern.ready, only, diagKern.owner, diagKern.sockets, diagKern.files⟩
  let used0 := (Llama2c.pipeBytes z.machine l.ports.sink).length
  have stream0 : StreamKernel l used0 z.machine :=
    ⟨stdio.endpoints, frame.kernel.pipeQuiet, frame.kernel.noHandler l.tid, rfl, diagKern.space,
      frame.kernel.allocatedMappings⟩
  have store0 : Concrete.KernelStore z.machine := frame.kernel.toKernelStore
  apply diagnosticFinishAt_of_exitPath _ at_
  have fullPath : ExitPath l z.machine (16348 + 239 + armedCount z.machine.external) := by
    refine spanToCutTimers (Q := fun s => StreamKernel l used0 s ∧ Concrete.KernelStore s)
      (fun ⟨sk, ks⟩ ns => ⟨sk.after ns, kernelStoreAfterNative ks ns⟩)
      (fun dl tm ⟨sk, ks⟩ hit target => ⟨sk.expired dl tm hit target, kernelStoreExpired ks _ _ dl tm⟩)
      span16348 (suffix := 239) ?_ ag run travel0 ⟨stream0, store0⟩
    intro y11 ag11 run11 travel11 ⟨stream11, store11⟩ times11
    refine streamCallTimers (u := WriteRequest.block 11 Fn.__stdio_write.b11 w11 (prepared inner)
        (Vfprintf.writeFrames (Print.frames true (Build.frames 25 0x404525 entryStack))))
      WriteRequest.syscallSite (writerSyscallStep sys11) (fun _ => writerSyscallPC ..)
      (suffix := 238) (fun regs num live => req11.capture num live)
      ?_ (239 + armedCount y11.machine.external) ag11 run11 travel11 stream11 store11 times11 (by omega)
    intro yPend regsPend prior agPend travelPend streamPend storePend pending capturedReq timesPend phasePend
    refine stderrWritePending inputW src scratch pipeEnv lowRet shape17 (by decide) capturedReq
      reserve17 (suffix := 237) ?_ (238 + armedCount yPend.machine.external) agPend travelPend
      streamPend storePend pending timesPend phasePend (by omega)
    intro yBefore zAfter raw k w12 o answers ag12 run12 travel12 _ _ _ walk39 post
    have errnoLow : (Musl.errnoSlot (prepared inner) (Llama2c.word inner.args 53)).toNat + 4 ≤ inner.rsp.toNat := by
      rw [preparedErrno]; change 0x4180ac + 4 ≤ inner.rsp.toNat; have fl := prep.floor; omega
    obtain ⟨⟨filePost, rdPost, footPost⟩, ⟨retRdPost, retWordPost, _⟩⟩ :=
      openMessageFooter flushRoom flush past (winMid.shrink (by decide) (by decide))
        footerMid wordAtMid writeMid scratch errnoLow post
    obtain ⟨result, out, abiVf, storeVf, abiP, storeP, _, span72⟩ :=
      PrintRegion.openMessageReturnSpan entryStack entryP past pcP flush flushRoom.call.push
        post walk39 filePost rdPost footPost retRdPost retWordPost
    refine (spanToCutTimers (Q := fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
      span72 (suffix := 165) ?_ ag12 run12 travel12 trivial).weaken (by omega)
    intro z25 ag25 run25 travel25 _ elapsed
    let out25 : Vfprintf.Out := {out with store := z25.machine.external}
    have elapsed' : TimersExpired result.store out25.store := storeP ▸ elapsed
    have abi25 : p.Returns out25 := abiP
    have timersInner : ReachableTimersQuiet {z.machine with external := inner.mem} l.tid := by
      rw [eqInner]; exact frame.kernel.timers
    have pipeTemp : Vfprintf.PipeTempPost {z.machine with external := inner.mem} l.tid vf inner result :=
      Vfprintf.pipeTempPost rfl timersInner post abiVf storeVf
    obtain ⟨sp', fs', ready25, quiet25, view25, err25, loads25⟩ :=
      failedOpenReplyMemory prep flushRoom flush scratch diagKern diagRet.fs diagRet.self.2
        keptP rspP past pipeTemp abi25 elapsed'
    have post25 : DiagnosticReturn l .openFile 0 out25.values out25.store 0 := by
      refine diagRet.afterPrint sp' fs' view25 ?_ err25 (fun h => nomatch h)
      intro a bits _ where_ off
      exact loads25 a bits (where_.resolve_right (fun h => nomatch h))
        (off _ (by simp [diagnosticWrites])) (off _ (by simp [diagnosticWrites]))
    exact diagnosticStatusOne entryStack post25 ag25 run25 travel25
      (show ReachableTimersQuiet z25.machine l.tid from quiet25) ready25.space
  exact fullPath.weaken (by unfold failedOpenBudget; omega)

/-- Convenience wrapper taking `CutState l .tokenizer entry H₀` directly. -/
theorem failedOpenExitOfCut {l : Launch} {entry : List Decision} {H₀ : HeapState}
    (cut : CutState l .tokenizer entry H₀) : FailedOpenExit l entry H₀ :=
  failedOpenExit cut.extra.1.abi cut.extra.1.top

end ProvableZdr.Llama2c.BuildTokenizer.Machine

import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticWriteTurn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FwritexRegion
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortCharge
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadPost

/-! End-to-end proof of the tokenizer's short-read diagnostic exit from block 22
through `fwrite("failed read\n", 1, 12, stderr)` (112 prefix instructions, 1
writev syscall, 1 writev reply, 57 return instructions to block 23) and
`exit(1)` (165 instructions + armed-timer expiries), total budget `336 +
armedCount`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio PipeWrite WriteRequest Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Llama2c.Main.Exit Llama2c.Main.BuildTokenizerSampler Mallocng

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

/-- Instruction budget from `build_tokenizer` block 22 through `fwrite` and `exit(1)`:
    `112` (block 22 to writev) + `1` (syscall) + `1` (reply) + `57` (return to block 23) + `165` (exit(1)). -/
abbrev shortReadBudget : Nat := 336

/-- Amended short-read diagnostic interface at block 22.
    Compared to `ReadPost.ShortReadExit`:
    * uses `DiagnosticFinishAt shortReadBudget` (`336 + armedCount`) instead of
      the post-`fwrite` block-23 budget `165 + armedCount`;
    * adds `Pristine l z.machine` to charge the 12-byte stderr `writev` and
      confirm `stdoutPending = 0` (`FileStateAt` already carries `Pristine`).
    Readability of `"failed read\n"` at `0x41306a` is derived internally from
    `frame.heap.keepMapped` (`Mode.Test.generate.literal = 0x4130ed`, same page). -/
def ShortReadExit (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop :=
  ∀ {ds J} {z : State image} {w fp},
    TokFrame l entry H₀ ds J z.machine 72 → HeapAt l ds J →
    Calls.AllocatorReplies.PhysicalFacts l z.machine →
    PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] z.machine →
    ExitFile.consumed z.machine.external fp →
    Pristine l z.machine →
    (Ladder.trace P l.initial ds).ending = .exhausted → atPrefix l ds = z.machine →
    Agrees instrs.lifting z →
    Running z l.tid (Build.block 22 Fn.build_tokenizer.b22 w z.machine.external entryStack) →
    OnlyTask z.machine l.tid →
    DiagnosticFinishAt shortReadBudget l ds (atPrefix l entry) z.machine

private theorem liveShort : ∀ i ∈ ([4, 5, 22, 53] : List Nat),
    (i, i) ∈ entryMap (Fn.build_tokenizer.live 22) := by
  decide +kernel

private theorem block22Val {y : State image} {tid v m}
    (active : AtThread tid y (Build.block 22 Fn.build_tokenizer.b22 v m entryStack))
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([4, 5, 22, 53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = v[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i (liveShort i member)).2.symm

/-- End-to-end proof of `ShortReadExit` from block 22 through `fwrite`,
    its `writev` syscall/reply, block 23, and `exit(1)`. -/
theorem shortReadExit {l : Launch} {entry : List Decision} {H₀ : HeapState}
    (top : (reg (atPrefix l entry) .rsp + 8 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit) :
    ShortReadExit l entry H₀ := by
  intro ds J z w fp frame _ phys stdio consumed pristine _ at_ ag run only
  have literal : Readable z.machine.external 0x41306a 12 := by
    have gen := frame.heap.keepMapped (ProvableZdr.Llama2c.Main.Mode.Test.generate.literal, 9)
      (by simp [frameKeep])
    obtain ⟨mp, hmp, hperm⟩ := gen.2 0 (by decide)
    refine ⟨by decide, fun i hi => ⟨mp, ?_, hperm⟩⟩
    change (Memory.space z.machine.external).mapping? ((0x41306a + i) / BackingStore.pageSize) = some mp
    have eqPage : (0x41306a + i) / BackingStore.pageSize =
        ((ProvableZdr.Llama2c.Main.Mode.Test.generate.literal : BitVec 64).toNat + 0) / BackingStore.pageSize := by
      change (0x41306a + i) / 4096 = (0x4130ed + 0) / 4096
      omega
    rw [eqPage]
    exact hmp
  have act : AtThread l.tid z (Build.block 22 Fn.build_tokenizer.b22 w z.machine.external entryStack) := ⟨ag, run⟩
  have spEq : Llama2c.word w 4 = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1048 := by
    have w4 : Llama2c.word w 4 = reg z.machine .rsp := by
      have eq := congrArg (Value.get 64) (block22Val act 4 (by decide) (by decide))
      exact eq.symm.trans (argsOf_get64 _ 4 (by decide))
    rw [w4, frame.rsp]; bv_omega
  have fsEq : Llama2c.word w 53 = 0x418078 := by
    have eq := congrArg (Value.get 64) (block22Val act 53 (by decide) (by decide))
    exact eq.symm.trans frame.fs
  have stdoutZero : stdoutPending z.machine = 0 := by
    have h := pristine.output; omega
  have diagRet : DiagnosticReturn l .short fp w z.machine.external 0 :=
    DiagnosticReturn.ofRow frame.heap frame.layout spEq (by decide) fsEq stdio
      frame.beforeChat.empty stdoutZero (fun _ => consumed) frame.shutdown frame.tid
  have diagKern : DiagnosticKernel l z.machine.external := DiagnosticKernel.ofRow frame.kernel
  have outsideFile : NumDisjoint (fp, Musl.Stdio.fileBytes) (stderr, Musl.Stdio.fileBytes) ∧
      NumDisjoint (fp, Musl.Stdio.fileBytes) (0x4180ac, 4) :=
    shortFileApart frame.heap frame.layout stdio
  have userW : (Llama2c.word w 4).toNat ≤ AddressSpace.userAddressLimit := by
    have atBase := frame.heap.window.at_ (k := 1048) (by decide)
    rw [spEq, atBase]; omega
  have errRef := stdio.references (0x416fc0, stderr) (by simp)
  obtain ⟨c, core, writer, w11, regs11, mem, rsp, pc, kept, fpEq, _, _, _, site, span112, sys11, req11⟩ :=
    FwritexRegion.shortMessageSpan w z.machine.external entryStack diagRet.window diagRet.floor
      stdio.staticErr errRef.1 errRef.2
  have fits : (Llama2c.pipeBytes z.machine l.ports.sink).length + 12 ≤ Spec.Llama2c.outMax := by
    have h := pristine.output
    have small : 12 ≤ Spec.Llama2c.outMax := by decide
    omega
  have room : ShortWriteRoom c core writer l.tid l.ports.sink :=
    ShortWriteRoom.ofEntry diagRet.window diagRet.floor userW literal diagRet.fs
      frame.heap.errno.1 frame.heap.errno.2.1 frame.heap.errno.2.2.2
      frame.kernel.toKernelStore stdio.pipes run.current fits
      frame.kernel.pipeQuiet frame.kernel.timers mem rsp pc kept fpEq site
  obtain ⟨sp, src⟩ := room.source
  have travel0 : TravelReady l z.machine :=
    ⟨phys.safe, diagKern.ready, only, diagKern.owner, diagKern.sockets, diagKern.files⟩
  let used0 := (Llama2c.pipeBytes z.machine l.ports.sink).length
  have stream0 : StreamKernel l used0 z.machine :=
    ⟨stdio.pipes, frame.kernel.pipeQuiet, frame.kernel.noHandler l.tid, rfl, diagKern.space,
      frame.kernel.allocatedMappings⟩
  have store0 : Concrete.KernelStore z.machine := frame.kernel.toKernelStore
  apply diagnosticFinishAt_of_exitPath _ at_
  have fullPath : ExitPath l z.machine (112 + 224 + armedCount z.machine.external) := by
    refine spanToCutTimers (Q := fun s => StreamKernel l used0 s ∧ Concrete.KernelStore s)
      (fun ⟨sk, ks⟩ ns => ⟨sk.after ns, kernelStoreAfterNative ks ns⟩)
      (fun dl tm ⟨sk, ks⟩ hit target => ⟨sk.expired dl tm hit target, kernelStoreExpired ks _ _ dl tm⟩)
      span112 (suffix := 224) ?_ ag run travel0 ⟨stream0, store0⟩
    intro y11 ag11 run11 travel11 ⟨stream11, store11⟩ times11
    refine streamCallTimers (u := WriteRequest.block 11 Fn.__stdio_write.b11 w11 (prepared writer)
        (Fwrite.frames (Build.frames 23 0x404505 entryStack)))
      WriteRequest.syscallSite (writerSyscallStep sys11) (fun _ => writerSyscallPC ..)
      (suffix := 223) (fun regs num live => req11.capture num live)
      ?_ (224 + armedCount y11.machine.external) ag11 run11 travel11 stream11 store11 times11 (by omega)
    intro yPend regsPend prior agPend travelPend streamPend storePend pending capturedReq timesPend phasePend
    have shape : WriteRequest.entries writer = Llama2c.ReadCheckpoint.diagnosticBuffers 0x41306a 12 false := site.vector
    refine stderrWritePending site.input src room.scratch room.pipe site.lowRet shape (by decide) capturedReq
      (fun {s prior'} cur ts ph => shortMessageReserve diagRet.window diagRet.floor pristine mem rsp fpEq site cur ts ph)
      (suffix := 222) ?_ (223 + armedCount yPend.machine.external) agPend travelPend streamPend storePend
      pending timesPend phasePend (by omega)
    intro yBefore zAfter raw k w12 o answers ag12 run12 travel12 packet buffers returned walk39 post
    obtain ⟨result, retAbi, memEq, rvEq, span57⟩ :=
      FwritexRegion.fwriteReturnSpan entryStack pc room.saved room.scratch post walk39
    refine (spanToCutTimers (Q := fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
      span57 (suffix := 165) ?_ ag12 run12 travel12 trivial).weaken (by omega)
    intro z23 ag23 run23 travel23 _ elapsed
    let out23 : CFG.Output Value KernelData Reg.count := {result with store := z23.machine.external}
    have elapsed' : TimersExpired o.store out23.store := memEq ▸ elapsed
    have abi23 : c.Returns out23 := retAbi
    have reply23 : DirectReturned instrs.lifting 0x41306a 12 c writer l.tid l.ports.sink
        (Build.frames 23 0x404505 entryStack) yBefore.machine answers out23 :=
      ⟨abi23, site.vector, packet, ⟨sp, buffers⟩,
       ⟨yBefore, zAfter, raw, k, w12, o, rfl, returned, post, rvEq, elapsed'⟩,
       expiredReachableTimers (s := {yBefore.machine with external := o.store}) elapsed'
         (post.reachable (room.quiet yBefore.machine))⟩
    have push : KeptBytes z.machine.external c.mem [(Build.slot w, 8)] := mem ▸ KeptBytes.store ..
    obtain ⟨sp', fs', view, err, loads⟩ := shortReplyMemory diagRet.window diagRet.floor diagRet.fs
      diagRet.self.2 mem rsp fpEq kept site room.scratch reply23
    obtain ⟨ready23, quiet23⟩ := shortReplyKernel (diagKern.kept push) site reply23
    have post23 := diagRet.afterPrint sp' fs' view (fun a bits low _ => loads a bits low) err (fun _ => outsideFile)
    exact diagnosticStatusOne entryStack post23 ag23 run23 travel23
      (show ReachableTimersQuiet z23.machine l.tid from quiet23) ready23.space
  exact fullPath.weaken (by unfold shortReadBudget; omega)

/-- Convenience wrapper taking `CutState l .tokenizer entry H₀` directly. -/
theorem shortReadExitOfCut {l : Launch} {entry : List Decision} {H₀ : HeapState}
    (cut : CutState l .tokenizer entry H₀) : ShortReadExit l entry H₀ :=
  shortReadExit cut.extra.1.top

end ProvableZdr.Llama2c.BuildTokenizer.Machine

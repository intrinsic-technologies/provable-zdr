import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Admission
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Returns
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Transport
import ProvableZdr.Llama2c.Main.Cleanup.ReleaseStdio

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.BuildTokenizer.Machine Cleanup

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

private theorem returnedFS {c : Call} {o} (abi : c.Returns o) :
    word o.values 53=word c.args 53 :=
  congrArg Prod.fst abi.2.2.2.2.2.2.2.2

/-- The sorted-index return reconstructs the next cut from the frame,
receipt history and ABI of that same physical return. -/
theorem rowReturn {l row finish I J y o}
    (cut : CutState l .freeTokenizer row I)
    (ex : (Ladder.trace P l.initial finish).ending=.exhausted) (state : atPrefix l finish=y.machine)
    (ag : Agrees Img.instrs.lifting y) (run : Running y l.tid (LegPlans.Site.freeTokenizer.back o []))
    (safe : Safe l.initial y.machine l.tid l.ports) (pipe : PipeFrame l y.machine)
    (abi : (callAt (atPrefix l row)).Returns o) (df : o.values[22].get 1=0)
    (fr : FreeFrame l (reg (atPrefix l row) .rsp+8) (atPrefix l row).external o.store J)
    (acc : Transport l (atPrefix l row) o.store)
    (heap : HeapAt l finish J) (receipts : WalkReceipts l finish row finish)
    (budget : BudgetAt l .freeTokenizer J) : RowReturn l .freeTokenizer (atPrefix l row) row finish J := by
  let s := atPrefix l row
  let z := atPrefix l finish
  change z=y.machine at state
  let base := reg s .rsp+8
  obtain ⟨⟨res,tr,_⟩,_⟩ := (show FreeTokenizerSlot l I s from cut.extra)
  obtain ⟨rsp,bx,fs,dfReg,rip,stored⟩ := registers ag run
  have sp : reg z .rsp=base := state ▸ rsp.trans (abi.2.1.trans (congrArg (fun p : BitVec 64 => p+8) (callAt_rsp s)))
  have memory : z.external=o.store := state ▸ stored
  have frame : FreeFrame l base s.external z.external J := by rw [memory]; exact fr
  have access : Transport l s z.external := by rw [memory]; exact acc
  have bxRet : word o.values 3=word (callAt s).args 3 := abi.2.2.1
  have fsRet : word o.values 53=word (callAt s).args 53 := returnedFS abi
  have rb : reg z .rbx=base+80 := state ▸ bx.trans (bxRet.trans ((argsOf_get64 (ThreadContext.capture s) 3 (by decide)).trans tr.object))
  have extra_ : TokenizerFreedSlot l J z := survivors (s:=s) (z:=z) frame res tr sp rb (state ▸ fs.trans (fsRet.trans res.fs))
    (state ▸ (congrArg (Value.get 1) dfReg).trans df) access.model
  have bytes := Llama2c.RunState.ByteFrame.keptMono frame.kept (fun r (hr : r∈Musl.Stdio.FileHeap.staticRanges) =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))))
  have streams : StdioInv l z J := by
    apply stdioAfterRelease cut.files access.permissions bytes ⟨frame.image,frame.here.window.injective⟩ (state ▸ pipe)
    rintro id ⟨q,seen⟩
    change Llama2c.pipeBytes z id=Llama2c.pipeBytes s id
    simp only [Llama2c.pipeBytes,seen,access.pipes seen]
  have pc : AtPC l z Cut.tokenizerFreed.pc := ⟨⟨finish,ex,rfl⟩,state ▸ run.current,state ▸ run.user,state ▸ rip⟩
  obtain ⟨reads,tid⟩ := shutdown frame cut.shutdown (cut.tid (by decide))
  have built := (show BeforeTransformer l J z (reg z .rsp) from extra_).2
  have safeZ : Safe l.initial z l.tid l.ports := state ▸ safe
  have enters : Reentry z := state ▸ Reentry.ofRunning Img.instrs rfl ag run .tokenizerFreed rip
  exact ⟨⟨pc,trivial,safeZ⟩,sp,streams.budget,heap,receipts,budget,streams,
    KernelFacts.of_store access.kernel rfl,enters,
    saved cut.saved receipts.prefix frame sp,reads,tid,fun cold => (built.initialized heap.inv cold).elim,extra_⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree

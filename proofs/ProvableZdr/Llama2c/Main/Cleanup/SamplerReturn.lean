import ProvableZdr.Llama2c.Main.Cleanup.SamplerLog
import ProvableZdr.Llama2c.Main.Cleanup.NativeEntry
import ProvableZdr.Llama2c.Main.Cleanup.SamplerAdmission
import ProvableZdr.Llama2c.Main.Cleanup.SamplerSurvivors
import ProvableZdr.Llama2c.Main.Cleanup.SamplerSaved
import ProvableZdr.Llama2c.Main.Cleanup.SamplerStdio
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

private theorem callerArgument {l ds H} (cut : CutState l .freeSampler ds H) :
    let s := atPrefix l ds
    reg s .rdi=memLoad s.external (reg s .rsp+8+56) 64 := by
  dsimp only
  obtain ⟨_,_,_,_,arg,sp,_,_⟩ := cut.saved
  change reg (atPrefix l ds) .rsp+8=_ at sp
  rw [sp]; exact arg

private theorem samplerBackABI {l s z H o J}
    (post : HeapPost (freeCallAt l H s) o J freeScratch none)
    (sp : reg z .rsp=word o.values 4) (bx : reg z .rbx=word o.values 3) (bp : reg z .rbp=word o.values 5) :
    reg z .rsp=reg s .rsp+8 ∧ reg z .rbx=reg s .rbx ∧ reg z .rbp=reg s .rbp := by
  have rsp := freeCallAt_rsp l H s
  obtain ⟨_,afterSp,saved⟩ := post.returns
  exact ⟨sp.trans (afterSp.trans (congrArg (fun r : BitVec 64 => r+8) rsp)),
    bx.trans (saved.1.trans (argsOf_get64 _ 3 (by decide))),
    bp.trans (saved.2.1.trans (argsOf_get64 _ 5 (by decide)))⟩

/-- At the physical RET of the public free, use that invocation's native post to
    reconstruct the complete sampler back cut and to pop its receipt. -/
theorem samplerReturn {l ds H finish y o rs}
    (cut : CutState l .freeSampler ds H) (at_ : At l .freeSampler (atPrefix l ds))
    (state : atPrefix l finish=y.machine) (ex : (Ladder.trace P l.initial finish).ending=.exhausted)
    (ag : Agrees Img.instrs.lifting y)
    (run : Running y l.tid (LegPlans.Site.freeSampler.back o []))
    (safe : Safe l.initial y.machine l.tid l.ports) (pipe : PipeFrame l y.machine)
    (pay : AtPC l (atPrefix l finish) Cut.samplerFreed.pc → BuildTokenizerSampler.poppedAt l ds finish →
      ReturnedCall l ds finish none ∧ WalkReceipts l finish ds finish)
    (native_ : (freeSpec (HeapReply (some l.tid))).post (freeCallAt l H (atPrefix l ds)) o rs) :
    ∃ J, RowReturn l .freeSampler (atPrefix l ds) ds finish J := by
  let s := atPrefix l ds
  obtain ⟨_,J,hp,allocs,bytes⟩ := native_
  obtain ⟨spReg,bxReg,bpReg,fs,df,rip,mem⟩ := Cleanup.samplerBackRegisters ag run
  have retPC := Epilogue.loadSaved (v:=Cut.samplerFreed.pc) at_.2.1
  obtain ⟨pop,bx,bp⟩ := samplerBackABI hp spReg bxReg bpReg
  have pc : AtPC l (atPrefix l finish) Cut.samplerFreed.pc := by
    refine ⟨⟨finish,ex,rfl⟩,state ▸ run.current,state ▸ run.user,state ▸ rip⟩
  have popped : BuildTokenizerSampler.poppedAt l ds finish := ⟨state ▸ pop,pc.rip.trans retPC.symm⟩
  obtain ⟨call,receipts⟩ := pay pc popped
  have memory : (atPrefix l finish).external=o.store := by rw [show (atPrefix l finish)=y.machine from state]; exact mem
  have freed : Released l ds finish H J := ⟨call,popped.2,by rw [memory]; exact hp.inv,hp.dataBase,hp.charge⟩
  have rsp : reg (atPrefix l finish) .rsp=reg s .rsp+8 := state ▸ pop
  obtain ⟨⟨frame,transformer,_,_,_⟩,_,_⟩ := cut.extra
  have stack := samplerResources frame cut.heap.inv hp memory rsp (state ▸ fs) (state ▸ congrArg (Value.get 1) df)
  have filtered : J.allocs=H.allocs.filter (·.1 != reg s .rdi) := freeCallAt_rdi l H s ▸ allocs
  have extra_ := samplerSurvivors cut.extra cut.heap.inv hp filtered bytes (callerArgument cut) memory rsp
    (state ▸ bx) (state ▸ bp) stack
  have streams := samplerStdio cut.files frame cut.heap.inv hp memory (state ▸ pipe)
  have kernel := kernelAfterHeap cut.kernel at_.1.current cut.heap.inv.1 rfl rfl memory hp
  obtain ⟨reads,tid⟩ := samplerExitReads hp cut.shutdown (cut.tid (by decide))
  exact ⟨J,⟨⟨pc,trivial,state ▸ safe⟩,rsp,streams.budget,freed.heap cut.heap,receipts,
    freed.budget cut.budget,streams,kernel,state ▸ Reentry.ofRunning Img.instrs rfl ag run .samplerFreed rip,
    samplerSaved cut.saved call hp memory,memory ▸ reads,memory ▸ tid,
    fun cold => (transformer.initialized cut.heap.inv (hp.cold cold).1).elim,extra_⟩⟩

end ProvableZdr.Llama2c.Main.Cleanup

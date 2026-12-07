import ProvableZdr.Llama2c.BuildTokenizer.Machine.TablePrepared
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TablePayment
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableRegisters
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontSeams
import ProvableZdr.Llama2c.Main.StartupLegs.Launch

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng ScratchDepth.Interior Build Img Llama2c.Main.BuildTokenizerSampler

/-- At the actual first RET, the selected R35 history and the upper bound on
    every receipt history advance by this invocation's request. -/
theorem TablePayment.front {l ds finish c o rs J bound j} (paid : TablePayment l ds finish c o rs J bound)
    (size : (word c.call.args 7).toNat = frontRequest j) (ord : j < 3)
    (prior : FrontAccount l c.H j) (all_ : FrontBound l ds j) :
    FrontAccount l J (j+1) ∧ FrontBound l finish (j+1) := by
  exact ⟨prior.step ord (size ▸ paid.post.charge) paid.post.dataBase,
    all_.paid ord (size ▸ paid.paid)⟩

/-- Play one of the table mallocs on its physical entry store and return to
    the builder with the selected and universal page accounts on the RET prefix. -/
theorem tableInvoke (a : Allocation) {l entry ds H₀ c j x t caller outer b}
    (frame : FrontReached l entry H₀ ds c.H x j 80)
    (prepared : TablePrepared caller outer c a.guard)
    (actual : Thread.enterFn image "malloc" c.call.args x.machine.external (frames (a.label+1) a.guard entryStack) = some t)
    (run : Running x l.tid t) (mem : c.call.mem=x.machine.external)
    (closed : heapCallsClosed l ds) (env : c.E=heapEnv l)
    (size : (word c.call.args 7).toNat=frontRequest j) (ord : j < 3)
    (top : c.call.rsp.toNat+8 ≤ AddressSpace.userAddressLimit) (floor : 0x401100 ≤ c.call.rsp.toNat)
    (next : ∀ {q z rs o i y J}, let finish := q ++ [.run i]
      AllocatorInterior l instrs ds x (frames (a.label+1) a.guard entryStack) q z →
      NativeReplies l ds q rs → (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
      (Ladder.trace P l.initial finish).ending = .exhausted → atPrefix l finish = y.machine →
      Agrees instrs.lifting y → Running y l.tid (block (a.label+1) a.afterBody o.values o.store entryStack) →
      OnlyTask y.machine l.tid → TablePayment l ds finish c o rs J ((frontPrefix j).reverse.map Budget.need).sum →
      FrontAccount l J (j+1) → FrontBound l finish (j+1) →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) finish y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1 + armedCount x.machine.external)) := by
  have pre : (mallocSpec replyRule).pre c c.call.args x.machine.external := mem ▸ prepared.ready
  obtain ⟨pc,di,sp,wordAt⟩ := tableEntryRegisters pre actual frame.agrees run frame.exhausted frame.state prepared.ret top
  have text : 0x401100 ≤ (reg x.machine .rsp).toNat := by rwa [←frame.state,←sp]
  obtain ⟨_,_,staged,_,_⟩ := frame.frame.kernel.staged
  apply paidTableMalloc a pre actual frame.agrees run frame.only text frame.frame.kernel.socketAbsent
    staged.zombies frame.exhausted frame.state frame.physical (congrArg BitVec.toNat di.symm) frame.heap closed
    frame.receipts (firstHeap_dataBase_le l) (size ▸ frontFits ord) (frame.state ▸ frame.frame.kernel.dataLimit)
    env pc wordAt prepared.ret sp
  dsimp only
  intro q z rs o i y J inside hist move ex endpoint ag runs only paid
  obtain ⟨selected,all_⟩ := paid.front size ord frame.account frame.receipts
  exact next inside hist move ex endpoint ag runs only paid selected all_

end ProvableZdr.Llama2c.BuildTokenizer.Machine

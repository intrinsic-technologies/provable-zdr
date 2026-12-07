import ProvableZdr.Llama2c.MapWeights.ScopedCallOut
import ProvableZdr.Llama2c.MapWeights.StackAtCut
import ProvableZdr.Llama2c.MapWeights.SiteInputs

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth Interior Img

/-- Specialize the first-return handoff to an admitted mapper site. The
    entry cut supplies the page allowance, data limit and stack bounds. -/
theorem SiteInputs.toCut {p g H a v m after w l ds entry start s t row b H₀}
    (site : SiteInputs p g H a v m after) (r : Ready p) (tid : p.tid = l.tid)
    (cut : CutState l .weights ds H₀) (outer : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (memory : p.outer.mem = (atPrefix l ds).external)
    (args : a.Args v w) (callee : a.CalleeAt v m w)
    (F : CallerFrame l instrs (RowStop l .weights row)) (held : F.holds start)
    (enter : Thread.enterFn image "malloc" w (a.pushed v m)
      (a.frames s) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = start.machine)
    (heap : HeapAt l entry H) (env : p.env = heapEnv l)
    (prior : MapperPops l ds entry (g.map (fun e => e.alloc.bytes))) (closed : heapCallsClosed l entry)
    (time : F.expiryBudget ≤ b)
    (next : ∀ {finish y o rs J}, (Ladder.trace P l.initial finish).ending = .exhausted →
      atPrefix l finish = y.machine → F.holds y → Agrees instrs.lifting y →
      Running y l.tid (block (a.callLabel+1) a.resumeBody o.values o.store s) →
      OnlyTask y.machine l.tid → CallOut p g H a v m w o rs J →
      HeapAt l finish J → MapperPops l ds finish (g.map (fun e => e.alloc.bytes) ++ [a.bytes]) → heapCallsClosed l finish →
      IndexedToCut l .weightsBack (RowStop l .weights row) finish y.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) entry start.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1)) := by
  obtain ⟨floor,upper⟩ := mallocStackAtCut cut outer site.sp args
  let pushed := site.live.stores r (Allocation.pushFrame a v m) site.pieces
  have pre := (mallocAdmission r site.live a v site.room site.request site.pieces site.sp site.fs site.df
    site.order args callee).1
  obtain ⟨_,_,sp,mem,_⟩ := a.entryRegisters args site.room site.request enter ag run ex state pre.1.ret.1 upper
  have ext : a.pushed v m = start.machine.external := state ▸ mem
  obtain ⟨_,_,staged,_,_⟩ := pushed.fatal.staged
  have process := pushed.kernel.process
  rw [memory] at process
  have limit := cut.kernel.dataLimit.of_currentProcess process
  have slot : WeightsSlot l ds H₀ (atPrefix l ds) := cut.extra.2.2
  apply a.scopedCallOut r site.live tid site.room site.request site.pieces site.sp site.fs site.df site.order
    args callee F held enter ag run only _ upper sockets (ext ▸ staged.zombies) ex state heap env prior closed
    slot.receiptBound (Launch.Foreign.dataPagesAtLaunch l.ok.loaded) (mem ▸ limit) time next
  rw [←state,←sp]
  exact floor

end ProvableZdr.Llama2c.MapWeights

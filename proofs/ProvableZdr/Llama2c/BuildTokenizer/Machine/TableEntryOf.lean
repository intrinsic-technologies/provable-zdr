import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontSeams
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableContext
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.OrdinaryCut
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeferredExpiry

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Build Llama2c.Main.BuildTokenizerSampler
open Mallocng.ScratchDepth.Interior

def TableEntryTarget (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (now : List Decision) (y : State image) (w : Regs) (th : Thread KernelData) : Prop :=
  ∃ p k g,
    now = entry ++ p ∧ OutsidePrefix l entry p ∧ atPrefix l now = y.machine ∧
    Build.TableArgs (entryCall (atPrefix l entry)) w ∧
    TimersExpired (Build.firstMem (entryCall (atPrefix l entry))) k ∧
    y.machine.external = k ∧
    th = (tableTarget (atPrefix l entry) w).withStore k ∧
    AtThread l.tid y th ∧ OnlyTask y.machine l.tid ∧
    Retimed l entry H₀ g ∧
    y.machine.external = {g.external with backing := y.machine.external.backing}

/-- Package the block-0 target into the `TableEntry` seam consumed by B1. -/
theorem tableEntryOf {l entry H₀ now y th w}
    (target : TableEntryTarget l entry H₀ now y w th)
    (ag : Agrees instrs.lifting y)
    (run : Running y l.tid th)
    (heap : HeapAt l now H₀)
    (frame : TokFrame l entry H₀ now H₀ y.machine 80)
    (physical : Calls.AllocatorReplies.PhysicalFacts l y.machine)
    (account : FrontAccount l H₀ 0)
    (census : FrontBound l now 0)
    (files : BeforeFopen l entry H₀ y.machine)
    (memory : FrontMemory (atPrefix l entry) H₀ y.machine.external) :
    TableEntry l entry H₀ now y w := by
  rcases target with ⟨p,k,g,ledger,outside,state,args,times,store,targetThread,targetActive,targetOnly,retimed,backing⟩
  have exhausted : (Ladder.trace P l.initial now).ending = .exhausted := by
    rw [ledger]
    exact outside.exhausted
  have shifted : Shifted (tableTarget (atPrefix l entry) w) th := by
    exact ⟨k,times,targetThread⟩
  exact
    { exhausted := exhausted
      state := state
      agrees := ag
      only := targetOnly
      physical := physical
      heap := heap
      frame := frame
      account := account
      receipts := census
      args := args
      running := ⟨th,run,shifted⟩
      files := files
      memory := memory }

end ProvableZdr.Llama2c.BuildTokenizer.Machine

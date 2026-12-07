import ProvableZdr.Llama2c.BuildTokenizer.Machine.ScoresReturn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.VocabBack
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableMapping

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng ScratchDepth.Interior Build Img Llama2c.Main.BuildTokenizerSampler

/-- The three machine instructions after the vocabulary return store RAX
    in the object and call malloc with R13 and the return word 0x40421b. -/
theorem scoresProgram {l entry H₀ ds H x v} (back : VocabBack l entry H₀ ds H x v) :
    let m := x.machine.external
    ∃ w target, Allocation.scores.args ⟨v,m⟩ w ∧
      Thread.enterFn image "malloc" w (Allocation.scores.call ⟨v,m⟩ w).mem (frames 2 0x40421b entryStack) = some target ∧
      StepsN image 3 (block 1 Fn.build_tokenizer.b1 v m entryStack) target := by
  have room := mainScoresRoom back.here back.registers (by decide : 2080≤32712)
  obtain ⟨w,call,args⟩ := scoreMalloc v x.machine.external entryStack room.1 room.2
  have fn : image.func "malloc"=some (Fn.malloc.ir place_malloc) := rfl
  obtain ⟨u,entered⟩ : ∃ u, Thread.enterFn image "malloc" w (Allocation.scores.call ⟨v,x.machine.external⟩ w).mem
      (frames 2 0x40421b entryStack) = some u := by rw [Thread.enterFn_of_func fn]; exact ⟨_,rfl⟩
  rw [show Thread.enterFn image "malloc" w (pushed v (memStore x.machine.external (word v 5) (word v 0)) 0x40421b)
    (frames 2 0x40421b entryStack) = some u from entered] at call
  have path := StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup call
  have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 1).length-0)=3 := by decide +kernel
  exact ⟨w,u,args,entered,len ▸ path⟩

/-- Rebuild the physical score entry from block 1's endpoint. A timer
    expiry between the object store and the CALL leaves both fields intact. -/
theorem ScoresEntry.ofSpan {l entry H₀ ds H x v finish y w target}
    (back : VocabBack l entry H₀ ds H x v)
    (initial : MainHeap (mainCaller (atPrefix l entry)) (siteRegs (atPrefix l entry)) (atPrefix l entry).external
      (heapEnv l) H₀ 0x418078 (tableRanges (atPrefix l entry)) 32712 56)
    (args : Allocation.scores.args ⟨v,x.machine.external⟩ w)
    (enter : Thread.enterFn image "malloc" w (Allocation.scores.call ⟨v,x.machine.external⟩ w).mem (frames 2 0x40421b entryStack) = some target)
    (reached : FrontReached l entry H₀ finish H y 1 80) (files : BeforeFopen l entry H y.machine)
    (memory : FrontMemory (atPrefix l entry) H₀ y.machine.external)
    (running : ∃ u, Running y l.tid u ∧ Shifted target u) :
    ScoresEntry l entry H₀ finish H y w (word v 0) := by
  obtain ⟨u,run,shift⟩ := running
  obtain ⟨times,actual⟩ := shiftedMallocEntry enter reached.agrees run shift
  have limit : TokDataLimit x.machine.external := fun _ _ proc lim => back.frame.kernel.dataLimit.soft proc lim
  obtain ⟨prep,size,stored,count⟩ := prepareScores initial back.here back.registers args back.count back.account limit times
  have object : word v 5=reg (atPrefix l entry) .rsp+8+368 := by
    rw [back.registers.object,mainCaller_rsp]; bv_omega
  refine ⟨reached,⟨u,actual,run⟩,prep,size,object ▸ stored,object ▸ count,back.allocation,back.retained,files,
    memory, ?_⟩
  exact (congrArg (fun val : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (val.get 32))
    (args.2.2.get 39 (by decide) (by decide))).trans back.controls

end ProvableZdr.Llama2c.BuildTokenizer.Machine

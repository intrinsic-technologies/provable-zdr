import ProvableZdr.Mallocng.ScratchDepth.Interior.WithinBlock
import LinuxUserProofs.VM.TimerExpiry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {layout : AllocatorLayout G}

/-- Refreshing the thread store on an accepted expiry preserves the same
    residual and activation across all three `ActiveMode` cases. It works at
    the root RET boundary as well. -/
theorem Active.expiry {entry outer t} {x : LinuxUserProofs.VM.State img}
    (active : Active layout entry outer t x.machine) (file : OpenFileId) (timer : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    Active layout entry outer (t.withStore (expiredKernel t.cursor.store file timer deadline time))
      (expiredState x file timer deadline time).machine := by
  obtain ⟨base,e,found,is,ds,loc,mem,frames,floor,reach,reachBody,fReach,mode⟩ := active
  refine ⟨base,e,found,is,ds,loc,mem,frames,floor,reach,reachBody,fReach,?_⟩
  cases mode with
  | live tab term dj short dep => exact .live tab term dj short (dep.expired ..)
  | neutral isN neut within dep => exact .neutral isN neut within (dep.expired ..)
  | epilogue zero same isEp block dep => exact .epilogue zero same isEp block (dep.expired ..)

/-- At an interior instruction, the very same SSA advance is possible
    after expiry, and the remaining cursor inherits block-local commutation. -/
theorem advance_after_expiry {entry outer fn label index n m map pc bytes stack}
    {v : Values Value n} {ops : Ops (OpOn KernelData) n m} {tail : InstrsOn KernelData Target Target.sig m}
    {k u : KernelData} {x : LinuxUserProofs.VM.State img} {s' : KernelState} {input e blockCode}
    {w : Values Value m} (active : Active layout entry outer ⟨fn,label,index,⟨v,ops.append tail.block,k⟩,stack⟩ x.machine)
    (locally : ExpiryLocal img.code (ops.append tail.block))
    (found : img.entry fn = some e) (loc : ((G.fn fn e found).instrs label).drop index = ⟨_,.cons map pc bytes ops tail⟩)
    (native : InstrStepOn engineMachine img.code blockCode map pc bytes ops tail.map tail.address)
    (file : OpenFileId) (timer : Timerfd.State) (deadline : Deadline) (time : TimeState)
    (ready : InstrStart engineMachine img.code blockCode map pc (bytes ++ tail.code) v
      (expiredKernel k file timer deadline time) (expiredState x file timer deadline time).machine)
    (ran : ops.eval (dialect img.code) v k = some (w,u))
    (go : Engine.step Machine.Profile.platform (expiredState x file timer deadline time).machine (.run input) = .next s' [])
    (fpOk : EpilogueFpAt layout entry outer
      ⟨fn,label,index,⟨v,ops.append tail.block,expiredKernel k file timer deadline time⟩,stack⟩
      (expiredState x file timer deadline time).machine := by
        exact EpilogueFpAt.vacuous (fun _ _ _ _ h => h)) :
    Active layout entry outer ⟨fn,label,index+1,⟨w,tail.block,expiredKernel u file timer deadline time⟩,stack⟩ s' ∧
    ExpiryLocal img.code tail.block := by
  have advance : (ops.append tail.block).advance (dialect img.code) ops.length v k = some ⟨w,tail.block,u⟩ := by
    rw [Block.advance_append,ran]
  obtain ⟨same,remaining,_⟩ := locally.advance advance file timer deadline time
  rw [Block.advance_append] at same
  cases afterRun : ops.eval (dialect img.code) v (expiredKernel k file timer deadline time) with
  | none => simp [afterRun] at same
  | some result =>
    obtain ⟨regs,store⟩ := result
    simp only [afterRun] at same
    cases same
    exact ⟨(active.expiry file timer deadline time).advanceWithFp fpOk found loc native ready afterRun go,remaining⟩

end ProvableZdr.Mallocng.ScratchDepth.Interior

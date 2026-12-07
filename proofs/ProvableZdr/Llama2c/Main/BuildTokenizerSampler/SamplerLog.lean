import ProvableZdr.Llama2c.CallLegs.InvocationReceipts
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerBody
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerReceipt

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng

/-- The entry decision prefix distinguishes consecutive visits to malloc's
first instruction, including a schedule or a timer expiry at that PC. -/
def samplerInvocation (ds : List Decision) (x : State Img.image) : HeapInvocation :=
  ⟨samplerKey ds,x,samplerStack⟩

theorem samplerLiveHere {l ds H x}
    (cut : CutState l .sampler ds H) (entry : At l .sampler (atPrefix l ds))
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (state : atPrefix l ds=x.machine)
    (depth : AllocatorStackBound l Img.instrs ds x samplerStack) :
    HeapInvocation.Live l (samplerInvocation ds x) ds x :=
  ⟨.entryState ex state,samplerOpen entry,depth,
    (samplerStackLimits (show SamplerSlot l H (atPrefix l ds) from cut.extra.1)).2⟩

/-- Every entry that shares the physical return must agree with main's saved
return word and RSP. Its prefix and initial VM can differ. -/
structure SameSamplerCaller (l : Launch) (ds : List Decision) (a : HeapInvocation) : Prop where
  stack : a.stack=samplerStack
  caller : a.key.caller=0x401240
  rsp : reg (atPrefix l a.key.entry) .rsp=reg (atPrefix l ds) .rsp
  word : memLoad (atPrefix l a.key.entry).external (reg (atPrefix l a.key.entry) .rsp) 64=
    memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp) 64

theorem sameSamplerCallerStart (l : Launch) (ds : List Decision) (x : State Img.image) :
    SameSamplerCaller l ds (samplerInvocation ds x) := ⟨rfl,rfl,rfl,rfl⟩

/-- The indexed resume supplies the physical PC and popped RSP. Pay every
entry held at this invocation, including multiple entries at its initial PC. -/
theorem samplerFinishLedger {l row now x d y active}
    (ledger : InvocationLedger l row now x active [])
    (same : ∀ a∈active, SameSamplerCaller l row a)
    (outside : OrdinaryTravel.NoEntry l now (now++[d]))
    (ret : AllocatorRetDecision l samplerStack x d)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [])
    (back : AtPC l (atPrefix l (now++[d])) 0x401240)
    (pop : poppedAt l row (now++[d])) :
    WalkReceipts l (now++[d]) row (now++[d]) := by
  have before : InvocationLedger l row now x (active++[]) [] := by simpa using ledger
  have returned := before.atRet active outside (fun a mem => (same a mem).stack ▸ ret) (by simp) go
  apply returned.receiptsOfPaid
  intro ticket ht
  simp only [List.append_nil,List.mem_map] at ht
  obtain ⟨a,ha,rfl⟩ := ht
  have caller := same a ha
  exact ⟨caller.caller ▸ back,pop.1.trans (congrArg (·+8) caller.rsp.symm),pop.2.trans caller.word.symm⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

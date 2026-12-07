import ProvableZdr.Llama2c.CallLegs.AnnotatedCall
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerMapping
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerSiteEntry
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorFacts

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng

/-- The public allocator wrapper runs on the registers, lifted return frame,
heap and decision prefix selected at the sampler call. This is the native
segment consumed by the allocator-return annotation. -/
theorem samplerBodyAt {l ds H} (boundary : Here carry l .sampler (atPrefix l ds)) (cut : CutState l .sampler ds H) :
    let s := atPrefix l ds
    let spec := mallocSpec (HeapReply (some l.tid))
    let hc := samplerMappedCall l H s
    ∃ t, Thread.enterFn Img.image "malloc" hc.call.args s.external samplerStack=some t ∧
      Agrees Img.instrs.lifting (launchThread Img.image s l.tid (some t)) ∧
      Running (launchThread Img.image s l.tid (some t)) l.tid t ∧ OnlyTask s l.tid ∧
      CallsSegment Img.instrs.lifting l.tid ReplyHistory
        (CallsEnd (K:=Img.instrs.knows) Img.image spec hc samplerStack l.tid ReplyHistory [])
        (callsBudget Img.image "malloc" spec 0) [] t := by
  intro s spec hc
  obtain ⟨t,ent,agree,run,alone⟩ := reenterSampler boundary
  have pre := samplerMappedPre (show SamplerSlot l H s from cut.extra.1)
    (samplerPreFromSite (samplerEntryFacts ⟨boundary,H,cut⟩) cut boundary.1)
  have native : SatisfiesCalls Img.image "malloc" spec :=
    public_malloc_of_impl (Malloc.Public.malloc_satisfies _)
  obtain ⟨u,found,body⟩ := native.budget 0 hc hc.call.args s.external (Nat.le_refl _) pre samplerStack
  cases Option.some.inj (found.symm.trans ent)
  exact ⟨_,ent,agree,run,alone,
    body _ Img.instrs.lifting l.tid boundary.1.1.current alone _ ReplyHistory []⟩

/-- Both ends of the main stack window are in the user address range. -/
theorem samplerStackLimits {l H s} (slot : SamplerSlot l H s) :
    0x401100≤(reg s .rsp).toNat ∧ (reg s .rsp).toNat+8<2^64 := by
  have address : reg s .rsp=(reg s .rsp+8+968)-976 := by bv_normalize
  have position := slot.1.heap.window.at_ (by decide : 976≤32712)
  change ((reg s .rsp+8+968)-976).toNat=(reg s .rsp+8+968).toNat-976 at position
  have base := slot.1.layout.stackBase
  have top := slot.1.top
  change (reg s .rsp+8+968).toNat+56≤AddressSpace.userAddressLimit at top
  change 0x419000≤(reg s .rsp+8+968).toNat-32712 at base
  have addressLimit : AddressSpace.userAddressLimit<2^64 := by decide
  rw [address,position]
  constructor <;> omega

/-- Apply an allocator guarantee to the entry thread selected at the sampler cut.
Main's stack window gives the text floor, and the cut identifies this process. -/
theorem samplerAdmitted {l ds H start t Q}
    (here : Here carry l .sampler (atPrefix l ds)) (cut : CutState l .sampler ds H)
    (state : atPrefix l ds=start.machine)
    (entered : Thread.enterFn Img.image "malloc" (samplerMappedCall l H start.machine).call.args
      start.machine.external samplerStack=some t)
    (ag : Agrees Img.instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (property : ScratchDepth.Interior.AdmittedProperty "malloc" (mallocSpec (HeapReply (some l.tid))) Q) :
    Q l ds start samplerStack := by
  have slot : SamplerSlot l H (atPrefix l ds) := cut.extra.1
  have pre := samplerMappedPre slot (samplerPreFromSite (samplerEntryFacts ⟨here,H,cut⟩) cut here.1)
  obtain ⟨_,_,stage,_,_⟩ := cut.kernel.staged
  exact property l ds start samplerStack (samplerMappedCall l H start.machine) _ t
    (state ▸ pre) entered ag run only (state ▸ (samplerStackLimits slot).1)
    (state ▸ cut.kernel.socketAbsent) (state ▸ stage.zombies)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

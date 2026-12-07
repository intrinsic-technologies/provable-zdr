import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptGap
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts
import ProvableZdr.Mallocng.ScratchDepth.Interior.WrapperJump
import ProvableZdr.Mallocng.ScratchDepth.Interior.MallocInteriorPC

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open ScratchDepth.Interior

/-- Both closure certificates apply to any actual invocation admitted by the
native malloc spec. The second one removes the exported symbol after its jump. -/
theorem interiorPC (rule : KernelState × Decision → Prop) :
    AdmittedProperty "malloc" (mallocSpec rule) certificate.InteriorPC :=
  malloc_interiorPC certificate (by decide) rule

theorem wrapperIdentity (rule : KernelState × Decision → Prop) :
    AdmittedProperty "malloc" (mallocSpec rule) (WrapperIdentity 0x40639d) :=
  malloc_wrapperIdentity afterWrapper (by decide) afterOutside rule

/-- An observation at the wrapper's PC has a running lifted malloc thread.
The parked kernel RIP and every helper instruction avoid all four site PCs. -/
theorem classify {l ds start outer now x} (all_ : certificate.InteriorPC l ds start outer)
    (inside : AllocatorInterior l Img.instrs ds start outer now x) :
    (∃ t, Running x l.tid t ∧ t.fn="malloc" ∧ (atPrefix l now).RIP=0x40639d) ∨
    ordinaryPC (atPrefix l now).RIP=true := by
  obtain ⟨where_,atPC⟩ := all_ inside
  cases where_ with
  | @user t run member =>
    have pc : pcOK t.fn (atPrefix l now).RIP=true := atPC run
    by_cases wrapper : t.fn="malloc"
    · exact .inl ⟨t,run,wrapper,by simpa [pcOK,wrapper] using pc⟩
    · exact .inr (by simpa only [pcOK,ite_eq_right wrapper] using pc)
  | pending _ _ _ pc =>
    right
    rw [inside.physical.2,pc]
    exact kernelEntryOrdinary

theorem noPublic {l now} (pc : ordinaryPC (atPrefix l now).RIP=true) : ¬publicAt l now := by
  simp only [ordinaryPC,Bool.and_eq_true,bne_iff_ne] at pc
  rintro ⟨p,n,at_,req⟩
  rw [←at_.rip] at req
  change publicRequest _ (atPrefix l now).RIP=some n at req
  unfold publicRequest at req
  rw [ite_eq_right pc.1.1.1,ite_eq_right pc.1.1.2,ite_eq_right pc.1.2] at req
  contradiction

theorem ordinarySites {l now} (pc : ordinaryPC (atPrefix l now).RIP=true) : SiteFacts l now := by
  simp only [ordinaryPC,Bool.and_eq_true,bne_iff_ne] at pc
  apply siteFactsOfOrdinary
  intro p member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact pc.1.1.1
  · exact pc.1.1.2
  · exact pc.2

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach

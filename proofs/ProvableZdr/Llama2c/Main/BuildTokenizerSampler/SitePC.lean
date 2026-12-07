import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import ProvableZdr.Linux.Decode

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete

/-- Include the default zero offset of an out-of-range table lookup. -/
private def avoidsSites (entry : X86Proofs.VM.Entry KernelData) : Bool :=
  (0::Linux.Decode.tableVals entry.fn.code.offsets).all fun off =>
    let pc := entry.place.base + BitVec.ofNat 64 off
    !([0x40639d,0x406040,0x401040,0x406127,0x4041e0,0x405500] : List (BitVec 64)).contains pc

private theorem mainSites : avoidsSites ⟨Img.Fn.main.fn,Img.place_main⟩ := by decide +kernel
private theorem strcmpSites : avoidsSites ⟨Img.Fn.strcmp.fn,Img.place_strcmp⟩ := by decide +kernel

/-- Every instruction of main and both strcmp calls lies outside the heap and exit sites and
the tokenizer and chat callee entries. Apply this to a running prefix before its handoff. -/
private theorem notAtSite {l ds x th} (current : AtThread l.tid x th)
    (state : x.machine = atPrefix l ds) (fn : th.fn="main" ∨ th.fn="strcmp") :
    ∀ p∈([0x40639d,0x406040,0x401040,0x406127,0x4041e0,0x405500] : List (BitVec 64)),
      (Machine.ThreadContext.capture (atPrefix l ds)).RIP ≠ p := by
  obtain ⟨e,found,rip⟩ := current.relation.boundary.rip
  have checked : avoidsSites e := by
    rcases fn with h|h <;> rw [h] at found
    · exact (Option.some.inj ((show Img.image.entry "main" = some ⟨Img.Fn.main.fn,Img.place_main⟩ from rfl).symm.trans found)) ▸ mainSites
    · exact (Option.some.inj ((show Img.image.entry "strcmp" = some ⟨Img.Fn.strcmp.fn,Img.place_strcmp⟩ from rfl).symm.trans found)) ▸ strcmpSites
  let j := e.fn.code.firsts.get th.label + th.index
  have absent := List.all_eq_true.mp checked _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets j))
  intro p hp same
  rw [←state] at same
  change (Machine.ThreadContext.capture x.machine).RIP = e.place.pc e.fn.code j at rip
  rw [←same,rip] at hp
  have outside : e.place.pc e.fn.code j ∉ ([0x40639d,0x406040,0x401040,0x406127,0x4041e0,0x405500] : List (BitVec 64)) := by
    intro mem
    have found := List.contains_iff_mem.mpr mem
    change (![0x40639d,0x406040,0x401040,0x406127,0x4041e0,0x405500].contains (e.place.pc e.fn.code j))=true at absent
    rw [found] at absent
    contradiction
  exact outside hp

theorem inlineSiteFacts {l ds x th} (current : AtThread l.tid x th)
    (state : x.machine=atPrefix l ds) (fn : th.fn="main" ∨ th.fn="strcmp") : SiteFacts l ds := by
  apply siteFactsOfOrdinary
  intro p hp
  apply notAtSite current state fn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
  rcases hp with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

theorem inlineNotTokenizer {l ds x th} (active : AtThread l.tid x th)
    (state : x.machine=atPrefix l ds) (fn : th.fn="main") :
    (Machine.ThreadContext.capture x.machine).RIP≠Cut.tokenizer.pc := by
  rw [state]
  exact notAtSite active state (.inl fn) _ (by decide)

theorem inlineNotChat {l ds x th} (active : AtThread l.tid x th)
    (state : x.machine=atPrefix l ds) (fn : th.fn="main" ∨ th.fn="strcmp") :
    (Machine.ThreadContext.capture x.machine).RIP≠Cut.chat.pc := by
  rw [state]
  exact notAtSite active state fn _ (by decide)

theorem inlineRequestNone {l ds x th} (current : AtThread l.tid x th)
    (state : x.machine=atPrefix l ds) (fn : th.fn="main" ∨ th.fn="strcmp") :
    publicRequest x.machine (Machine.ThreadContext.capture x.machine).RIP=none := by
  have absent := notAtSite current state fn
  rw [state]
  simp only [publicRequest,ite_eq_right (absent 0x40639d (by decide)),ite_eq_right (absent 0x406040 (by decide)),
    ite_eq_right (absent 0x406127 (by decide))]

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

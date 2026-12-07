import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Decode
import ProvableZdr.Linux.Decode

/-! Every instruction of `build_tokenizer`, its own entry included, lies outside
the heap, exit and public-request sites. A running prefix inside the builder
therefore has the site facts and no pending public allocator request. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete

private def avoidsHeapSites (entry : X86Proofs.VM.Entry KernelData) : Bool :=
  (0::Linux.Decode.tableVals entry.fn.code.offsets).all fun off =>
    let pc := entry.place.base + BitVec.ofNat 64 off
    !([0x40639d,0x406040,0x401040,0x406127] : List (BitVec 64)).contains pc

private theorem builderSites : avoidsHeapSites ⟨Img.Fn.build_tokenizer.fn,Img.place_build_tokenizer⟩ := by
  decide +kernel

theorem builderNotAtSite {l ds x th} (current : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AtThread l.tid x th)
    (state : x.machine = atPrefix l ds) (fn : th.fn = "build_tokenizer") :
    ∀ p ∈ ([0x40639d,0x406040,0x401040,0x406127] : List (BitVec 64)),
      (Machine.ThreadContext.capture (atPrefix l ds)).RIP ≠ p := by
  obtain ⟨e,found,rip⟩ := current.relation.boundary.rip
  rw [fn] at found
  have checked : avoidsHeapSites e :=
    (Option.some.inj ((show Img.image.entry "build_tokenizer" =
      some ⟨Img.Fn.build_tokenizer.fn,Img.place_build_tokenizer⟩ from rfl).symm.trans found)) ▸ builderSites
  let j := e.fn.code.firsts.get th.label + th.index
  have absent := List.all_eq_true.mp checked _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets j))
  intro p hp same
  rw [←state] at same
  change (Machine.ThreadContext.capture x.machine).RIP = e.place.pc e.fn.code j at rip
  rw [←same,rip] at hp
  have outside : e.place.pc e.fn.code j ∉ ([0x40639d,0x406040,0x401040,0x406127] : List (BitVec 64)) := by
    intro mem
    have found := List.contains_iff_mem.mpr mem
    change (![0x40639d,0x406040,0x401040,0x406127].contains (e.place.pc e.fn.code j))=true at absent
    rw [found] at absent
    contradiction
  exact outside hp

theorem builderSiteFacts {l ds x th} (current : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AtThread l.tid x th)
    (state : x.machine = atPrefix l ds) (fn : th.fn = "build_tokenizer") : SiteFacts l ds := by
  apply ProvableZdr.Llama2c.Main.BuildTokenizerSampler.siteFactsOfOrdinary
  intro p hp
  apply builderNotAtSite current state fn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
  rcases hp with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

theorem builderRequestNone {l ds x th} (current : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AtThread l.tid x th)
    (state : x.machine = atPrefix l ds) (fn : th.fn = "build_tokenizer") :
    publicRequest x.machine (Machine.ThreadContext.capture x.machine).RIP = none := by
  have absent := builderNotAtSite current state fn
  rw [state]
  simp only [publicRequest,ite_eq_right (absent 0x40639d (by decide)),ite_eq_right (absent 0x406040 (by decide)),
    ite_eq_right (absent 0x406127 (by decide))]

/-! ### Every builder instruction decodes to an allowed form, away from main's return -/

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem builderTable : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms.table ⟨Img.Fn.build_tokenizer.fn,Img.place_build_tokenizer⟩=true := by
  delta ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms.table X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

private def avoidsBack (entry : X86Proofs.VM.Entry KernelData) : Bool :=
  (0::Linux.Decode.tableVals entry.fn.code.offsets).all fun off =>
    entry.place.base + BitVec.ofNat 64 off != (0x401220 : BitVec 64)

private theorem builderBack : avoidsBack ⟨Img.Fn.build_tokenizer.fn,Img.place_build_tokenizer⟩ := by
  decide +kernel

/-- No builder instruction is main's return address 0x401220. -/
theorem builderNotAtBack {l ds x th} (current : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AtThread l.tid x th)
    (state : x.machine = atPrefix l ds) (fn : th.fn = "build_tokenizer") :
    (Machine.ThreadContext.capture (atPrefix l ds)).RIP ≠ 0x401220 := by
  obtain ⟨e,found,rip⟩ := current.relation.boundary.rip
  rw [fn] at found
  have checked : avoidsBack e :=
    (Option.some.inj ((show Img.image.entry "build_tokenizer" =
      some ⟨Img.Fn.build_tokenizer.fn,Img.place_build_tokenizer⟩ from rfl).symm.trans found)) ▸ builderBack
  let j := e.fn.code.firsts.get th.label + th.index
  have absent := List.all_eq_true.mp checked _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets j))
  intro same
  rw [←state] at same
  change (Machine.ThreadContext.capture x.machine).RIP = e.place.pc e.fn.code j at rip
  rw [same] at rip
  change (e.place.pc e.fn.code j != (0x401220 : BitVec 64)) = true at absent
  rw [←rip] at absent
  simp at absent

set_option Elab.async false in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
/-- The actual fifteen-byte fetch decodes to an allowed form at every builder instruction. -/
theorem builderDecoded {tid x t} (at_ : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AtThread tid x t) (fn : t.fn="build_tokenizer") :
    ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Decoded x.machine := by
  obtain ⟨e,found,hrip⟩ := at_.relation.boundary.rip
  have checked : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms.table e=true := by
    rw [fn] at found
    exact (Option.some.inj ((show Img.image.entry "build_tokenizer"=
      some ⟨Img.Fn.build_tokenizer.fn,Img.place_build_tokenizer⟩ from rfl).symm.trans found)) ▸ builderTable
  let j := e.fn.code.firsts.get t.label+t.index
  let pc := e.place.pc e.fn.code j
  change (Machine.ThreadContext.capture x.machine).RIP=pc at hrip
  have yes := List.all_eq_true.mp checked _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets j))
  change (decide (0x401000≤pc.toNat ∧ pc.toNat+15≤0x401000+69718) &&
    ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms.clean (X86.Decode.selectForm Spec.features64 (ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms.fetchWindow pc)))=true at yes
  rw [Bool.and_eq_true] at yes
  obtain ⟨bounds,form⟩ := yes
  obtain ⟨lo,hi⟩ := of_decide_eq_true bounds
  obtain ⟨_,task,user⟩ := at_.running.user
  obtain ⟨⟨sid,code,spaces⟩,_,_⟩ := at_.agrees.machine ⟨tid,_,at_.running.position⟩
  obtain ⟨_,ft,same⟩ := spaces tid _ at_.running.position
  rw [task] at ft; cases ft
  obtain ⟨sp,mapped,_⟩ := id code
  have cur : x.machine.external.currentSpace?=some sp := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,at_.running.current,Option.bind_some,task,same,mapped]
  have linked : ∀ b∈Img.load1Section.toCodeMap, b∈Img.image.code :=
    fun _ hb => Prelude.ImageSections.mem_toCodeMap.mpr ⟨_,List.mem_singleton_self _,hb⟩
  have read := Linux.Decode.readPrefix_section code mapped linked (by decide +kernel) lo hi
  have sameBytes : Spec.fetchBytes x.machine=ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms.fetchWindow pc := by
    unfold Spec.fetchBytes ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms.fetchWindow
    simp only [cur,hrip]
    rw [read]; rfl
  rw [←sameBytes] at form
  cases eq : X86.Decode.selectForm Spec.features64 (Spec.fetchBytes x.machine) with
  | error _ => rw [eq] at form; cases form
  | ok f =>
    rw [eq] at form
    change (!Spec.Forbidden f)=true at form
    exact ⟨f,eq,by simp only [Spec.Llama2c.AllowedIn,Spec.Llama2c.allowedAt,form,Bool.true_or]⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine

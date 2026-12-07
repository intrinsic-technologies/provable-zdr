import ProvableZdr.Llama2c.ChatLoop.Slot
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenObjects

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng

/-- The return words of both strcmp calls and the CALL to chat share a slot.
The other mode store saves the malloc result into the sampler at offset 56. -/
theorem chatWritesInMain {base : BitVec 64} {r : Range}
    (member : r∈[(base-8,8),(base+56,8)]) : MainStore base r := by
  rcases List.mem_cons.mp member with rfl|tail
  · exact .inl rfl
  obtain rfl := List.mem_singleton.mp tail
  exact .inr ⟨56,by decide,by change 56+8≤80; decide,rfl⟩

private theorem samplerFieldsAtChat {l H s base} {z : KernelState}
    (old : MainLocalsMem l H s base) (fields : SamplerFields s.external base)
    (fr : KeptBytes s.external z.external [(base-8,8),(base+56,8)]) :
    SamplerFields z.external base := by
  have w := old.heap.window
  have pos := w.at_ (by decide : 968≤32712)
  change ((base+968)-968).toNat=(base+968).toNat-968 at pos
  simp only [BitVec.add_sub_cancel] at pos
  have high := w.high
  have floor := w.low
  have limit : base.toNat+969≤LinuxUserProofs.Memory.userLimit := by omega
  have push : (base-8).toNat=base.toNat-8 := rsp_sub_toNat old.mode.low
  have dest : (base+56).toNat=base.toNat+56 := toNat_add_ofNat limit (by decide : 56<969)
  have kept (off bits : Nat) (hi : off+bits/8≤80)
      (apart : off+bits/8≤56 ∨ 64≤off) :
      memLoad z.external (base+BitVec.ofNat 64 off) bits=memLoad s.external (base+BitVec.ofNat 64 off) bits := by
    have addr := toNat_add_ofNat limit (show off<969 by omega)
    apply fr.load_disj w.injective (by rw [addr]; omega)
    intro r hr
    rcases List.mem_cons.mp hr with rfl|tail
    · exact ⟨by change (base-8).toNat+8≤_; omega,.inr (by change (base-8).toNat+8≤_; rw [addr]; omega)⟩
    obtain rfl := List.mem_singleton.mp tail
    refine ⟨by change (base+56).toNat+8≤_; rw [dest]; omega,?_⟩
    unfold NumDisjoint
    dsimp only
    rw [addr,dest]
    omega
  exact ⟨(kept 48 32 (by decide) (.inl (by decide))).trans fields.vocab,
    (kept 64 64 (by decide) (.inr (by decide))).trans fields.options,
    (kept 72 64 (by decide) (.inr (by decide))).trans fields.seed⟩

/-- The physical heap and prompt fields presented to chat, after both mode
comparisons and main's store of the allocator's actual returned RAX. -/
theorem chatObjectsAtCall {l ds H s} {z : KernelState} (before : SamplerBackSlot l ds H s)
    (fr : KeptBytes s.external z.external [(reg s .rsp-8,8),(reg s .rsp+56,8)])
    (stack : ChatLoop.mainBase z=reg s .rsp)
    (bx : reg z .rbx=reg s .rsp+80) (bp : reg z .rbp=reg s .rsp+368)
    (fs : word (argsOf (Machine.ThreadContext.capture z)) 53=0x418078)
    (df : (argsOf (Machine.ThreadContext.capture z))[22].get 1=0)
    (control : MxcsrDefault z)
    (result : memLoad z.external (reg s .rsp+56) 64=reg s .rax) : ChatLoop.ChatSlot l H z := by
  let base := reg s .rsp
  obtain ⟨objects,fields,_,owns,separate⟩ := before
  have old := objects.toMainLocalsMem
  have localMem := localsMemAfterStores old fr (fun _ => chatWritesInMain) fs df
  have transformer := transformerAfterStores old objects.built fr (fun _ => chatWritesInMain) bx
  have saved := objectWordAfterStores old fr (fun _ => chatWritesInMain)
  obtain ⟨t,obj,vocab⟩ := objects.words
  have tokenizer := tokenObjectsAfterFrame obj vocab bp localMem.heap.inv (fun _ h => h)
    (allocsAfterStores old fr (fun _ => chatWritesInMain)) (fr.readable vocab.read) saved
  have compute := transformerComputeAfterStores old objects.compute fr (fun _ => chatWritesInMain)
  have equal (i : Nat) (hi : i<26) :
      Cleanup.transformerField z.external (base+80) i = Cleanup.transformerField s.external (base+80) i := by
    let k := if i<2 then 32+8*i else if i<9 then 48+8*i else if i=9 then 128 else 136+8*(i-10)
    have addr : base+80+BitVec.ofNat 64 k=base+BitVec.ofNat 64 (80+k) := by rw [BitVec.ofNat_add]; bv_omega
    change memLoad _ (base+80+BitVec.ofNat 64 k) 64=memLoad _ (base+80+BitVec.ofNat 64 k) 64
    rw [addr]
    exact saved (80+k) 64 (by omega) (by unfold k; split <;> (try split) <;> (try split) <;> omega)
  refine ⟨stack ▸ localMem,stack ▸ transformer,stack ▸ ⟨t,tokenizer⟩,
    stack ▸ samplerFieldsAtChat old fields fr,?_,fr.space ▸ objects.zero,control,stack ▸ compute⟩
  dsimp only
  rw [stack,result]
  refine ⟨owns,fun nz => ⟨fun i hi => ?_,?_⟩⟩
  · rw [equal i hi]
    exact (separate nz).1 i hi
  · have word : memLoad z.external (reg s .rsp+368) 64=memLoad s.external (reg s .rsp+368) 64 :=
      saved 368 64 (by decide) (by decide)
    exact fun h => (separate nz).2 (h.trans word)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

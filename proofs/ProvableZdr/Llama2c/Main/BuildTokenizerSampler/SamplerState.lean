import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- Construct the allocator activation from the hardware registers and store
at main's CALL. No register or heap witness from a different run is used. -/
noncomputable def heapCallAt (l : Launch) (H : HeapState) (s : KernelState) : HeapCall :=
  ⟨⟨argsOf (Machine.ThreadContext.capture s),s.external⟩,heapEnv l,H,0x418078,
    samplerKeep s.external (Composition.reg s .rsp+8)⟩

theorem heapCallAt_rsp (l H s) :
    (heapCallAt l H s).call.rsp = Composition.reg s .rsp := by
  unfold Call.rsp word
  rw [show (heapCallAt l H s).call.args = argsOf (Machine.ThreadContext.capture s) from rfl,
    argsOf_get]
  rfl

theorem heapCallAt_rdi (l H s) :
    word (heapCallAt l H s).call.args 7 = Composition.reg s .rdi := by
  unfold word
  rw [show (heapCallAt l H s).call.args = argsOf (Machine.ThreadContext.capture s) from rfl,
    argsOf_get]
  rfl

theorem keepOffScratch {l H s base} (loc : MainLocals l H s base) :
    ∀ k∈samplerKeep s.external base, NumDisjoint k ((base+968)-2000,stackScratch) := by
  intro k hk
  have w := loc.heap.window
  have scratch := w.at_ (by decide : 2000≤32712)
  change ((base+968)-2000).toNat = (base+968).toNat-2000 at scratch
  have basePos := w.at_ (by decide : 968≤32712)
  change ((base+968)-968).toNat=(base+968).toNat-968 at basePos
  simp only [BitVec.add_sub_cancel] at basePos
  have image := loc.layout.stackBase
  have high := loc.argvHigh
  have low := w.low
  have sentinel (n : Nat) (depth : n=1729 ∨ n=1217) :
      NumDisjoint (base-BitVec.ofNat 64 n,1) ((base+968)-2000,stackScratch) := by
    have off : base-BitVec.ofNat 64 n = (base+968)-BitVec.ofNat 64 (968+n) := by
      rcases depth with rfl|rfl <;> bv_normalize
    have addr := w.at_ (show 968+n≤32712 by omega)
    exact Or.inl (by change (base-BitVec.ofNat 64 n).toNat+1≤((base+968)-2000).toNat
                     rw [off,addr,scratch]; omega)
  by_cases sys : k=(base-1729,1)
  · subst k; exact sentinel 1729 (.inl rfl)
  by_cases user : k=(base-1217,1)
  · subst k; exact sentinel 1217 (.inr rfl)
  have first : k=(base,976) ∨ k=(memLoad s.external (base+8) 64,5) ∨
      k.1.toNat+k.2≤0x419000 := by
    simp only [samplerKeep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,sys,user] at hk
    rcases hk with (h|h|h|h)|stat
    · exact .inl h
    · exact .inr (.inl h)
    · subst k; exact .inr (.inr (by decide))
    · subst k; exact .inr (.inr (by decide))
    · have static : ∀ r∈FileHeap.staticRanges, r.1.toNat+r.2≤0x419000 := by decide +kernel
      exact .inr (.inr (static _ stat))
  unfold NumDisjoint
  change k.1.toNat+k.2≤((base+968)-2000).toNat ∨ ((base+968)-2000).toNat+1024≤k.1.toNat
  rcases first with rfl|rfl|h
  · exact .inr (by change ((base+968)-2000).toNat+1024≤base.toNat; rw [scratch]; omega)
  · apply Or.inr
    change ((base+968)-2000).toNat+1024≤(memLoad s.external (base+8) 64).toNat
    rw [scratch]
    omega
  · exact .inl (by omega)

/-- Both prompt-terminating bytes belong to the allocator's named keep list.
The claim applies directly to the output of the malloc called at B − 8. -/
theorem sentinelsOfHeapKeep {l H s base m} (loc : MainLocalsMem l H s base)
    (keep : BytesKept s.external m (samplerKeep s.external base)) :
    memLoad m (base-1729) 8=0 ∧ memLoad m (base-1217) 8=0 := by
  have byte (p : BitVec 64) (inside : (p,1) ∈ samplerKeep s.external base) :
      memLoad m p 8 = memLoad s.external p 8 := by
    have equal := keep (p,1) inside 0 (by change 0<1; decide)
    simp only [BitVec.add_zero] at equal
    simpa [memLoad] using congrArg UInt8.toBitVec equal
  exact ⟨(byte _ (by simp [samplerKeep])).trans loc.sentinels.1,
    (byte _ (by simp [samplerKeep])).trans loc.sentinels.2⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

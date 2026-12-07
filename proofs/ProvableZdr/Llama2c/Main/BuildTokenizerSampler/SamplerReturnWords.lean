import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerPost
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Saved
import ProvableZdr.Llama2c.ReadCheckpoint.HeapExitMemory

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng Musl.Stdio

/-- RSP returns to main’s original base. The native keep interval includes the
return word to libc and all six register saves of main’s prologue. -/
theorem samplerSavedAfter {l H ds finish J o} (slot : SamplerSlot l H (atPrefix l ds))
    (old : Saved l .sampler ds) (receipt : ReturnedCall l ds finish (some 256000))
    (post : HeapPost (heapCallAt l H (atPrefix l ds)) o J)
    (store : o.store=(atPrefix l finish).external) : Saved l .samplerBack finish := by
  obtain ⟨turns,_,rfl⟩ := receipt.interval
  let s := atPrefix l ds
  let base := reg s .rsp+8
  have mem : (base,976)∈(heapCallAt l H s).keep := by
    change (base,976)∈samplerKeep s.external base
    simp [samplerKeep]
  have start : Readable s.external base 976 := slot.1.heap.keepMapped _ mem
  have stop : Readable (atPrefix l (ds++turns)).external base 976 := store ▸ (post.keepAfter _ mem).2
  apply savedOnMain (by decide) (by decide) old
  · simpa [callerDepth] using receipt.popped
  · trivial
  intro off member val fits
  change Composition.Word s (base+BitVec.ofNat 64 off) 8 val →
    Composition.Word (atPrefix l (ds++turns)) (base+BitVec.ofNat 64 off) 8 val
  intro held
  have bound : ∀ j∈968::savedRegisters.map Prod.snd, j+8≤976 := by decide
  have wide := bound off member
  have pos := toNat_add_ofNat start.1 (by omega : off<976)
  have end_ : base.toNat+976≤AddressSpace.userAddressLimit := by
    have top := slot.1.top
    have equal := slot.1.heap.window.at_ (by decide : 968≤32712)
    change ((base+968)-968).toNat=(base+968).toNat-968 at equal
    simp only [BitVec.add_sub_cancel] at equal
    change (base+968).toNat+56≤AddressSpace.userAddressLimit at top
    have nonwrap := slot.1.heap.window.low
    change 32712≤(base+968).toNat at nonwrap
    omega
  have eqn := Musl.Stdio.FileHeap.fieldKept post.keep mem (by omega : off+64/8≤976)
  apply keepPhysicalWord fits (start.sub (by rw [pos]; omega) (by rw [pos]; omega))
    (stop.sub (by rw [pos]; omega) (by rw [pos]; omega)) (by rw [pos]; omega) _ held
  exact store ▸ eqn

/-- Apply the allocator's foreign-range theorem to the five shutdown words.
The bottom of malloc’s 1024-byte scratch lies above main's stack floor. -/
theorem samplerExitAfter {l H ds J o} (cut : CutState l .sampler ds H)
    (post : HeapPost (heapCallAt l H (atPrefix l ds)) o J) :
    ExitReads o.store ∧ memLoad o.store 0x4180a8 32=BitVec.ofNat 32 l.tid.val := by
  let s := atPrefix l ds
  let c := heapCallAt l H s
  have slot : SamplerSlot l H s := cut.extra.1
  have sp : scratchBase c stackScratch=(reg s .rsp+8+968)-2000 := by
    rw [scratchBase,heapCallAt_rsp]; change reg s .rsp-1024=(reg s .rsp+8+968)-2000; bv_normalize
  have floor : 0x4180ac≤(scratchBase c stackScratch).toNat := by
    have pos := slot.1.heap.window.at_ (by decide : 2000≤32712)
    change ((reg s .rsp+8+968)-2000).toNat=(reg s .rsp+8+968).toNat-2000 at pos
    rw [sp,pos]
    have low := slot.1.layout.stackBase
    change 0x419000≤(reg s .rsp+8+968).toNat-32712 at low
    omega
  have frame := Llama2c.ReadCheckpoint.ExitMemoryFrame.heap cut.heap.inv post slot.1.layout floor
  have initial := cut.shutdown
  have cell {p : Ptr} {bits : Nat} (w : (p,bits)∈Llama2c.ReadCheckpoint.exitWords)
      (rd : Readable s.external p (bits/8)) :=
    And.intro (frame.read _ _ w rd) (frame.words _ _ w rd)
  obtain ⟨rf,wf⟩ := cell (p:=0x416fa8) (bits:=64) (by decide) initial.fini.1
  obtain ⟨rw_,ww⟩ := cell (p:=0x416fe0) (bits:=64) (by decide) initial.weak.1
  obtain ⟨rl,wl⟩ := cell (p:=0x417328) (bits:=32) (by decide) initial.lock.1
  obtain ⟨rt,wt⟩ := cell (p:=0x4180a8) (bits:=32) (by decide) initial.tid
  exact ⟨⟨⟨rf,wf.trans initial.fini.2⟩,⟨rw_,ww.trans initial.weak.2⟩,
    ⟨rl,wl.trans initial.lock.2⟩,rt,frame.flag initial.flag⟩,wt.trans (cut.tid (by decide))⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng

/-- Main's heap frame preserves the concrete auxiliary-vector payload at each
return or call in the middle of main, also when the allocator is still cold. -/
theorem auxvAtMain {l H s base} (loc : MainLocalsMem l H s base) (cold : H.ctx.initDone=0) :
    Readable s.external 0x417368 8 ∧
      Concrete.Auxv s H (memLoad s.external 0x417368 64) := by
  obtain ⟨rd,aux,count,values,random,separate⟩ := loc.heap.auxv cold
  refine ⟨rd,aux,count,values,random,?_⟩
  intro r hr
  apply separate r
  simp only [List.mem_cons] at hr
  rcases hr with rfl|rfl|mem
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))

/-- Stack stores preserve all the words the exit observer reads. -/
theorem shutdownAfterWrites {s z : KernelState} {W} (old : CallLegs.ExitReads s.external)
    (fr : KeptBytes s.external z.external W)
    (kept : ∀ (p : BitVec 64) n, p.toNat+n/8≤0x419000 →
      memLoad z.external p n=memLoad s.external p n) :
    CallLegs.ExitReads z.external :=
  ⟨⟨fr.readable old.fini.1,(kept _ _ (by decide)).trans old.fini.2⟩,
   ⟨fr.readable old.weak.1,(kept _ _ (by decide)).trans old.weak.2⟩,
   ⟨fr.readable old.lock.1,(kept _ _ (by decide)).trans old.lock.2⟩,
   fr.readable old.tid,fr.readable old.flag⟩

/-- All stores in the main window lie above the static FILE and shutdown data. -/
theorem staticWordsAfterWrites {l H s base} {z : KernelState} {W} (loc : MainLocalsMem l H s base)
    (fr : KeptBytes s.external z.external W)
    (inside : ∀ r∈W, Llama2c.Calls.InWindow (base+968) 32712 56 r) :
    ∀ (p : BitVec 64) n, p.toNat+n/8≤0x419000 →
      memLoad z.external p n=memLoad s.external p n := by
  intro p n low
  have w := loc.heap.window
  have floor := loc.layout.stackBase
  have top := w.high
  apply fr.load_disj w.injective (Nat.le_trans low (by decide))
  intro r hr
  obtain ⟨k,hk,sz,addr⟩ := inside r hr
  have pos := w.at_ hk
  refine ⟨?_,Or.inl ?_⟩
  · rw [addr,pos]; omega
  · change p.toNat+n/8≤r.1.toNat
    rw [addr,pos]; omega

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

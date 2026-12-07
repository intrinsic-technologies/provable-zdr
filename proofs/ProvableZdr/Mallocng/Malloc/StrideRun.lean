import ProvableZdr.Mallocng.Malloc.Stride

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

/-- Recover the physical slot stride from the meta and the linked size-class table. -/
theorem stride_run {E H m g} (v : Regs) (st : List (Frame KernelData)) (inv : HeapInv E m H)
    (hg : g ∈ H.metas) (ptr : word v 15 = g.addr) :
    ∃ w, StepsLe image 40 (blk 49 Fn.__libc_malloc_impl.b49 v m st) (blk 56 Fn.__libc_malloc_impl.b56 w m st) ∧
      word w 2 = BitVec.ofNat 64 g.stride ∧ StrideKeeps v w := by
  have f := MetaFacts.of_fields fun field hf => inv.2.1.fields field (HeapState.mem_fields_meta hg hf)
  have ok := inv.1.metaOk g hg
  have regular (h : ¬(g.lastIdx = 0 ∧ g.maplen ≠ 0)) : g.sc < 48 := ok.2.1.resolve_right fun c => h (ok.2.2.2.2 c)
  obtain ⟨u,first,ku⟩ := b49_last v m st ptr f
  by_cases last : g.lastIdx = 0
  · rw [ite_eq_left last] at first
    have path := StepsLe.blockAt (n:=8) func_malloc first (by decide)
    obtain ⟨y,test,ky⟩ := b50_maplen u m st ((ku.word 15).trans ptr) f
    by_cases unmapped : g.maplen = 0
    · rw [ite_eq_left unmapped] at test
      have ordinary : ¬(g.lastIdx = 0 ∧ g.maplen ≠ 0) := fun p => p.2 unmapped
      obtain ⟨w,jump,str,kw⟩ := b55_class y m st (((ku.trans ky).word 15).trans ptr) f inv.2.1 (regular ordinary) ordinary
      exact ⟨w,(path.trans (StepsLe.blockAt (n:=8) func_malloc test (by decide))).trans
        (StepsLe.blockAt (n:=24) func_malloc jump (by decide)),str,(ku.trans ky).trans kw⟩
    · rw [ite_eq_right unmapped] at test
      obtain ⟨w,jump,str,kw⟩ := b51_mapped y m st (((ku.trans ky).word 15).trans ptr) f last unmapped
      exact ⟨w,(path.trans (StepsLe.blockAt (n:=8) func_malloc test (by decide))).trans
        (StepsLe.blockAt (n:=24) func_malloc jump (by decide)),str,(ku.trans ky).trans kw⟩
  · rw [ite_eq_right last] at first
    have ordinary : ¬(g.lastIdx = 0 ∧ g.maplen ≠ 0) := fun p => last p.1
    obtain ⟨w,jump,str,kw⟩ := b55_class u m st ((ku.word 15).trans ptr) f inv.2.1 (regular ordinary) ordinary
    exact ⟨w,(StepsLe.blockAt (n:=16) func_malloc first (by decide)).trans
      (StepsLe.blockAt (n:=24) func_malloc jump (by decide)),str,ku.trans kw⟩

end ProvableZdr.Mallocng.Malloc

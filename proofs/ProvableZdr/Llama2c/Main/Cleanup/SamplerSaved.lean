import ProvableZdr.Llama2c.Main.Cleanup.SamplerReceipt
import ProvableZdr.Llama2c.Main.Cleanup.SamplerPost
import ProvableZdr.Llama2c.Main.Cleanup.ReturnCut

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs Mallocng

private theorem wordAfterSampler {l H s z o J off v}
    (post : HeapPost (freeCallAt l H s) o J freeScratch none) (store : z.external=o.store)
    (fit : off+8≤976) (old : Word s ((reg s .rsp+8)+BitVec.ofNat 64 off) 8 (BitVec.toNat (w:=64) v)) :
    Word z ((reg s .rsp+8)+BitVec.ofNat 64 off) 8 v.toNat := by
  let base := reg s .rsp+8
  have rd : Readable o.store base 976 :=
    (post.keepAfter (base,976) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
  have addr := toNat_add_ofNat rd.1 (show off<976 by omega)
  have read : Readable z.external (base+BitVec.ofNat 64 off) 8 := by
    rw [store]; exact rd.sub (by rw [addr]; omega) (by rw [addr]; omega)
  apply BuildTokenizerSampler.wordOfLoad read (by decide) (old.bound (by decide))
  rw [store]; exact (samplerKeptWord post fit).trans (Epilogue.loadSaved old)

/-- The first sampler RET transports main's original register saves and return word
    into the same decision prefix as the physical free receipt. -/
theorem samplerSaved {l ds finish H J o} (start : Saved l .freeSampler ds)
    (receipt : ReturnedCall l ds finish none)
    (post : HeapPost (freeCallAt l H (atPrefix l ds)) o J freeScratch none)
    (store : (atPrefix l finish).external=o.store) : Saved l .samplerFreed finish := by
  obtain ⟨entry,tail,split,main,_,sp,ret,words⟩ := start
  change reg (atPrefix l ds) .rsp+8=reg (atPrefix l entry) .rsp-968 at sp
  obtain ⟨turns,_,run⟩ := receipt.interval
  have nextSp := receipt.popped.trans sp
  refine ⟨entry,tail++turns,run.trans ((congrArg (· ++ turns) split).trans (List.append_assoc ..)),main,trivial,?_,?_,?_⟩
  · change reg (atPrefix l finish) .rsp+0=_; simpa using nextSp
  · rw [←sp] at ret ⊢
    exact wordAfterSampler (v:=(0x405ef3#64)) post store (off:=968) (by decide) ret
  · intro a listed
    have old := words a listed
    rw [←sp] at old ⊢
    apply wordAfterSampler post store _ old
    simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The exit-time callback, weak function, lock, flag and TID word are in
    the native heap call's keep list, along with the main frame. -/
theorem samplerExitReads {l H s o J} (post : HeapPost (freeCallAt l H s) o J freeScratch none)
    (exit : ExitReads s.external) (tid : memLoad s.external 0x4180a8 32=BitVec.ofNat 32 l.tid.val) :
    ExitReads o.store ∧ memLoad o.store 0x4180a8 32=BitVec.ofNat 32 l.tid.val := by
  have keep (x : Range) (listed : x∈staticKeep) : x∈(freeCallAt l H s).keep :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ listed)
  have cell {a : BitVec 64} {n : Nat} (member : (a,n)∈staticKeep) :
      Readable o.store a n ∧ memLoad o.store a (8*n)=memLoad s.external a (8*n) := by
    refine ⟨(post.keepAfter _ (keep _ member)).2,?_⟩
    have w := Musl.Stdio.FileHeap.fieldKept (off:=0) (bits:=8*n) post.keep (keep _ member) (by simp)
    simpa only [Musl.Stdio.field, freeCallAt, BitVec.add_zero] using w
  have f := cell (a:=0x416fa8) (n:=8) (by decide)
  have w := cell (a:=0x416fe0) (n:=8) (by decide)
  have lock := cell (a:=0x417328) (n:=4) (by decide)
  have word_ := cell (a:=0x4180a8) (n:=4) (by decide)
  exact ⟨⟨⟨f.1,f.2.trans exit.fini.2⟩,⟨w.1,w.2.trans exit.weak.2⟩,
    ⟨lock.1,lock.2.trans exit.lock.2⟩,word_.1,(cell (a:=0x417320) (n:=1) (by decide)).1⟩,word_.2.trans tid⟩

end ProvableZdr.Llama2c.Main.Cleanup

import ProvableZdr.Llama2c.Musl.Stdio.FreadContents

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A complete item contains every byte. For an incomplete item the
destination retains the exact prefix, even when EOF or a failing read is
the last observation. The witnesses identify every contributing inode slice. -/
theorem Result.contents {c o log} (res : Result c o log) (g : DestRoom c) :
    ∃ n m prior tail bs, log=prior++tail ∧ tail.length≤1 ∧ Delivered c n m prior bs ∧ bs.length=n.toNat ∧
      (word o.values 0=1 ∧ bs.length=(size c).toNat ∨ word o.values 0=0 ∧ bs.length<(size c).toNat) ∧
      ∀ i (hi : i<bs.length), memLoad o.store (dst c+BitVec.ofNat 64 i) 8=bs[i] := by
  cases res with
  | full past one =>
    obtain ⟨bs,delivered,length,_,read⟩ := past.contents g
    exact ⟨_,_,_,[],bs,(List.append_nil _).symm,by decide,delivered,length,.inl ⟨one,length⟩,read⟩
  | sticky past short stopped zero =>
    obtain ⟨bs,delivered,length,upper,read⟩ := past.contents g
    obtain ⟨oriented,mode,_,store⟩ := stopped
    refine ⟨_,_,_,[],bs,(List.append_nil _).symm,by decide,delivered,length,.inr ⟨zero,length ▸ short⟩,?_⟩
    intro i hi; rw [store]
    exact (modeByte g past upper mode (length ▸ hi)).trans (read i hi)
  | stopped past short step _ store zero =>
    obtain ⟨bs,delivered,length,upper,read⟩ := past.contents g
    obtain ⟨_,_,before,answers,_,_,_,_,_,_,logEq,_⟩ := step.result
    refine ⟨_,_,_,_,bs,rfl,by rw [logEq]; exact Nat.le_refl 1,delivered,length,.inr ⟨zero,length ▸ short⟩,?_⟩
    intro i hi; rw [store]
    exact (step.earlier past g upper (length ▸ hi)).trans (read i hi)

end ProvableZdr.Llama2c.Musl.Stdio.Fread

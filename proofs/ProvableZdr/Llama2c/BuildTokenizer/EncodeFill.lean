import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndex

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng SortTree Img.Fn.encode

/-- Only the new TokenIndex array is writable throughout the population loop.
    Every completed pointer equals the corresponding pointer in the original vocabulary table. -/
structure Filled (seed m : KernelData) (t : Tables) (dst : BitVec 64) (n : Nat) : Prop where
  frame : KeptBytes seed m [(dst,512000)]
  pointer : ∀ i<n, memLoad m (cell dst i) 64=t.ptr seed i
  id : ∀ i<n, memLoad m (cell dst i+8) 32=BitVec.ofNat 32 i

theorem Filled.empty (m : KernelData) (t : Tables) (dst : BitVec 64) : Filled m m t dst 0 :=
  ⟨.refl ..,by intro i hi; omega,by intro i hi; omega⟩

theorem Filled.succ {seed m t dst i} (r : IndexRoom seed t dst) (h : Filled seed m t dst i) (hi : i<32000) :
    Filled seed (install t dst i m) t dst (i+1) := by
  have now := r.kept h.frame
  obtain ⟨ptrAddr,idAddr,srcAddr⟩ := r.loc hi
  have end_ := r.index.1
  have writes := installFrame m t dst i
  have inside {w : Range} (hw : w∈indexWrites dst i) :
      (cell dst i).toNat≤w.1.toNat ∧ w.1.toNat+w.2≤(cell dst i).toNat+16 := by
    simp only [indexWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · change (cell dst i).toNat≤(cell dst i+8).toNat ∧ (cell dst i+8).toNat+4≤(cell dst i).toNat+16; omega
    · exact ⟨Nat.le_refl _,by change (cell dst i).toNat+8≤_; omega⟩
  have frame := h.frame.absorb writes (fun w hw => ⟨(dst,512000),by simp,
    Nat.le_trans (by change dst.toNat≤(cell dst i).toNat; omega) (inside hw).1,
    Nat.le_trans (inside hw).2 (by change (cell dst i).toNat+16≤dst.toNat+512000; omega),end_⟩)
  have earlier {a : BitVec 64} {bits : Nat} (low : a.toNat+bits/8≤(cell dst i).toNat) :
      memLoad (install t dst i m) a bits=memLoad m a bits := by
    apply writes.load_disj now.injective (by omega)
    intro w hw
    have loc := inside hw
    exact ⟨by omega,.inl (Nat.le_trans low loc.1)⟩
  have src : t.ptr m i=t.ptr seed i := by
    apply h.frame.load_disj r.injective (by change (t.cell i).toNat+8≤_; have := r.vocab.1; omega)
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨end_,NumDisjoint.within (show Within (t.cell i,8) (t.vocab,256000) from ?_) ⟨Nat.le_refl _,Nat.le_refl _⟩ r.apart⟩
    change t.vocab.toNat≤(t.cell i).toNat ∧ (t.cell i).toNat+8≤t.vocab.toNat+256000
    omega
  have wr : Writable Img.image.code m (cell dst i) 8 := now.index.sub (by omega) (by omega)
  have wi : Writable Img.image.code m (cell dst i+8) 4 := now.index.sub (by omega) (by omega)
  let a := memStore m (cell dst i+8) (BitVec.ofNat 32 i)
  have first : KeptBytes m a [(cell dst i+8,4)] := .store ..
  have second : KeptBytes a (install t dst i m) [(cell dst i,8)] := .store ..
  refine ⟨frame,?_,?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prev|same
    · have pos := (r.loc (by omega : j<32000)).1
      exact (earlier (by change (cell dst j).toNat+8≤_; omega)).trans (h.pointer j prev)
    · subst j
      exact (memLoad_memStore_kernel Img.image.code a (cell dst i) (by decide) (by decide) _ (first.writable wr)).trans src
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prev|same
    · have pos := (r.loc (by omega : j<32000)).2.1
      exact (earlier (by change (cell dst j+8).toNat+4≤_; omega)).trans (h.id j prev)
    · subst j
      refine (second.load_disj (now.injective.of_space first.space) (n:=32) wi.1 ?_).trans
        (memLoad_memStore_kernel Img.image.code m (cell dst i+8) (by decide) (by decide) _ wi)
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact ⟨wr.1,.inr (show (cell dst i).toNat+8≤(cell dst i+8).toNat by omega)⟩

/-- The complete population loop executes seven machine instructions per entry. -/
theorem fillLoop {seed t dst} (r : IndexRoom seed t dst) (s : Frames) (remaining : Nat)
    {i m v} (count : i+remaining=32000) (pre : Filled seed m t dst i) (reg : IndexRegs v t dst i) :
    ∃ w k, StepsLe Img.image (7*remaining)
      (if remaining=0 then block 49 b49 v m s else block 48 b48 v m s) (block 49 b49 w k s) ∧
      Filled seed k t dst 32000 ∧ IndexRegs w t dst 32000 ∧ RegistersKeptBut [0,1,2,19] v w := by
  induction remaining generalizing i m v with
  | zero =>
    simp only [Nat.add_zero] at count
    subst i
    exact ⟨v,m,StepsLe.refl _ _,pre,reg,fun _ _ => rfl⟩
  | succ n ih =>
    have within : i<32000 := by omega
    obtain ⟨x,step,regs,keep⟩ := indexStep (r.kept pre.frame) reg s within
    obtain ⟨w,k,tail,filled,after,later⟩ := ih (by omega : i+1+n=32000) (pre.succ r within) regs
    have end_ : i+1=32000 ↔ n=0 := by omega
    simp only [end_] at step
    have path := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 48).length≤7)
    exact ⟨w,k,(path.trans tail).mono (by omega),filled,after,fun j hj => (later j hj).trans (keep j hj)⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode

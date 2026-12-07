import ProvableZdr.Llama2c.Musl.Fn.QsortArguments

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def repairChild (c : Call) (u : Tree) (earlier : List Tree) (mask : Nat) (trust : Bool)
    (keys : Nat → List UInt8) (L : Nat) (w : Regs) (m : KernelData) : Trinkle.TrinkleCall :=
  ⟨⟨w,m⟩,(header c).base,u,keys,L,(header c).sp+64,earlier,mask,trust⟩

/-- For all four call sites the child stack lies inside the qsort scratch,
including the two incoming arguments that trinkle reads above its return PC. -/
theorem repairData {c u earlier mask trust keys L src w m off}
    (stk : Stack c) (st : ArrayState c keys L m src) (bound : u.endIdx ≤ 32000)
    (lo : 1360≤off) (hi : off≤1376) (rsp : word w 4=stackAt c off) :
    let rc := repairChild c u earlier mask trust (keys ∘ src) L w m
    Trinkle.Stack rc ∧ Trinkle.Data rc ∧ Trinkle.Immutable rc := by
  let t := header c
  let rc := repairChild c u earlier mask trust (keys ∘ src) L w m
  have sp : rc.rsp.toNat=(bottom c).toNat+off := by
    change (word w 4).toNat=_; rw [rsp,stk.offset (by omega)]
  have low : 1360≤rc.rsp.toNat := by omega
  have bot : rc.bottom.toNat=rc.rsp.toNat-1360 := rsp_sub_toNat low
  have a := stk.read.1
  have b := st.vocab.read.1
  have inj := AllInjective.of_space st.frame.space stk.injective
  have range : Trinkle.Stack rc := ⟨low,st.frame.readable (stk.read.sub (by omega) (by omega)),
    st.frame.writable (stk.write.sub (by omega) (by omega)),inj⟩
  have sep : t.base.toNat+512000≤(bottom c).toNat ∨ (bottom c).toNat+2296≤t.base.toNat := st.vocab.away
  have cellLow : t.base.toNat+16*u.endIdx≤Memory.userLimit := by change t.base.toNat+512000≤_ at b; omega
  have address (i : Nat) (h : i≤21) : (t.sizeSlot i).toNat=(bottom c).toNat+1464+8*i := by
    have start : (t.sp+64).toNat=(bottom c).toNat+1464 := by
      rw [show t.sp+64=stackAt c 1464 from headerAt c 64,stk.offset (by decide)]
    change (t.sp+64+BitVec.ofNat 64 (8*i)).toNat=_
    rw [toNat_add_ofNat stk.tableRead.1 (by omega : 8*i<176),start]
  have data : Trinkle.Data rc := by
    refine ⟨cellLow,?_,fun i h => st.vocab.element i (Nat.lt_of_lt_of_le h bound),
      fun i h => st.vocab.cellRead (Nat.lt_of_lt_of_le h bound),fun i h => st.vocab.cellWrite (Nat.lt_of_lt_of_le h bound),
      ?_,?_,fun i h => st.vocab.short _ (Nat.lt_of_lt_of_le h bound)⟩
    · change t.base.toNat+16*u.endIdx≤rc.bottom.toNat ∨ rc.bottom.toNat+1384≤t.base.toNat; omega
    · intro i h; exact (st.vocab.strings i (Nat.lt_of_lt_of_le h bound)).sub a (by omega) (by omega)
    · intro k hk
      obtain ⟨rd,v⟩ := st.locals.sizes k hk
      have pos := address k hk
      exact ⟨rd,v,inj.apart rd.1 range.read.1 (Or.inr (show rc.bottom.toNat+1384≤(t.sizeSlot k).toNat by omega))⟩
  refine ⟨range,data,?_,?_⟩
  · intro i h
    exact (st.vocab.immutable i (Nat.lt_of_lt_of_le h bound)).sub b (Nat.le_refl _) (by
      change t.base.toNat+16*u.endIdx≤t.base.toNat+512000; omega)
  · intro k hk
    obtain ⟨rd,_⟩ := st.locals.sizes k hk
    have pos := address k hk
    exact inj.apart rd.1 cellLow (show (t.sizeSlot k).toNat+8≤t.base.toNat ∨ t.base.toNat+16*u.endIdx≤(t.sizeSlot k).toNat by omega)

end ProvableZdr.Llama2c.Qsort

import ProvableZdr.Llama2c.RunState.Machine.Retained
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.BuildTransformer.Stack

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng Musl.Stdio
open Llama2c.Main

set_option maxRecDepth 12000

private theorem tailWord {s t : KernelState} {base : BitVec 64} {off value}
    (keep : BytesKept s.external t.external (retained s base))
    (read : Readable t.external (base+344) 632) (low : 344 ≤ off) (fit : off+8≤976)
    (old : Word s (base+BitVec.ofNat 64 off) 8 value) (small : value<2^64) :
    Word t (base+BitVec.ofNat 64 off) 8 value := by
  have mem : (base+344,632)∈retained s base :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have pos : base+BitVec.ofNat 64 off=(base+344)+BitVec.ofNat 64 (off-344) := by
    calc
      _ = base+BitVec.ofNat 64 (344+(off-344)) := by rw [show 344+(off-344)=off from by omega]
      _ = _ := by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have offset : ((base+344)+BitVec.ofNat 64 (off-344)).toNat=(base+344).toNat+(off-344) :=
    toNat_add_ofNat read.1 (by omega)
  have rd : Readable t.external (base+BitVec.ofNat 64 off) 8 := by
    apply read.sub <;> rw [pos,offset] <;> omega
  have bound := old.bound (by decide)
  have loaded := BuildTokenizerSampler.loadOfWord (old.readable (by decide)) (by decide) bound old small
  have same : memLoad t.external (base+BitVec.ofNat 64 off) 64=memLoad s.external (base+BitVec.ofNat 64 off) 64 := by
    rw [pos];exact FileHeap.fieldKept keep mem (off:=off-344) (bits:=64) (by omega)
  have result := BuildTokenizerSampler.wordOfLoad rd (by decide) bound (same.trans loaded)
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] using result

/-- The six saved registers and the return into CRT remain bound to the
    original main entry in this same decision history. -/
theorem savedAfterState {l ds tail t} (old : Saved l .state ds) (store : atPrefix l (ds++tail)=t)
    (stack : reg t .rsp=reg (atPrefix l ds) .rsp+8)
    (keep : BytesKept (atPrefix l ds).external t.external (retained (atPrefix l ds) (reg t .rsp)))
    (read : Readable t.external (reg t .rsp+344) 632) : Saved l .transformerBack (ds++tail) := by
  obtain ⟨entered,prior,source,pc,_,pos,back,words⟩ := old
  let base := reg (atPrefix l entered) .rsp-968
  change reg (atPrefix l ds) .rsp+8=base at pos
  have baseEq := stack.trans pos
  rw [baseEq] at keep read
  refine ⟨entered,prior++tail,by rw [source,List.append_assoc],pc,trivial,?_,?_,?_⟩
  · change reg (atPrefix l (ds++tail)) .rsp+0=base
    rw [store]
    calc
      _ = reg t .rsp := by bv_omega
      _ = base := baseEq
  · rw [store]
    exact tailWord (off:=968) keep read (by decide) (by decide) back (by decide)
  · intro q hq
    rw [store]
    have sizes : ∀ a∈savedRegisters,344≤a.2 ∧ a.2+8≤976 := by decide
    exact tailWord keep read (sizes _ hq).1 (sizes _ hq).2 (words _ hq) (BitVec.isLt _)

/-- The next call reads the vocabulary size and sequence length from their
    concrete transformer offsets in main's frame. -/
theorem backLayout {l ds H t} (cut : CutState l .state ds H)
    (stack : reg t .rsp = reg (atPrefix l ds) .rsp+8)
    (keep : BytesKept (atPrefix l ds).external t.external (retained (atPrefix l ds) (reg t .rsp)))
    (win : Llama2c.Calls.Window t.external (reg t .rsp+968) 32712 56) : Cut.transformerBack.layout l t := by
  let s := atPrefix l ds
  let base := reg t .rsp
  have slot : StateSlot l ds H s := cut.extra
  have srcBase : reg s .rsp+88=base+80 := by dsimp [base,s];rw [stack];bv_omega
  have cfg := slot.config.2
  change ∀ off val, _ → memLoad _ ((reg s .rsp+88)+BitVec.ofNat 64 off) 32=BitVec.ofNat 32 val at cfg
  rw [srcBase] at cfg
  have head : (base,216)∈retained s base := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  change Llama2c.Calls.Window t.external (base+968) 32712 56 at win
  have cap : (base+968).toNat+56≤AddressSpace.userAddressLimit := by
    dsimp [base]; rw [stack]; exact slot.top
  have one (k value : Nat) (which : (k=104 ∧ value=4096) ∨ (k=100 ∧ value=32000)) :
      Word t (base+BitVec.ofNat 64 k) 4 value := by
    have bound : k≤968 := by rcases which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    have address : base+BitVec.ofNat 64 k=(base+968)-BitVec.ofNat 64 (968-k) := by
      rcases which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> bv_omega
    have pos := win.at_ (k:=968-k) (by omega)
    have read : Readable t.external (base+BitVec.ofNat 64 k) 4 :=
      address ▸ win.readAt (by omega) (by omega)
    have small : (base+BitVec.ofNat 64 k).toNat+4≤AddressSpace.userAddressLimit := by rw [address,pos];omega
    have kept := FileHeap.fieldKept keep head (off:=k) (bits:=32) (by rcases which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)
    have old : memLoad s.external (base+BitVec.ofNat 64 k) 32=BitVec.ofNat 32 value := by
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [show base+BitVec.ofNat 64 104=base+80+BitVec.ofNat 64 24 by bv_omega]
        exact cfg 24 4096 (by decide)
      · rw [show base+BitVec.ofNat 64 100=base+80+BitVec.ofNat 64 20 by bv_omega]
        exact cfg 20 32000 (by decide)
    have got := BuildTokenizerSampler.wordOfLoad read (by decide) small (kept.trans old)
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact got
  exact ⟨one 104 4096 (.inl ⟨rfl,rfl⟩),one 100 32000 (.inr ⟨rfl,rfl⟩)⟩

end ProvableZdr.Llama2c.RunState.Machine

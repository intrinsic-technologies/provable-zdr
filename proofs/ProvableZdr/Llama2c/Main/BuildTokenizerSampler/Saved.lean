import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete

/-- The six middle cuts all use main's caller return word and its six saved registers. -/
def mainCuts : List Cut :=
  [.transformerBack,.tokenizer,.tokenizerBack,.sampler,.samplerBack,.chat]

private theorem savedView {l c ds} (mid : c∈mainCuts) : Saved l c ds ↔
    ∃ entered tail, ds=entered++tail ∧ AtPC l (atPrefix l entered) Cut.main.pc ∧
      let base := reg (atPrefix l entered) .rsp-968
      let s := atPrefix l ds
      innerFrame l c ds base ∧ reg s .rsp+BitVec.ofNat 64 (callerDepth c)=base ∧
      Composition.Word s (base+968) 8 0x405ef3 ∧
      ∀ save∈savedRegisters, Composition.Word s (base+BitVec.ofNat 64 save.2) 8
        (reg (atPrefix l entered) save.1).toNat := by
  simp only [mainCuts,List.mem_cons,List.not_mem_nil,or_false] at mid
  rcases mid with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Extend the witness of the original call to main along these very decisions.
Heap replies may change other stack bytes. Only the seven saved words matter. -/
theorem savedOnMain {l a b ds turns} (from_ : a∈mainCuts) (to_ : b∈mainCuts)
    (before : Saved l a ds)
    (stack : reg (atPrefix l (ds++turns)) .rsp+BitVec.ofNat 64 (callerDepth b) =
      reg (atPrefix l ds) .rsp+BitVec.ofNat 64 (callerDepth a))
    (inner : innerFrame l b (ds++turns) (reg (atPrefix l ds) .rsp+BitVec.ofNat 64 (callerDepth a)))
    (keep : ∀ off ∈ 968 :: savedRegisters.map Prod.snd, ∀ word, word < 2^64 →
      let addr := (reg (atPrefix l ds) .rsp+BitVec.ofNat 64 (callerDepth a))+BitVec.ofNat 64 off
      Composition.Word (atPrefix l ds) addr 8 word → Composition.Word (atPrefix l (ds++turns)) addr 8 word) :
    Saved l b (ds++turns) := by
  obtain ⟨entry,tail,source,pc,_,base,ret,regs⟩ := (savedView from_).mp before
  apply (savedView to_).mpr
  refine ⟨entry,tail++turns,by rw [source,List.append_assoc],pc,base ▸ inner,stack.trans base,?_,?_⟩
  · rw [←base] at ret ⊢
    exact keep 968 (List.mem_cons_self ..) _ (by decide) ret
  · intro save mem
    have word := regs save mem
    rw [←base] at word ⊢
    exact keep save.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)) _ (BitVec.isLt _) word

/-- A retained eight-byte load on a readable word gives the same frozen
physical word in the destination's selected address space. -/
theorem keepPhysicalWord {s z : KernelState} {p : BitVec 64} {v : Nat}
    (fits : v<2^64) (read : Readable s.external p 8) (read' : Readable z.external p 8)
    (cap : p.toNat+8≤AddressSpace.userAddressLimit)
    (eq : memLoad z.external p 64=memLoad s.external p 64) (h : Composition.Word s p 8 v) :
    Composition.Word z p 8 v := by
  have old := loadOfWord read (by decide) cap h fits
  have kept := wordOfLoad read' (by decide) cap (eq.trans old)
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] using kept

/-- The sampler's and mode's uppermost store ends at base+80. Hence the
main return word and six saved GPRs are outside every such write. -/
theorem savedWordAfterWrites {l H s base z ws} (loc : MainLocalsMem l H s base)
    (frame : KeptBytes s.external z.external ws)
    (below : ∀ r∈ws, r.1.toNat+r.2≤base.toNat+80)
    {off} (slot : off∈968::savedRegisters.map Prod.snd) {v} (fits : v<2^64)
    (word : Composition.Word s (base+BitVec.ofNat 64 off) 8 v) :
    Composition.Word z (base+BitVec.ofNat 64 off) 8 v := by
  have range : ∀ i∈968::savedRegisters.map Prod.snd, 920≤i ∧ i≤968 := by decide
  obtain ⟨lo,hi⟩ := range off slot
  have w := loc.heap.window
  have dest : base+BitVec.ofNat 64 off=(base+968)-BitVec.ofNat 64 (968-off) := by
    rw [←BitVec.ofNat_sub_ofNat_of_le 968 off (by omega) hi]
    bv_omega
  have pos := w.at_ (show 968-off≤32712 by omega)
  have top := loc.top
  have low := w.low
  have beq := w.at_ (by decide : 968≤32712)
  change ((base+968)-968).toNat=(base+968).toNat-968 at beq
  simp only [BitVec.add_sub_cancel] at beq
  have rd : Readable s.external (base+BitVec.ofNat 64 off) 8 := by
    rw [dest]; exact w.readAt (by omega) (by omega)
  have cap : (base+BitVec.ofNat 64 off).toNat+8≤AddressSpace.userAddressLimit := by
    rw [dest,pos]; omega
  apply keepPhysicalWord fits rd (frame.readable rd) cap _ word
  apply frame.load_disj w.injective (by rw [dest,pos]; have := w.high; omega)
  intro r hr
  have bound := below r hr
  refine ⟨by have := w.high; omega, .inr ?_⟩
  change r.1.toNat+r.2≤(base+BitVec.ofNat 64 off).toNat
  rw [dest,pos]; omega

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

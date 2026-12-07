import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowFrame
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange
import ProvableZdr.Llama2c.Calls.SlotLayout

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Musl.Stdio Mallocng Llama2c.Main.BuildTokenizerSampler

/-- The two portions of main's window outside the tokenizer object are
    subranges of the single 976-byte caller range. The argv, literals, and
    sentinel ranges are retained directly. -/
theorem tableFrameCovers (s : KernelState) {keep} (incl : ∀ r ∈ samplerKeep s.external (reg s .rsp+8), r ∈ keep) :
    ∀ r ∈ frameKeep s, FileHeap.Covered keep r.1 (max 1 r.2) := by
  let base := reg s .rsp+8
  have bank : (base,976) ∈ keep := incl _ (by simp [samplerKeep,base])
  intro r hr
  have exactRange (r : Range) (h : r ∈ samplerKeep s.external base) (pos : 1 ≤ r.2) :
      FileHeap.Covered keep r.1 (max 1 r.2) :=
    ⟨r.1,r.2,0,incl r h,by simp,by omega⟩
  simp only [frameKeep,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨base,976,0,bank,by simp [base],by change 0 + max 1 368 ≤ 976; decide⟩
  · exact ⟨base,976,912,bank,rfl,by change 912 + max 1 64 ≤ 976; decide⟩
  all_goals apply exactRange _ (by simp [samplerKeep,base]); simp

theorem tableBytesCovered {m k keep smaller} (h : BytesKept m k keep)
    (covered : ∀ r ∈ smaller, FileHeap.Covered keep r.1 (max 1 r.2)) : BytesKept m k smaller := by
  intro r hr i hi
  obtain ⟨p,n,j,member,addr,fit⟩ := covered r hr
  rw [addr,BitVec.add_assoc,←BitVec.ofNat_add]
  exact h (p,n) member (j+i) (by dsimp; omega)

/-- Restrict the caller heap to protected subranges. The first byte of
    every empty range also has to be covered, as required by HeapHere. -/
theorem tableHeapCovered {E H tp keep smaller m top below above}
    (here : Calls.HeapHere E H tp keep m top below above)
    (covered : ∀ r ∈ smaller, FileHeap.Covered keep r.1 (max 1 r.2)) :
    Calls.HeapHere E H tp smaller m top below above := by
  have bounds {r : Range} {p n off} (inKeep : (p,n) ∈ keep) (addr : r.1=p+BitVec.ofNat 64 off)
      (fit : off+max 1 r.2 ≤ n) : Within (keepRange r) (keepRange (p,n)) ∧ Within r (p,n) := by
    have rd := here.keepMapped _ inKeep
    have pos := toNat_add_ofNat rd.1 (i:=off) (by change off < max 1 n; omega)
    change (p + BitVec.ofNat 64 off).toNat = p.toNat + off at pos
    dsimp [Within,keepRange]
    rw [addr,pos]; omega
  refine {here with keepOff := ?_, keepMapped := ?_}
  · intro r hr
    obtain ⟨p,n,i,member,addr,fit⟩ := covered r hr
    obtain ⟨one,raw⟩ := bounds member addr fit
    obtain ⟨regs,ctx,errno⟩ := here.keepOff _ member
    exact ⟨fun region hr => NumDisjoint.within one ⟨Nat.le_refl _,Nat.le_refl _⟩ (regs region hr),
      NumDisjoint.within raw ⟨Nat.le_refl _,Nat.le_refl _⟩ ctx,
      NumDisjoint.within raw ⟨Nat.le_refl _,Nat.le_refl _⟩ errno⟩
  · intro r hr
    obtain ⟨p,n,i,member,addr,fit⟩ := covered r hr
    have inside := (bounds member addr fit).1
    exact (here.keepMapped _ member).sub inside.1 inside.2

end ProvableZdr.Llama2c.BuildTokenizer.Machine

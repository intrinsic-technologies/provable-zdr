import ProvableZdr.Llama2c.BuildTokenizer.EncodeSeed
import ProvableZdr.Llama2c.BuildTokenizer.EncodeInput

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Img.Fn.encode
open Prelude.Execution.CallingConvention (mxcsrControlBits)

set_option maxHeartbeats 500000

def seedWrites (sp array count : BitVec 64) : List Range :=
  ([(count,4),(array,4)]++SearchSite.dummy.stackWrites sp)++[(count,4),(array+4,4)]

structure StartRoom (v : Regs) (m : KernelData) (bs : List UInt8) (src : Nat → Nat) : Prop where
  text : CString m (word v 3) (91::bs)
  readArray : Readable m (word v 5) 4608
  writeArray : Writable Img.image.code m (word v 5) 4608
  readCount : Readable m (word v 14) 4
  writeCount : Writable Img.image.code m (word v 14) 4
  split : Apart m (word v 14) 4 (word v 5) 4608
  injective : AllInjective m
  textAway : ∀ r∈seedWrites (word v 4) (word v 5) (word v 14), Apart m (word v 3) ((91::bs).length+1) r.1 r.2
  arrayAway : ∀ r∈SearchSite.dummy.stackWrites (word v 4), Apart m (word v 5) 4608 r.1 r.2
  countAway : ∀ r∈SearchSite.dummy.stackWrites (word v 4), Apart m (word v 14) 4 r.1 r.2
  search : ∀ x, RegistersKeptBut [19] v x → SearchMemory .dummy x (seedStore v m (word v 5) 1 1) [32] src

private theorem savedSeed {v w : Regs} (k : RegistersKeptBut [0,1,2,19] v w) :
    CalleeSavedKept v w ∧ word w 4=word v 4 ∧ w[22]=v[22] := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,savedControls_of_eq ?_ ?_⟩,?_,?_⟩
  all_goals first | exact congrArg (Value.get 64) (k.get _ (by decide) (by decide))
                  | exact congrArg (fun z : Value => mxcsrControlBits (z.get 32)) (k.get 39 (by decide) (by decide))
                  | exact k.get 22 (by decide) (by decide)

private theorem firstStored {v m bs src} (r : StartRoom v m bs src) :
    Stored (seedStore v m (word v 5) 1 1) (word v 5) (word v 14) [1] := by
  let a := KeptBytes.store m (word v 14) (1#32)
  let b := KeptBytes.store (memStore m (word v 14) (1#32)) (word v 5) (1#32)
  have slot : Writable Img.image.code m (word v 5) 4 := r.writeArray.sub (by omega) (by omega)
  have split : Apart m (word v 14) 4 (word v 5) 4 := r.split.sub r.readArray.1 (by omega) (by omega)
  refine ⟨(a.trans b).readable r.readArray,(b.load r.readCount.1 (fun z hz => List.mem_singleton.mp hz ▸ Apart.of_space' a.space split)).trans
    (memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ r.writeCount),?_⟩
  intro i hi
  obtain rfl : i=0 := by change i<1 at hi; omega
  simpa [Assistant.cell,seedStore] using memLoad_memStore_kernel Img.image.code _ _ (by decide : 32%8=0) (by decide) (1#32) (a.writable slot)

/-- Execute the BOS and dummy-prefix branches. The resulting count and both
    token cells have their actual values even if the incoming count was arbitrary. -/
theorem seedRun {v m bs src} (s : Frames) (r : StartRoom v m bs src) :
    ∃ w k i, StepsLe Img.image 700 (block 22 b22 v m s) (block 33 b33 w k s) ∧
      Stored k (word v 5) (word v 14) [1,i] ∧ Sequence [1,i] ∧ Calls.Tokenizer.piece i=[32] ∧
      CString k (word w 3) (91::bs) ∧ word w 0=91 ∧ CalleeSavedKept v w ∧ word w 4=word v 4 ∧
      w[22]=v[22] ∧ KeptBytes m k (seedWrites (word v 4) (word v 5) (word v 14)) := by
  let base := word v 5
  let count := word v 14
  let first := seedStore v m base 1 1
  have whole (z) (hz : z∈seedWrites (word v 4) base count) : Apart m (word v 3) 1 z.1 z.2 :=
    ((r.textAway z hz).symm.sub r.text.2.1.1 (by omega) (by omega)).symm
  have rd := r.text.head
  have room : SeedRoom v m base := ⟨r.writeCount,r.writeArray.sub (by dsimp [base]; omega) (by dsimp [base]; omega),rd.1,rd.2,
    whole (count,4) (by simp [seedWrites]),whole (base,4) (by simp [seedWrites])⟩
  obtain ⟨x,start,reg⟩ := seedBos v m s room
  have firstPath := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn start (by decide : max 1 (counts 22).length≤4)
  have ⟨sx,spx,dfx⟩ := savedSeed (v:=v) (w:=x) (fun j hj => reg j (by intro e; apply hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢; omega))
  have born : KeptBytes m first [(count,4),(base,4)] := (KeptBytes.store m count (1#32)).trans (KeptBytes.store _ base (1#32))
  obtain ⟨o,lookup,found,so,spo,dfo,fr⟩ := lookupAt .dummy s (r.search x reg)
  rw [spx] at fr
  obtain ⟨y,i,hit,valid,key,id,hy⟩ := readDummy o.values o.store s found
  have ⟨sy,spy,dfy⟩ := savedSeed (v:=o.values) (w:=y) (fun j hj => hy j (by intro e; apply hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢; omega))
  have saved := (sx.trans so).trans sy
  have arr : word y 5=base := saved.2.1
  have num : word y 14=count := saved.2.2.2.2.1
  have before := born.trans fr
  have old := (firstStored r).across fr (born.readable r.readCount) (by decide)
    (fun z hz => Apart.of_space' born.space (r.arrayAway z hz)) (fun z hz => Apart.of_space' born.space (r.countAway z hz))
  have head : memLoad o.store (word y 3) 8=91 := by
    rw [saved.1]; exact (before.load (n:=8) rd.1.1 (fun z hz => whole z (List.mem_append_left _ hz))).trans rd.2
  have addr : (base+4).toNat=base.toNat+4 := toNat_add_ofNat r.readArray.1 (by decide : 4<4608)
  have slot : Writable Img.image.code m (base+4) 4 := r.writeArray.sub (by change base.toNat≤_; omega) (by change _≤base.toNat+4608; omega)
  have room' : SeedRoom y o.store (word y 5+4) := by
    refine ⟨num ▸ before.writable r.writeCount,arr ▸ before.writable slot,saved.1 ▸ before.readable rd.1,head,?_,?_⟩
    · rw [saved.1,num]; exact Apart.of_space' before.space (whole (count,4) (by simp [seedWrites]))
    · rw [saved.1,arr]; exact Apart.of_space' before.space (whole (base+4,4) (by simp [seedWrites]))
  obtain ⟨w,back,al,hw⟩ := seedDummy y o.store s room' i (num ▸ old.number) (num ▸ before.readable r.readCount) id
  have ⟨sw,spw,dfw⟩ := savedSeed (v:=y) (w:=w) (fun j hj => hw j (by intro e; apply hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢; omega))
  have finalSaved := saved.trans sw
  let mem := seedStore y o.store (word y 5+4) 2 (BitVec.ofNat 32 i)
  have wr : KeptBytes o.store mem [(count,4),(base+4,4)] := by
    rw [←num,←arr]; exact (KeptBytes.store o.store _ (2#32)).trans (KeptBytes.store _ _ (BitVec.ofNat 32 i))
  have fr' := before.trans wr
  have st := old.appendId i (by decide) (before.writable r.writeCount) (before.writable r.writeArray)
    (Apart.of_space' before.space r.split) (r.injective.of_space before.space)
  have eq : mem=pushId o.store base count 1 i := by unfold mem seedStore; rw [arr,num]; rfl
  have str := Trinkle.unchangedString r.text fr' r.textAway
  have last := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn back (by decide : max 1 (counts 26).length≤9)
  exact ⟨w,mem,i,(((firstPath.trans lookup).trans hit).trans last).mono (by decide),eq ▸ st,.start valid,key.symm,
    finalSaved.1 ▸ str,al,finalSaved,spw.trans (spy.trans (spo.trans spx)),dfw.trans (dfy.trans (dfo.trans dfx)),fr'⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode

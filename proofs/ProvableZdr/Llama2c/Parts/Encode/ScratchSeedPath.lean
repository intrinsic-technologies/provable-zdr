import ProvableZdr.Llama2c.Parts.Encode.EncodeLookupPath.EncodeBlock

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Llama2c.Main.BuildTokenizerSampler Llama2c.BuildTokenizer.Encode Img.Fn.encode
open Prelude.Execution.CallingConvention (mxcsrControlBits)

set_option maxHeartbeats 500000

namespace ScratchSeedPath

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

/-- The successful lookup branches to block 25, which loads the ID for the append in block 26. -/
private theorem readDummyPath (code : Code ["encode"]) (v : Regs) (m : KernelData) (s : Frames) (hs : ChatStack s) (found : Lookup m (word v 0) [32]) :
    ∃ w i, Path (block 24 b24 v m s) (block 26 b26 w m s) ∧
      i<32000 ∧ [32]=Calls.Tokenizer.piece i ∧ (word w 1).setWidth 32=BitVec.ofNat 32 i ∧ RegistersKeptBut [1,19] v w := by
  obtain ⟨nz,rd,i,hi,space,id⟩ := dummyHit found
  have ne : (Value.get 64 v[0]==0)=false := beq_eq_false_iff_ne.mpr nz
  have first : ∃ x, (block 24 b24 v m s).blockStep Img.image=.next (block 25 b25 x m s) ∧
      word x 0=word v 0 ∧ RegistersKeptBut [19] v x := by
    rw [Thread.blockStep_enter encodeFn,b24_eval]
    simp only [BitVec.and_self,Refine.testFlags_ZF,ne,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl,by program_kept_but⟩
  obtain ⟨x,step,ax,held⟩ := first
  have load : Readable m (Value.get 64 x[0]+8) 4 := by change Readable m (word x 0+8) 4; rw [ax]; exact rd
  have last : ∃ w, (block 25 b25 x m s).blockStep Img.image=.next (block 26 b26 w m s) ∧
      (word w 1).setWidth 32=BitVec.ofNat 32 i ∧ RegistersKeptBut [1] x w := by
    rw [Thread.blockStep_enter encodeFn,b25_eval]
    simp only [load,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    refine ⟨_,rfl,?_,by program_kept_but⟩
    change ((memLoad m (word x 0+8) 32).setWidth 64).setWidth 32=_
    rw [ax,id]; simp
  obtain ⟨w,back,cell,kept⟩ := last
  exact ⟨w,i,EncodeLookupPath.appendPath (EncodeLookupPath.blockPath code hs rfl step) (EncodeLookupPath.blockPath code hs rfl back),hi,space,cell,
    fun j hj => (kept j (by intro h; apply hj; simp_all)).trans (held j (by intro h; apply hj; simp_all))⟩

end ScratchSeedPath

open ScratchSeedPath

/-- Follow the BOS seed and initial lookup from block 22 to block 33. -/
theorem scratchSeedPath (code : Code ["encode"]) (lookup : LookupPath) : SeedPath := by
  intro v m bs src s hs r
  let base := word v 5
  let count := word v 14
  let first := seedStore v m base 1 1
  have whole (z) (hz : z∈seedWrites (word v 4) base count) : Apart m (word v 3) 1 z.1 z.2 :=
    ((r.textAway z hz).symm.sub r.text.2.1.1 (by omega) (by omega)).symm
  have rd := r.text.head
  have room : SeedRoom v m base := ⟨r.writeCount,r.writeArray.sub (by dsimp [base]; omega) (by dsimp [base]; omega),rd.1,rd.2,
    whole (count,4) (by simp [seedWrites]),whole (base,4) (by simp [seedWrites])⟩
  obtain ⟨x,start,reg⟩ := seedBos v m s room
  have firstPath := EncodeLookupPath.blockPath code hs rfl start
  have ⟨sx,spx,dfx⟩ := savedSeed (v:=v) (w:=x) (fun j hj => reg j (by intro e; apply hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢; omega))
  have born : KeptBytes m first [(count,4),(base,4)] := (KeptBytes.store m count (1#32)).trans (KeptBytes.store _ base (1#32))
  obtain ⟨o,lookup,found,so,spo,dfo,fr⟩ := lookup .dummy s hs (r.search x reg)
  rw [spx] at fr
  obtain ⟨y,i,hit,valid,key,id,hy⟩ := readDummyPath code o.values o.store s hs found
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
  have last := EncodeLookupPath.blockPath code hs rfl back
  exact ⟨w,mem,i,EncodeLookupPath.appendPath firstPath (EncodeLookupPath.appendPath lookup (EncodeLookupPath.appendPath hit last)),eq ▸ st,.start valid,
    finalSaved.1 ▸ str,al,finalSaved,spw.trans (spy.trans (spo.trans spx)),dfw.trans (dfy.trans (dfo.trans dfx)),fr'⟩

end ProvableZdr.Llama2c.Parts.Encode

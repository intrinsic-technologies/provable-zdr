import ProvableZdr.Llama2c.Main.Cleanup.TransformerNext

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

/-- Main-relative offsets of the two destructor objects. The embedded run state
    starts 136 bytes into the transformer object at main RSP + 80. -/
def objectOffset : Free.Owner → Nat | .transformer => 80 | .state => 216

def fieldIndex (k : Free.Owner) (i : Nat) : Nat := match k with | .transformer => i | .state => 10+i

theorem fieldAt {base : BitVec 64} {m : KernelData} (k : Free.Owner) {i}
    (site : i<k.calls) : transformerField m (base+80) (fieldIndex k i) =
      memLoad m (base+BitVec.ofNat 64 (objectOffset k+k.offset i)) 64 := by
  cases k with
  | transformer =>
    rw [show fieldIndex .transformer i=i from rfl,(layout (m:=m) (obj:=base+80)).1 i site]
    rw [BitVec.ofNat_add,←BitVec.add_assoc]; rfl
  | state =>
    have small : i<16 := by change i<15 at site; omega
    rw [show fieldIndex .state i=10+i from rfl,(layout (m:=m) (obj:=base+80)).2.2 i small]
    rw [BitVec.ofNat_add,←BitVec.add_assoc]
    congr 2
    change base+80+136=base+216
    bv_omega

theorem fieldRoom (k : Free.Owner) {i} (site : i<k.calls) :
    objectOffset k+k.offset i+8≤976 ∧ fieldIndex k i<26 := by
  cases k with
  | state => change i<15 at site; change 216+8*i+8≤976 ∧ 10+i<26; omega
  | transformer =>
    change i<9 at site
    change 80+((if i<2 then 32 else 48)+8*i)+8≤976 ∧ i<26
    split <;> omega

/-- Admit each ordinary CALL after the first in either destructor. The source
    word is read from the surviving main frame. Earlier frees may have returned
    null pointers and may have seen accepted timer expiries. -/
theorem middleCall {l H J s base m keep outer v i} (res : Resources l s base)
    (built : Cleanup.Transformer l H s base) (k : Free.Owner) (stack : Free.Frames)
    (site : i<k.calls) (later : i≠0)
    (heap : HeapHere (heapEnv l) J 0x418078 keep m (base+968) 32712 56)
    (bank : OrdinalBank outer v m) (stackBase : outer.rsp=base-8)
    (obj : word outer.args 7=base+BitVec.ofNat 64 (objectOffset k))
    (fs : word outer.args 53=0x418078)
    (words : BytesKept s.external m keep) (main : (base,976)∈keep)
    (allocs : J.allocs=Free.remaining (transformerField s.external (base+80)) H.allocs (fieldIndex k i))
    (clear : ∀ r∈keep, NumDisjoint r (base+968-BitVec.ofNat 64 (992+freeScratch),freeScratch)) :
    ∃ w, (k.block i v m stack).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "free" w (k.pushed i v m) (k.frames i stack)) ∧
      Free.Args k i v m w ∧ word w 7=transformerField s.external (base+80) (fieldIndex k i) ∧
      (let d : Call := ⟨w,k.pushed i v m⟩
       Free.callee.pre ⟨d,heapEnv l,J,0x418078,protectedRanges base false keep⟩ d.args d.mem) := by
  let off := objectOffset k+k.offset i
  have bounds := fieldRoom k site
  have address : k.addr i v=base+BitVec.ofNat 64 off := by
    simp only [Free.Owner.addr,Free.object,ite_eq_right later,bank.object,obj,off,BitVec.ofNat_add,BitVec.add_assoc]
  have push : Free.pushSP i v=base-24 := by
    have sp := bank.footer.sp.trans stackBase
    rw [Free.pushSP,ite_eq_right later]; bv_omega
  have width := heap.keepMapped _ main
  have pos := toNat_add_ofNat width.1 (show off<976 by dsimp only [off]; omega)
  have rd : Readable m (k.addr i v) 8 := by
    rw [address]
    apply width.sub <;> rw [pos] <;> dsimp only [off] at * <;> omega
  have room : Free.Room k i v m := ⟨fun zero => (later zero).elim,rd,by
    rw [push,show base-24=base+968-992 by bv_omega]
    exact heap.window.writeAt (k:=992) (n:=8) (by decide) (by decide)⟩
  have value : memLoad (Free.saved i v m) (k.addr i v) 64=transformerField s.external (base+80) (fieldIndex k i) := by
    rw [Free.saved,ite_eq_right later,address,fieldAt k site]
    exact ByteFrame.keptLoad words main bounds.1
  have owned := nextOwned built bounds.2
  change transformerField s.external (base+80) (fieldIndex k i)=0 ∨ ∃ n,
    (transformerField s.external (base+80) (fieldIndex k i),n) ∈ _ at owned
  rw [←allocs,←value] at owned
  obtain ⟨w,go,args⟩ := Free.enter k i site v m stack room
  refine ⟨w,go,args,args.ptr.trans value,?_⟩
  apply ordinalPre res heap site room args (fun h => (later h).elim) push _ bank.df owned clear
  exact (congrArg Prod.fst bank.footer.controls).trans fs

end ProvableZdr.Llama2c.Main.Cleanup.Transformer

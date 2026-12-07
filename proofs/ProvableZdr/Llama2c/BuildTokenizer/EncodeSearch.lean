import ProvableZdr.Llama2c.BuildTokenizer.EncodeLookup
import ProvableZdr.Llama2c.BuildTokenizer.EncodeDummy
import ProvableZdr.Llama2c.Basic.Direction.Frozen
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Calls.Tokenizer Bsearch

/-- The stack words of one inlined comparison call and the separate live ID fields. -/
structure SearchRoom (c : SearchCall) : Prop where
  ret : c.Returnable
  width : word c.args 1=16
  compare : word c.args 8=0x401560
  count : c.view.size=32000
  depth : c.depth=15
  base : c.view.base≠0
  stack : StackRoom c.toCall
  key : Operand c.mem c.view.keyPtr c.key
  keyApart : ∀ r∈c.footprint, separated c.mem c.view.keyPtr c.key r
  wordsApart : ∀ i<32000, ∀ r∈c.footprint, separated c.mem (c.view.cell i) (c.entries i) r
  idsApart : ∀ i<32000, ∀ r∈c.footprint, Apart c.mem (SortTree.cell c.view.base i+8) 4 r.1 r.2

set_option maxRecDepth 8192 in
private theorem searchFn : Img.image.func "bsearch"=some (Img.Fn.bsearch.ir Img.place_bsearch) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.bsearch.fn,Img.place_bsearch⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="bsearch")) rfl

/-- All three inlined searches use the actual release bsearch. The hit ID
    comes from the return store and the direction flag survives its nested comparator calls. -/
theorem search (c : SearchCall) {src} (r : SearchRoom c) (d : Sorted c.mem c.view.base src)
    (words : ∀ i<32000, c.entries i=piece (src i)) :
    ∃ t o, Thread.enterFn Img.image "bsearch" c.args c.mem []=some t ∧
      ExecWithin Img.image (25+15*(7*c.key.length+36)) t o ∧ c.Returns o ∧
      o.values[22]=c.args[22] ∧ KeptBytes c.mem o.store c.footprint ∧ Lookup o.store (word o.values 0) c.key := by
  have data : SearchData c := by
    refine ⟨r.key,?_,r.keyApart,fun i hi => r.wordsApart i (r.count ▸ hi),?_⟩
    · intro i hi
      have lt := r.count ▸ hi
      rw [words i lt,viewCell]
      exact d.entry i lt
    · intro i j le hj
      have lt := r.count ▸ hj
      rw [words i (by omega),words j lt]
      exact d.order i j le lt
  obtain ⟨t,o,ent,run,post⟩ := Bsearch.within c c.args c.mem
    ⟨⟨rfl,rfl⟩,r.ret,r.width,r.compare,by rw [r.count,r.depth]; decide,r.stack,data⟩
  have hit := searchResult post d r.base r.count words r.idsApart
  change ExecWithin Img.image (25+c.depth*(7*c.key.length+36)) t o at run
  rw [r.depth] at run
  have same : t=Bsearch.block 0 Img.Fn.bsearch.b0 c.args c.mem [] := by
    rw [Thread.enterFn_of_func searchFn,Thread.enter_of_func searchFn] at ent
    exact (Option.some.inj ent).symm
  subst t
  let frame : Frame KernelData := .call "bsearch" 0 none
  obtain ⟨n,u,_,steps,back⟩ := run.under rfl [frame]
  have ret : Thread.ret Img.image [frame] o=.next (Bsearch.block 0 Img.Fn.bsearch.b0 o.values o.store []) := by
    rw [Thread.ret_call_of_accepts (by rfl),Thread.enter_of_func searchFn]; rfl
  have path : StepsLe Img.image (n+1) (Bsearch.block 0 Img.Fn.bsearch.b0 c.args c.mem [frame])
      (Bsearch.block 0 Img.Fn.bsearch.b0 o.values o.store []) :=
    ⟨_,Nat.le_refl _,steps.trans (.succ (back.trans ret) (.zero _))⟩
  exact ⟨_,o,ent,run,post.1,Basic.Direction.steps Basic.Direction.frozen searchFn (b:=0) rfl path,post.2.2,hit⟩

/-- A dummy-prefix miss contradicts record 29871 in the frozen tokenizer. -/
theorem dummyHit {m value} (h : Lookup m value [32]) : value≠0 ∧ Readable m (value+8) 4 ∧
    ∃ i<32000, [32]=piece i ∧ memLoad m (value+8) 32=BitVec.ofNat 32 i := by
  rcases h with ⟨_,absent⟩|hit
  · exact (absent 29871 (by decide) dummyPiece.symm).elim
  · exact hit

/-- BOS followed by a real piece cannot be a successful merge-key lookup. -/
theorem bosMiss {m value next} (hi : next<32000) (h : Lookup m value (piece 1++piece next)) : value=0 := by
  rcases h with ⟨zero,_⟩|⟨_,_,i,bound,match_,_⟩
  · exact zero
  · exact (noMergeBos bound hi match_.symm).elim

end ProvableZdr.Llama2c.BuildTokenizer.Encode

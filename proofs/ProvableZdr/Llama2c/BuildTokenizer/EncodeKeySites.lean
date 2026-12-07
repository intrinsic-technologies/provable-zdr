import ProvableZdr.Llama2c.BuildTokenizer.EncodeSort
import ProvableZdr.Llama2c.BuildTokenizer.EncodeSearch
import ProvableZdr.Llama2c.Img.Evals102
import ProvableZdr.Llama2c.Img.Evals105

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Img.Fn.encode

inductive SearchSite where | merge | dummy | codepoint

def SearchSite.label : SearchSite → Nat | .merge => 9 | .dummy => 23 | .codepoint => 28
noncomputable def SearchSite.body : SearchSite → Placement → Body KernelData | .merge => b9 | .dummy => b23 | .codepoint => b28
noncomputable def SearchSite.after : SearchSite → Placement → Body KernelData | .merge => b10 | .dummy => b24 | .codepoint => b29
def SearchSite.guard : SearchSite → BitVec 64 | .merge => 0x404750 | .dummy => 0x404856 | .codepoint => 0x4048ab
def SearchSite.key (a : SearchSite) (v : Regs) : BitVec 64 := match a with | .dummy => 0x4130c5 | _ => word v 12

def SearchSite.prepared (a : SearchSite) (v : Regs) (m : KernelData) :=
  match a with
  | .dummy => memStore (memStore m (word v 4+24) (0:BitVec 64)) (word v 4+16) (a.key v)
  | _ => memStore (memStore m (word v 4+16) (a.key v)) (word v 4+24) (0:BitVec 64)

def SearchSite.child (a : SearchSite) (v w : Regs) (m : KernelData) : Call :=
  ⟨w,memStore (a.prepared v m) (word v 4-8) a.guard⟩

structure SearchSlot (v : Regs) (m : KernelData) : Prop where
  base : Readable m (word v 13+16) 8
  count : Readable m (word v 13+24) 4
  key : Writable Img.image.code m (word v 4+16) 8
  padding : Writable Img.image.code m (word v 4+24) 8
  guard : Writable Img.image.code m (word v 4-8) 8

structure SearchArgs (v w : Regs) (m : KernelData) : Prop where
  key : word w 7=word v 4+16
  base : word w 6=memLoad m (word v 13+16) 64
  count : word w 2=(memLoad m (word v 13+24) 32).signExtend 64
  width : word w 1=16
  comparator : word w 8=0x401560
  sp : word w 4=word v 4-8
  kept : RegistersKeptBut [1,2,4,6,7,8] v w

/-- Each site builds the sixteen-byte key and pushes its own return word. The dummy
    key names the ROM space and the code-point and merge keys name R12. -/
theorem enterSearch (a : SearchSite) (v : Regs) (m : KernelData) (s : Frames) (room : SearchSlot v m) :
    ∃ w, (block a.label a.body v m s).blockStep Img.image=.ofOption
      (Thread.enterFn Img.image "bsearch" w (a.child v w m).mem
        (.call "encode" (a.label+1) (some ⟨64,a.guard⟩)::s)) ∧ SearchArgs v w m := by
  obtain ⟨base,count,key,pad,guard⟩ := room
  unfold word at base count key pad guard
  have p9 : Img.place_encode.pc code 53=0x404750 := by decide +kernel
  have p23 : Img.place_encode.pc code 122=0x404856 := by decide +kernel
  have p28 : Img.place_encode.pc code 141=0x4048ab := by decide +kernel
  cases a <;> simp only [SearchSite.label,SearchSite.body,Thread.blockStep_enter encodeFn,b9_eval,b23_eval,b28_eval]
  all_goals
    simp only [writable_memStore_iff,base,count,key,pad,guard,↓reduceIte,Thread.transfer_call_fn,p9,p23,p28]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩⟩

def SearchSite.writes (a : SearchSite) (v : Regs) : List Range :=
  let pair := match a with
    | .dummy => [(word v 4+24,8),(word v 4+16,8)]
    | _ => [(word v 4+16,8),(word v 4+24,8)]
  pair++[(word v 4-8,8)]

theorem SearchSite.frame (a : SearchSite) (v w : Regs) (m : KernelData) :
    KeptBytes m (a.child v w m).mem (a.writes v) := by
  cases a
  case dummy =>
    exact ((KeptBytes.store m (word v 4+24) (0:BitVec 64)).trans
      (KeptBytes.store _ (word v 4+16) (0x4130c5:BitVec 64))).trans (KeptBytes.store _ _ _)
  all_goals exact ((KeptBytes.store m (word v 4+16) (word v 12)).trans
      (KeptBytes.store _ (word v 4+24) (0:BitVec 64))).trans (KeptBytes.store _ _ _)

/-- The key pointer and return word read back from the actual pushed store. -/
theorem SearchSite.saved {v w m} (a : SearchSite) (r : SearchSlot v m) (args : SearchArgs v w m)
    (split : Apart m (word v 4+16) 8 (word v 4+24) 8)
    (away : Apart m (word v 4+16) 8 (word v 4-8) 8) :
    let c := a.child v w m
    c.ret=a.guard ∧ memLoad c.mem (word w 7) 64=a.key v := by
  have prep : KeptBytes m (a.prepared v m) (match a with
      | .dummy => [(word v 4+24,8),(word v 4+16,8)] | _ => [(word v 4+16,8),(word v 4+24,8)]) := by
    cases a
    case dummy => exact (KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _)
    all_goals exact (KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _)
  change memLoad _ (word w 4) 64=_ ∧ _
  rw [args.sp,args.key]
  refine ⟨memLoad_memStore_kernel Img.image.code (a.prepared v m) _ (by decide) (by decide) _ (prep.writable r.guard),?_⟩
  have push := KeptBytes.store (a.prepared v m) (word v 4-8) a.guard
  refine (push.load (n:=64) r.key.1 (fun x hx => (List.mem_singleton.mp hx) ▸ Apart.of_space' prep.space away)).trans ?_
  cases a
  · refine ((KeptBytes.store _ (word v 4+24) (0:BitVec 64)).load (n:=64) r.key.1
      (fun x hx => (List.mem_singleton.mp hx) ▸ Apart.of_space' (KeptBytes.store m (word v 4+16) (word v 12)).space split)).trans ?_
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ r.key
  · exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ ((KeptBytes.store m (word v 4+24) (0:BitVec 64)).writable r.key)
  · refine ((KeptBytes.store _ (word v 4+24) (0:BitVec 64)).load (n:=64) r.key.1
      (fun x hx => (List.mem_singleton.mp hx) ▸ Apart.of_space' (KeptBytes.store m (word v 4+16) (word v 12)).space split)).trans ?_
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ r.key


/-- The search entry stores preserve both the comparison strings and the
    integer ID fields of the resident sorted index. -/
theorem Sorted.kept {m k dst src W} (d : Sorted m dst src) (fr : KeptBytes m k W)
    (elems : ∀ i<32000, ∀ r∈W, Bsearch.separated m (SortTree.cell dst i) (Calls.Tokenizer.piece (src i)) r)
    (ids : ∀ i<32000, ∀ r∈W, Apart m (SortTree.cell dst i+8) 4 r.1 r.2) : Sorted k dst src := by
  refine ⟨fr.readable d.read,fun i hi => (d.entry i hi).kept fr (elems i hi),?_,d.inside,d.covers,d.order⟩
  intro i hi
  exact (fr.load (d.idRead hi).1 (ids i hi)).trans (d.id i hi)

def SearchSite.activation (a : SearchSite) (v w : Regs) (m : KernelData) (key : List UInt8) (src : Nat → Nat) :
    Bsearch.SearchCall := ⟨a.child v w m,key,Calls.Tokenizer.piece ∘ src,15⟩

structure SearchStack (c : Bsearch.SearchCall) : Prop where
  stack : Bsearch.StackRoom c.toCall
  key : ∀ r∈c.footprint, Bsearch.separated c.mem c.view.keyPtr c.key r
  words : ∀ i<32000, ∀ r∈c.footprint, Bsearch.separated c.mem (c.view.cell i) (c.entries i) r
  ids : ∀ i<32000, ∀ r∈c.footprint, Apart c.mem (SortTree.cell c.view.base i+8) 4 r.1 r.2

abbrev sortedBase (v : Regs) (m : KernelData) := memLoad m (word v 13+16) 64

structure SearchMemory (a : SearchSite) (v : Regs) (m : KernelData) (key : List UInt8) (src : Nat → Nat) : Prop where
  slots : SearchSlot v m
  table : Sorted m (sortedBase v m) src
  base : sortedBase v m≠0
  count : memLoad m (word v 13+24) 32=32000
  keyRead : Readable m (word v 4+16) 8
  split : Apart m (word v 4+16) 8 (word v 4+24) 8
  away : Apart m (word v 4+16) 8 (word v 4-8) 8
  string : CString m (a.key v) key
  keyAway : ∀ r∈a.writes v, Apart m (a.key v) (key.length+1) r.1 r.2
  elements : ∀ i<32000, ∀ r∈a.writes v,
    Bsearch.separated m (SortTree.cell (sortedBase v m) i) (Calls.Tokenizer.piece (src i)) r
  ids : ∀ i<32000, ∀ r∈a.writes v, Apart m (SortTree.cell (sortedBase v m) i+8) 4 r.1 r.2
  callee : ∀ w, SearchArgs v w m → SearchStack (a.activation v w m key src)

/-- The actual inline comparison, from the encode site to its specific
    continuation with the original stack and the bytes in the return store. -/
theorem searchSite (a : SearchSite) (v : Regs) (m : KernelData) (s : Frames) {key src} (r : SearchMemory a v m key src) :
    ∃ w, ∃ o : CFG.Output Value KernelData Reg.count, let c := a.activation v w m key src
      StepsLe Img.image (10+(25+15*(7*key.length+36)+1)) (block a.label a.body v m s)
        (block (a.label+1) a.after o.values o.store s) ∧ SearchArgs v w m ∧ c.Returns o ∧
      o.values[22]=v[22] ∧ KeptBytes m o.store (a.writes v++c.footprint) ∧ Lookup o.store (word o.values 0) key := by
  obtain ⟨w,site,args⟩ := enterSearch a v m s r.slots
  let c := a.activation v w m key src
  have fr := a.frame v w m
  have ⟨tag,ptr⟩ := a.saved r.slots args r.split r.away
  have stack := r.callee w args
  have ce : c.view.base=sortedBase v m := args.base
  have n : c.view.size=32000 := by
    change (word w 2).toNat=_
    rw [args.count,r.count]; decide
  have op : Bsearch.Operand c.mem c.view.keyPtr key := by
    refine ⟨?_,?_⟩
    · change Readable (a.child v w m).mem (word w 7) 8
      rw [args.key]; exact fr.readable r.keyRead
    change CString (a.child v w m).mem (memLoad (a.child v w m).mem (word w 7) 64) key
    rw [ptr]
    exact Trinkle.unchangedString r.string fr r.keyAway
  have ret : c.Returnable := by
    refine ⟨?_,?_⟩
    · simpa [StackWords.slot] using stack.stack.read 0
    change (a.child v w m).ret.toNat<_
    rw [tag]; cases a <;> decide
  have ready : SearchRoom c := ⟨ret,args.width,args.comparator,n,rfl,ce ▸ r.base,stack.stack,op,stack.key,stack.words,stack.ids⟩
  have sorted : Sorted c.mem c.view.base src := ce ▸ r.table.kept fr r.elements r.ids
  obtain ⟨t,o,enter,run,abi,df,kept,hit⟩ := search c ready sorted (fun _ _ => rfl)
  let stack' : Frames := .call "encode" (a.label+1) (some ⟨64,a.guard⟩)::s
  have enter' : Thread.enterFn Img.image "bsearch" w c.mem stack'=some (t.withStack stack') := by
    change Thread.enterFn Img.image "bsearch" w c.mem []=some t at enter
    rw [Thread.enterFn_stack (stack:=[]) stack',enter]; rfl
  change _=Thread.Outcome.ofOption (Thread.enterFn Img.image "bsearch" w c.mem stack') at site
  rw [enter'] at site
  have first := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn site (by cases a <;> decide : max 1 (counts a.label).length≤10)
  obtain ⟨n,u,cap,path,last⟩ := run.under (Thread.enterFn_stack_eq enter) stack'
  have guard := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩:Value)) tag)
  have back : Thread.ret Img.image stack' o=.next (block (a.label+1) a.after o.values o.store s) := by
    unfold stack'
    rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func encodeFn]
    cases a <;> rfl
  have tail : StepsLe Img.image (25+15*(7*key.length+36)+1) (t.withStack stack') (block (a.label+1) a.after o.values o.store s) :=
    ⟨n+1,by change n≤25+15*(7*key.length+36) at cap; omega,path.trans (.succ (last.trans back) (.zero _))⟩
  exact ⟨w,o,first.trans tail,args,abi,df.trans (args.kept.get 22 (by decide) (by decide)),fr.trans kept,hit⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode

import ProvableZdr.Llama2c.Musl.Fn.QsortSplitStep
import ProvableZdr.Llama2c.Musl.Fn.QsortDrop
import ProvableZdr.Llama2c.Musl.Fn.QsortReturn

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def extractionCost (L : Nat) := 106918+1848*L

theorem extractLoop {c keys L src m u earlier mask v} (s : List (Frame KernelData)) (stk : Stack c)
    (st : ArrayState c keys L m src) (bound : u.endIdx≤32000) (sh : Shape u earlier mask)
    (reg : Extract (header c) u mask v) (df : v[22].get 1=0) (ord : ExtractOrder (keys ∘ src) u earlier) :
    ∃ w out f, StepsLe image ((u.endIdx-1)*extractionCost L) (extractSite u earlier v m s)
      (block 34 Fn.__qsort_r.b34 w out s) ∧ ArrayState c keys L out f ∧ word w 4=(header c).sp ∧
      w[22]=v[22] ∧ savedControls w=savedControls v ∧
      ∀ i j, i≤j → j<32000 → keys (f i)≤keys (f j) := by
  by_cases leaf : u.rank≤1
  · cases earlier with
    | nil =>
      simp only [extractSite,leaf,↓reduceIte]
      exact ⟨v,m,src,(StepsLe.refl _ _).mono (Nat.zero_le _),st,reg.sp,rfl,rfl,singletonSorted sh leaf ord⟩
    | cons prev rest =>
      obtain ⟨next,x,shape,end_,step,lx,dx,cx⟩ := extractDrop s reg sh leaf
      obtain ⟨w,out,f,tail,state,sp,dw,cw,sorted⟩ := extractLoop s stk st (by omega) shape lx (dx ▸ df) (dropOrder sh ord (by omega))
      simp only [extractSite,leaf,List.cons_ne_nil,↓reduceIte]
      have eq : u.endIdx-1=(prev.endIdx-1)+1 := by have := prev.root_inside; omega
      refine ⟨w,out,f,(step.trans tail).mono ?_,state,sp,dw.trans dx,cw.trans cx,sorted⟩
      rw [eq,Nat.add_mul,Nat.one_mul]; unfold extractionCost; omega
  · obtain ⟨x,mid,g,step,end_,shape,state,lx,dx,cx,changed⟩ := splitStep s stk st bound sh reg (by omega) df ord
    obtain ⟨w,out,f,tail,after,sp,dw,cw,sorted⟩ := extractLoop s stk state (by omega) shape lx (dx ▸ df) changed
    simp only [extractSite,leaf,↓reduceIte]
    have eq : u.endIdx-1=(u.right.endIdx-1)+1 := by have := u.right.root_inside; omega
    refine ⟨w,out,f,(step.trans tail).mono ?_,after,sp,dw.trans dx,cw.trans cx,sorted⟩
    rw [eq,Nat.add_mul,Nat.one_mul]; unfold extractionCost; omega
termination_by u.endIdx

structure Release extends Call where
  keys : Nat → List UInt8
  maxLength : Nat

/-- The caller observes the untouched bytes outside the array and stack
scratch, a bijective permutation of complete records and the lexical order required by bsearch. -/
structure Records (c : Release) (out : KernelData) (src : Nat → Nat) : Prop where
  frame : KeptBytes c.mem out (sortWrites c.toCall)
  vocab : Vocab c.toCall out (c.keys ∘ src) c.maxLength
  copies : Copies c.toCall c.mem out src
  inside : ∀ i < 32000, src i<32000
  inverse : ∃ inv : Nat → Nat, ∀ i, inv (src i)=i ∧ src (inv i)=i
  sorted : ∀ i j, i≤j → j<32000 → c.keys (src i)≤c.keys (src j)

def sortSpec : FnSpec KernelData where
  Ctx := Release
  pre c v m := c.Holds v m ∧ Args c.toCall ∧ Stack c.toCall ∧ Vocab c.toCall c.mem c.keys c.maxLength ∧
    c.ret.toNat<Memory.userLimit ∧ c.args[22].get 1=0
  post c o := c.Returns o ∧ o.values[22]=c.args[22] ∧ ∃ src, Records c o.store src

def sortBound (c : Release) := 203+31999*buildCost c.maxLength+(repairBound c.maxLength+5)+7+
  31999*extractionCost c.maxLength+8

/-- Entry-to-return execution of __qsort_r for the 32,000 16-byte token
records, including all four trinkle call sites and all outer loop backedges. -/
theorem within : SatisfiesWithin image "__qsort_r" sortSpec sortBound := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,args,stk,vocab,low,df⟩
  obtain ⟨start,u,earlier,mask,v,m,src,entry,build,end_,shape,state,live,dv,cv,order⟩ := toExtraction c.toCall stk args vocab df
  obtain ⟨x,gate,lx,dx,cx⟩ := extractPrepare [] live.extract shape
  obtain ⟨w,out,f,rest,after,sp,dw,cw,sorted⟩ := extractLoop [] stk state (Nat.le_of_eq end_) shape lx ((dx.trans dv) ▸ df)
    ⟨order,fun _ _ _ hi high => False.elim (by omega)⟩
  obtain ⟨o,finish,ret,direction,store⟩ := epilogue c.toCall sp (cw.trans (cx.trans cv)) after.locals.fixed low
  rw [end_] at rest
  refine ⟨start,o,entry,(((build.trans gate).trans rest).exec finish).mono (Nat.le_refl _),ret,
    direction.trans (dw.trans (dx.trans dv)),f,?_⟩
  rw [store]
  exact ⟨after.frame,after.vocab,after.copies,after.inside,after.inverse,sorted⟩

end ProvableZdr.Llama2c.Qsort

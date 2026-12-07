import ProvableZdr.Llama2c.Musl.Fn.TrinkleGates
import ProvableZdr.Llama2c.Musl.Fn.SiftCompare

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

inductive Site where
  | stepson | right | left

namespace Site

def src : Site → Nat | .stepson => 5 | .right => 9 | .left => 11
noncomputable def srcBody : Site → Placement → Body KernelData
  | .stepson => Fn.trinkle.b5 | .right => Fn.trinkle.b9 | .left => Fn.trinkle.b11
noncomputable def dstBody : Site → Placement → Body KernelData
  | .stepson => Fn.trinkle.b6 | .right => Fn.trinkle.b10 | .left => Fn.trinkle.b12
def pc : Site → BitVec 64 | .stepson => 0x4104da | .right => 0x41051e | .left => 0x410538

def localWord (v : Regs) (m : KernelData) (off : BitVec 64) := memLoad m (word v 4+off) 64
def offset (v : Regs) := ((word v 12).setWidth 32).signExtend 64 <<< 3
def sizeAddr (v : Regs) (m : KernelData) := localWord v m 32+offset v
def childSizeAddr (v : Regs) (m : KernelData) := localWord v m 32+localWord v m 40-16
def stepsonReg (v : Regs) (m : KernelData) : Site → BitVec 64
  | .stepson => word v 13-memLoad m (sizeAddr v m) 64
  | _ => word v 3
def leftReg (v : Regs) (m : KernelData) : Site → BitVec 64
  | .right => word v 13+(localWord v m 64-memLoad m (childSizeAddr v m) 64)
  | _ => word v 14
def args (v : Regs) (m : KernelData) : Site → BitVec 64 × BitVec 64
  | .stepson => (stepsonReg v m .stepson,localWord v m 48)
  | .right => (word v 13+localWord v m 64,word v 3)
  | .left => (word v 14,word v 3)
def spill (v : Regs) (m : KernelData) : Site → KernelData
  | .stepson => memStore m (word v 4+40) (offset v)
  | _ => m
def memory (v : Regs) (m : KernelData) (site : Site) := memStore (spill v m site) (word v 4-8) site.pc
def writes (v : Regs) : Site → List Range
  | .stepson => [(word v 4+40,8),(word v 4-8,8)]
  | _ => [(word v 4-8,8)]

theorem kept (v : Regs) (m : KernelData) (site : Site) : KeptBytes m (memory v m site) (writes v site) := by
  cases site
  · exact (KeptBytes.store m (word v 4+40) (offset v)).trans (KeptBytes.store ..)
  all_goals exact KeptBytes.store ..

def access (v : Regs) (m : KernelData) : Site → Prop
  | .stepson => Readable m (word v 4+32) 8 ∧ Readable m (word v 4+48) 8 ∧
    Readable m (sizeAddr v m) 8 ∧ Writable code m (word v 4+40) 8
  | .right => Readable m (word v 4+32) 8 ∧ Readable m (word v 4+40) 8 ∧
    Readable m (word v 4+64) 8 ∧ Readable m (childSizeAddr v m) 8
  | .left => True

end Site

structure CompareRegs (site : Site) (v : Regs) (m : KernelData) (w : Regs) : Prop where
  stepson : word w 3=Site.stepsonReg v m site
  count : word w 5=word v 5
  rank : word w 12=word v 12
  head : word w 13=word v 13
  left : word w 14=Site.leftReg v m site
  low : word w 15=word v 15
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

private theorem getLastPush {n i : Nat} (xs : Vector Value n) (x : Value) (hi : i < n+1) (last : i=n) :
    (xs.push x)[i]'hi = x := by subst i; exact Vector.getElem_push_last

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem enterCompare (site : Site) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (target : Site.localWord v m 16=0x40c08c) (rdCmp : Readable m (word v 4+16) 8)
    (rdCtx : Readable m (word v 4+24) 8) (rd : Site.access v m site) (push : Writable code m (word v 4-8) 8) :
    ∃ u, (block site.src site.srcBody v m s).blockStep image = .ofOption
      (Thread.enterFn image "wrapper_cmp" u (Site.memory v m site) (.call "trinkle" (site.src+1) (some ⟨64,site.pc⟩)::s)) ∧
      word u 7 = (Site.args v m site).1 ∧ word u 6 = (Site.args v m site).2 ∧
      word u 2 = Site.localWord v m 24 ∧ word u 4 = word v 4-8 ∧ CompareRegs site v m u := by
  have low : (Site.localWord v m 16).toNat < Memory.userLimit := by rw [target]; decide
  unfold Site.localWord word at low target
  unfold word at rdCmp rdCtx push
  cases site <;> simp only [Site.src,Site.srcBody,Site.access] at rd ⊢
  all_goals rw [Thread.blockStep_enter lookup]
  case' stepson =>
    rw [Fn.trinkle.b5_eval]
    obtain ⟨lp,root,size,wr⟩ := rd
    unfold Site.sizeAddr Site.localWord Site.offset word at size
    dsimp only
    unfold word at lp root wr
    have written : Writable image.code
        (memStore m (v[4].get 64+40) (((v[12].get 64).setWidth 32).signExtend 64 <<< 3)) (v[4].get 64-8) 8 :=
      (writable_memStore_iff ..).mpr push
    have allowed := And.intro written low
    simp only [image_code] at allowed
    simp only [image_code,lp,rdCtx,root,size,rdCmp,wr,allowed,↓reduceIte]
    simp only [target]
  case' right =>
    rw [Fn.trinkle.b9_eval]
    obtain ⟨lp,off,stride,size⟩ := rd
    unfold Site.childSizeAddr Site.localWord word at size
    unfold word at lp off stride
    have allowed := And.intro push low
    simp only [image_code,lp,off,stride,size,rdCtx,rdCmp,allowed,↓reduceIte]
    simp only [target]
  case' left =>
    rw [Fn.trinkle.b11_eval]
    have allowed := And.intro push low
    simp only [image_code,rdCtx,rdCmp,allowed,↓reduceIte]
    simp only [target]
  all_goals
    change ∃ u, Thread.transfer _ _ _ _ (.call _ _) = _ ∧ _
    refine ⟨?_,?called,?_⟩
    case called =>
      erw [Thread.transfer_call_fn]
      have last {n : Nat} (q : Vector Value n) (x : Value) : (q.push x)[Fin.last n] = x := Vector.getElem_push_eq
      simp only [Option.map_some,last]
      rfl
    refine ⟨?_,?_,?_,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals
      simp (disch := decide) only [word,savedControls,Values.getElem_select,Fin.getElem_fin,
        Vector.getElem_push_lt,getLastPush,Site.args,Site.leftReg,Site.stepsonReg,Site.sizeAddr,Site.childSizeAddr,
        Site.localWord,Site.offset] <;> rfl

/-- All three trinkle call sites return the signed order of the actual strings
through the registered wrapper, preserving DF and every live saved register. -/
theorem compare (site : Site) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (xs ys : List UInt8)
    (target : Site.localWord v m 16=0x40c08c) (cmp : Readable m (word v 4+16) 8) (ctx : Readable m (word v 4+24) 8)
    (thunk : Site.localWord v m 24=0x401560) (rd : Site.access v m site)
    (sr : Readable m (word v 4-8) 8) (sw : Writable code m (word v 4-8) 8)
    (left : Bsearch.Operand m (Site.args v m site).1 xs) (right : Bsearch.Operand m (Site.args v m site).2 ys)
    (apartL : ∀ r ∈ Site.writes v site, Bsearch.separated m (Site.args v m site).1 xs r)
    (apartR : ∀ r ∈ Site.writes v site, Bsearch.separated m (Site.args v m site).2 ys r) :
    ∃ w, StepsLe image (7*(TokenOrder.comparison xs ys).1+31) (block site.src site.srcBody v m s)
      (block (site.src+1) site.dstBody w (Site.memory v m site) s) ∧ word w 4=word v 4 ∧ CompareRegs site v m w ∧
      (((word w 0).setWidth 32).toInt < 0 ↔ List.Lex (· < ·) xs ys) ∧ ((word w 0).setWidth 32=0 ↔ xs=ys) := by
  obtain ⟨u,call_,a,b,arg,sp,k⟩ := enterCompare site v m s target cmp ctx rd sw
  let c : TokenOrder.Context := ⟨⟨u,Site.memory v m site⟩,xs,ys⟩
  have write : Writable code (Site.spill v m site) (word v 4-8) 8 := by
    cases site
    · exact (writable_memStore_iff ..).mpr sw
    all_goals exact sw
  have pc : c.ret = site.pc := by
    change memLoad (Site.memory v m site) (word u 4) 64 = _
    rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ write
  have l := left.kept (Site.kept v m site) apartL
  have r := right.kept (Site.kept v m site) apartR
  have ok : Sift.wrapperOrder.pre c u (Site.memory v m site) := by
    refine ⟨⟨⟨rfl,rfl⟩,⟨?_,?_⟩,?_⟩,arg.trans thunk⟩
    · change Readable _ (word u 4) 8; rw [sp]; exact (Site.kept v m site).readable sr
    · change c.ret.toNat < _; rw [pc]; cases site <;> decide
    · rw [a,b]; exact ⟨l.ptr,r.ptr,l.str,r.str⟩
  obtain ⟨o,⟨⟨ret,mem,lt,eq⟩,df⟩,resume⟩ := StepsLe.call Sift.wrapper_order_within lookup call_ ok
  have accepted : Frame.accepts (some ⟨64,site.pc⟩) o.tag = true := by rw [ret.1,pc]; cases site <;> rfl
  have ent : Thread.enter image "trinkle" (site.src+1) o.values o.store s =
      some (block (site.src+1) site.dstBody o.values o.store s) := by
    cases site <;> simp [Thread.enter_of_func lookup,Fn.trinkle.ir,Site.src,Site.dstBody]
  have run := resume _ accepted ent
  rw [mem] at run
  obtain ⟨_,endSP,bs,bp,r12,r13,r14,r15,ctrl⟩ := ret
  change word o.values 4=word u 4+8 at endSP
  rw [sp,BitVec.sub_add_cancel] at endSP
  refine ⟨o.values,run.mono ?_,endSP,⟨bs.trans k.stepson,bp.trans k.count,r12.trans k.rank,
    r13.trans k.head,r14.trans k.left,r15.trans k.low,df.trans k.df,ctrl.trans k.controls⟩,lt,eq⟩
  have n : max 1 (Fn.trinkle.counts site.src).length ≤ 11 := by cases site <;> decide +kernel
  change max 1 (Fn.trinkle.counts site.src).length + (7*(TokenOrder.comparison xs ys).1+19+1) ≤ _
  omega

end ProvableZdr.Llama2c.Trinkle

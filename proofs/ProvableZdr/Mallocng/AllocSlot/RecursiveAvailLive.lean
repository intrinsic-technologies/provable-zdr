import ProvableZdr.Mallocng.AllocSlot.RecursiveAvailFrame

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call AllInjective NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot)

structure ParentSpillsLive (c : Call) (m z : KernelData) (v : Regs) (H : HeapState) (a : BitVec 64) : Prop where
  inj : AllInjective z
  saved : SavedWords c z
  bytes : BytesKept m z H.allocs
  pairR : Readable z (word v 4) 16
  pair : memLoad z (word v 4) 128=pairOf a
  clsR : Readable z (word v 4+16) 4
  clsW : Writable image.code z (word v 4+16) 4
  cls : memLoad z (word v 4+16) 32=(word v 7).setWidth 32
  cntR : Readable z (word v 4+24) 8
  cnt : memLoad z (word v 4+24) 64=word v 2
  zero : memLoad z a 128=0

/-- The outer activation can read its staged meta, parent class and child count
after the recursive available-head return. Its saved words, meta links and user bytes also survive. -/
theorem recursiveAvail_live {E H m p a} (c : Call) (v u : Regs) (inv : HeapInv E m H) (inj : AllInjective m)
    (hp : p∈H.metas) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs)
    (site : RecursiveSite H m (word v 4)) (regs : RecursiveCallRegs v u)
    (stk : SlotStack c H) (sp : word v 4=c.rsp-88) (saved : SavedWords c m)
    (pair : memLoad m (word v 4) 128=pairOf a) (zero : memLoad m a 128=0) :
    ParentSpillsLive c m (availOutput ⟨u,nestedCallMem v m⟩ p) v H a := by
  let cc : Call := ⟨u,nestedCallMem v m⟩
  let z := availOutput cc p
  have top : cc.rsp=word v 4-8 := regs.rsp
  have k := recursiveCall_kept v m
  have j : AllInjective cc.mem := inj.of_space k.space
  have after := availOutput_kept cc p
  have full := k.trans after
  have ⟨b,x,y⟩ := site.window.words
  have floor := site.window.floor
  have lower : Within (word v 4,16) (word v 4-8,40) := by constructor <;> dsimp only <;> omega
  have inside := lower.trans site.inside
  have pairR := site.rd.sub inside.1 inside.2
  have cl := site.access (show (word v 4+16,4)∈recursiveWrites v by simp [recursiveWrites])
  have ct := site.access (show (word v 4+24,8)∈recursiveWrites v by simp [recursiveWrites])
  have pw := site.access (show (word v 4-8,8)∈recursiveWrites v by simp [recursiveWrites])
  obtain ⟨rcnt,rclass,_⟩ := recursiveCall_words v m inj site.window ct.2 cl.2 pw.2
  obtain ⟨_,_,beforeUsers,beforeSaved,beforePair⟩ := recursiveCall_frame c v inv inj site.window sp stk.depth saved pairR
    (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ site.inside site.ctx)
    (fun r hr => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ site.inside (site.regions r hr))
    (fun f hf => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ site.inside (site.statics f hf))
  obtain ⟨r,hr,_,mask⟩ := (Malloc.availableWrite inv.1 hp).region
  have localRead {q : BitVec 64} {n : Nat} (r : Readable m q (n/8)) (hi : (word v 4).toNat≤q.toNat)
      (inWindow : Within (q,n/8) (recursiveWindow (word v 4))) : memLoad z q n=memLoad cc.mem q n :=
    availOutput_local inv.1 hp site top j (k.readable r) hi
      (NumDisjoint.within inWindow mask (site.regions _ hr).symm)
  have cAt := (site.window.site (show (word v 4+16,4)∈recursiveWrites v by simp [recursiveWrites])).trans site.inside
  have nAt := (site.window.site (show (word v 4+24,8)∈recursiveWrites v by simp [recursiveWrites])).trans site.inside
  have remain : SavedWords c z := by
    refine ⟨fun i => full.readable (saved.rd i),fun i => ?_⟩
    have depth := stk.depth
    have rsp : (word v 4).toNat=c.rsp.toNat-88 := sp ▸ ProvableZdr.Llama2c.rsp_sub_toNat depth
    have pre : (slot c i).toNat=c.rsp.toNat-8*i.val := ProvableZdr.Llama2c.rsp_sub_toNat (by have := i.isLt;omega)
    have start : (word v 4).toNat≤(slot c i).toNat := by have := i.isLt;omega
    exact (availOutput_local inv.1 hp site top j (beforeSaved.rd i) start
      (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ mask (stk.regions _ hr i).symm)).trans (beforeSaved.val i)
  have beforeZero : memLoad cc.mem a 128=0 := by
    have ⟨A,ha,i,hi,e,_⟩ := issued
    obtain ⟨mr,hm,_,field,_⟩ := inv.1.layout.slot_region (show AreaSlot H a from ⟨A,ha,i,hi,e⟩)
    have links : Within (a,16) (a,metaBytes) := ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩
    have site' := links.trans field
    refine (k.load_disj inj (Nat.le_trans site'.2 (inv.1.regionsLow _ hm)) ?_).trans zero
    intro w hw
    have wi := (site.window.site hw).trans site.inside
    exact ⟨Nat.le_trans wi.2 site.rd.1,NumDisjoint.within site' wi (site.regions _ hm)⟩
  have users := availOutput_users inv.1 hp site top j
  exact ⟨j.of_space after.space,remain,fun x hx i hi => (users x hx i hi).trans (beforeUsers x hx i hi),
    full.readable pairR,(localRead (n:=128) pairR (Nat.le_refl _) inside).trans (beforePair.trans pair),
    full.readable cl.1,full.writable cl.2,(localRead (q:=word v 4+16) (n:=32) cl.1 (by omega) cAt).trans rclass,
    full.readable ct.1,(localRead (q:=word v 4+24) (n:=64) ct.1 (by omega) nAt).trans rcnt,
    (availOutput_meta inv.1 hp issued fresh site top j).trans beforeZero⟩

end ProvableZdr.Mallocng.AllocSlot

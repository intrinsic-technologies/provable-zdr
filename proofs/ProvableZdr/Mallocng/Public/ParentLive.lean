import ProvableZdr.Mallocng.Public.RingLocals
import ProvableZdr.Mallocng.AllocSlot.RecursiveAvailLive

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call AllInjective NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot save_kept)
open AllocSlot hiding blk

theorem parent_reuse_live {E H m z a} (c : Call) (v u : Regs) (inv : HeapInv E m H) (inj : AllInjective m)
    (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs)
    (site : RecursiveSite H m (word v 4)) (regs : RecursiveCallRegs v u)
    (stk : SlotStack c H) (sp : word v 4=c.rsp-88) (saved : SavedWords c m)
    (edits : HeapStores H (AllocSlot.saved ⟨u,nestedCallMem v m⟩) z)
    (stackCtx : ∀ i : Fin 7, NumDisjoint (slot c i,8) (ctxAddr,ctxSize))
    (pair : memLoad m (word v 4) 128=pairOf a) (zero : memLoad m a 128=0) :
    ParentSpillsLive c m z v H a := by
  let cc : Call := ⟨u,nestedCallMem v m⟩
  have top : cc.rsp=word v 4-8 := regs.rsp
  have k := recursiveCall_kept v m
  have j : AllInjective cc.mem := inj.of_space k.space
  have bodyWrites := edits
  obtain ⟨W,body,_⟩ := bodyWrites
  have after := (save_kept cc (spills cc) cc.mem).trans body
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
  have localRead {q : BitVec 64} {n : Nat} (r : Readable m q (n/8)) (hi : (word v 4).toNat≤q.toNat)
      (inWindow : Within (q,n/8) (recursiveWindow (word v 4))) : memLoad z q n=memLoad cc.mem q n :=
    edits.upperWord inv.1 site top j (k.readable r) hi
      (NumDisjoint.within inWindow ⟨Nat.le_refl _,Nat.le_refl _⟩ site.ctx.symm)
      (fun r' hr' => NumDisjoint.within inWindow ⟨Nat.le_refl _,Nat.le_refl _⟩ (site.regions r' hr').symm)
  have cAt := (site.window.site (show (word v 4+16,4)∈recursiveWrites v by simp [recursiveWrites])).trans site.inside
  have nAt := (site.window.site (show (word v 4+24,8)∈recursiveWrites v by simp [recursiveWrites])).trans site.inside
  have remain : SavedWords c z := by
    refine ⟨fun i => full.readable (saved.rd i),fun i => ?_⟩
    have depth := stk.depth
    have rsp : (word v 4).toNat=c.rsp.toNat-88 := sp ▸ ProvableZdr.Llama2c.rsp_sub_toNat depth
    have pre : (slot c i).toNat=c.rsp.toNat-8*i.val := ProvableZdr.Llama2c.rsp_sub_toNat (by have := i.isLt;omega)
    have start : (word v 4).toNat≤(slot c i).toNat := by have := i.isLt;omega
    exact (edits.upperWord inv.1 site top j (beforeSaved.rd i) start (stackCtx i)
      (fun r hr => (stk.regions r hr i).symm)).trans (beforeSaved.val i)
  have beforeZero : memLoad cc.mem a 128=0 := by
    have ⟨A,ha,i,hi,e,_⟩ := issued
    obtain ⟨mr,hm,_,field,_⟩ := inv.1.layout.slot_region (show AreaSlot H a from ⟨A,ha,i,hi,e⟩)
    have links : Within (a,16) (a,metaBytes) := ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩
    have site' := links.trans field
    refine (k.load_disj inj (Nat.le_trans site'.2 (inv.1.regionsLow _ hm)) ?_).trans zero
    intro w hw
    have wi := (site.window.site hw).trans site.inside
    exact ⟨Nat.le_trans wi.2 site.rd.1,NumDisjoint.within site' wi (site.regions _ hm)⟩
  have users := edits.userBytes inv.1 site top j
  exact ⟨j.of_space after.space,remain,fun x hx i hi => (users x hx i hi).trans (beforeUsers x hx i hi),
    full.readable pairR,(localRead (n:=128) pairR (Nat.le_refl _) inside).trans (beforePair.trans pair),
    full.readable cl.1,full.writable cl.2,(localRead (q:=word v 4+16) (n:=32) cl.1 (by omega) cAt).trans rclass,
    full.readable ct.1,(localRead (q:=word v 4+24) (n:=64) ct.1 (by omega) nAt).trans rcnt,
    (edits.heldLinks inv.1 site top j issued fresh).trans beforeZero⟩

end ProvableZdr.Mallocng.Malloc.Public

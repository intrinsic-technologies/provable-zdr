import ProvableZdr.Mallocng.AllocSlot.RecursiveAvailLive
import ProvableZdr.Mallocng.AllocSlot.RecursiveSuccess

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call AllInjective NumDisjoint StepsLe ExecWithin savedControls)

/-- Execute the complete recursive call when the parent already has an available slot.
The child acquires its first slot without growing the heap. -/
theorem available_parent_return {E H m p} (c : Call) (v : Regs) (addr : BitVec 64) (sc count : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code)
    (hp : p∈H.metas) (active : H.active p.sc=p.addr) (nz : p.avail≠0)
    (choices : p.sc=15 ∨ p.sc=19 ∨ p.sc=23) (ordinary : ¬(p.lastIdx=0 ∧ p.maplen≠0))
    (larger : sc<p.sc) (cls : sc<48) (pos : 0<count) (cnt : count≤32) (fits : 16+16*sizeClass sc*count≤p.stride)
    (issued : H.Issued addr) (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (arg : word v 7=BitVec.ofNat 64 p.sc) (r2 : word v 2=BitVec.ofNat 64 count) (r3 : word v 3=BitVec.ofNat 64 count)
    (r5 : word v 5=addr) (r12 : word v 12=BitVec.ofNat 64 sc) (r13 : word v 13=BitVec.ofNat 64 (16*sizeClass sc))
    (r14 : word v 14=BitVec.ofNat 64 sc) (r15 : word v 15=ctxAddr)
    (zero : memLoad m addr 128=0) (pair : memLoad m (word v 4) 128=pairOf addr)
    (site : RecursiveSite H m (word v 4)) (stk : SlotStack c H) (saved : SavedWords c m)
    (sp : word v 4=c.rsp-88) (ret : c.Returnable) (ctrl : savedControls v=savedControls c.args) :
    ∃ o J g, ExecWithin image 633 (blk 101 Fn.alloc_slot.b101 v m []) o ∧ c.Returns o ∧
      word o.values 0=0 ∧ o.values[22]=v[22] ∧ HeapInv E o.store J ∧ g∈J.metas ∧ g.addr=addr ∧
      J.active sc=addr ∧ (∀ t∈J.slots,t.owner=addr → t.idx≠0) ∧ J.allocs=H.allocs ∧ J.regions=H.regions ∧
      J.dataPages=H.dataPages ∧ BytesKept m o.store H.allocs := by
  let idx := p.avail.ctz.toNat
  let mask := remainingAvail p
  let h : Meta := {p with avail:=mask}
  let P := H.updMetas (setAvail p.addr mask)
  have bound : p.sc<48 := by rcases choices with e|e|e <;> omega
  obtain ⟨u,o,regs,run,returned,mem,output,df,after⟩ := recursive_available v [] p hp active nz bound arg inv inj code site
  let cc : Call := ⟨u,nestedCallMem v m⟩
  change o.store=availOutput cc p at mem
  have live := recursiveAvail_live c v u inv inj hp issued fresh site regs stk sp saved pair zero
  rw [←mem] at live
  change HeapInv E o.store P at after
  have own := mem_updMetas (Φ:=setAvail p.addr mask) hp
  rw [show setAvail p.addr mask p=h by simp [h,setAvail]] at own
  obtain ⟨_,ix,free,vac⟩ := available_index inv.1 hp nz
  have bit : mask.getLsbD idx=false := by
    unfold mask remainingAvail idx;rw [clearLow_eq _ nz]
    simp [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_twoPow]
  have untouched : addr∉P.metaAddrs++P.freeAddrs := by
    change addr∉(H.updMetas (setAvail p.addr mask)).metaAddrs++H.freeAddrs
    rw [HeapLayout.metaAddrs_updMetas (setAvail_shape _ _)];exact fresh
  have Pstack : SlotStack c P := {stk with regions:=stk.regions}
  obtain ⟨_,newStack,k3,k5,k12,k13,k14,k15,kctl⟩ := returned
  have rsp : word o.values 4=word v 4 := by change word o.values 4=word u 4+8 at newStack;rw [newStack,regs.rsp];bv_omega
  have ctlU : savedControls u=savedControls v := by unfold savedControls;rw [regs.kept 53,regs.kept 39] <;> decide
  have cAt : memLoad o.store (word o.values 4+16) 32=BitVec.ofNat 32 p.sc := by
    rw [rsp,live.cls,arg,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  have id : (word o.values 0).setWidth 32=BitVec.ofNat 32 idx := by
    rw [output,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  have local32 : Within (word v 4,32) (recursiveWindow (word v 4)) := by
    have lower := site.window.words.1
    have depth := site.depth
    have first : Within (word v 4,32) (word v 4-8,40) := by constructor <;> dsimp only <;> omega
    exact first.trans site.inside
  obtain ⟨result,rest,ok,outmem,index,flag,heap,member,head,vacant,allocs,regions,pages,users⟩ :=
    recursive_success_return (H:=P) (p:=h) c o.values addr idx sc count after live.inj code own ix choices ordinary bit free larger
      cls pos cnt fits (fun t ht e ne => vac t ht e.symm ne.symm) issued untouched empty active id cAt
      (rsp ▸ live.cntR) (rsp ▸ live.cnt.trans r2) (k3.trans ((regs.word 3).trans r3))
      (k5.trans ((regs.word 5).trans r5)) (k12.trans ((regs.word 12).trans r12)) (k13.trans ((regs.word 13).trans r13))
      (k14.trans ((regs.word 14).trans r14)) (k15.trans ((regs.word 15).trans r15))
      (rsp ▸ live.clsR) (rsp ▸ live.clsW) live.zero (rsp ▸ live.pair) (rsp ▸ live.pairR) (rsp ▸ site.align)
      (rsp ▸ site.window.low) (rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ local32 site.ctx)
      (fun r hr => rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ local32 (site.regions r hr))
      (fun f hf => rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ local32 (site.statics f hf))
      Pstack live.saved (rsp.trans sp) ret (kctl.trans (ctlU.trans ctrl))
  exact ⟨result,_,_,run.exec rest,ok,index,flag.trans df,heap,member,rfl,head,vacant,allocs,regions,pages,
    fun a ha j hj => (users a ha j hj).trans (live.bytes a ha j hj)⟩

end ProvableZdr.Mallocng.AllocSlot

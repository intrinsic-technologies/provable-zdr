import ProvableZdr.Mallocng.Public.MetaPrepare

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)
open AllocSlot hiding blk

/-- The fresh-group meta call has saved its malloc request and pushed the
return tag 0x4075e7. Its heap may include a dequeued final singleton. -/
def SlotRoomAt (c : HeapCall) : Prop := ∀ {s sc d old v u},
  SlotInput c sc d → NeedsGroup c.H sc old →
  FreshSite c s [] (AllocSlot.blk 131 Fn.alloc_slot.b131 v (freshMem d old) (slotFrames s)) →
  (AllocSlot.blk 131 Fn.alloc_slot.b131 v (freshMem d old) (slotFrames s)).blockStep image =
    .ofOption (Thread.enterFn image "__malloc_alloc_meta" u (metaCallMem v (freshMem d old))
      (.call "alloc_slot" 132 (some ⟨64,0x4075e7⟩)::slotFrames s)) →
  DataRoom (metaCallMem v (freshMem d old)) (freshHeap c.H old) 2

/-- The temporary public premise for the two outer calls to alloc_meta.
Nested parent allocations are governed by their own call contract. -/
structure PublicMetaRoom : Prop where
  dedicated : ∀ c, HeapPre c c.call.args c.call.mem → DedicatedRoomAt c
  slot : ∀ c, HeapPre c c.call.args c.call.mem → SlotRoomAt c

/-- The unchanged group prefix and the charged dedicated mapping both fit the public allowance. -/
theorem publicMetaRoom : PublicMetaRoom := by
  constructor
  · intro c hp s rs t d args m reached ctx _
    have bounds : mmapThreshold ≤ request c ∧ request c ≤ requestMax := by
      cases reached with
      | mk start _ =>
        cases start with
        | mk source _ _ _ _ _ =>
          cases source with
          | entry large bounded _ _ => exact ⟨large,bounded⟩
    obtain ⟨⟨_,_,_,_,mem⟩,heap⟩ := ctx
    apply Budget.directMetaRoom bounds.1 (hp.room _ rfl bounds.2) _ mem.frame.kernel.currentProcess mem.base
    rw [heap,Budget.mapped,Budget.payloadPages,ite_eq_left bounds.1]
    exact Nat.le_refl _
  · intro c hp s sc d old v u input needs _ _
    obtain ⟨W,body,_,_⟩ := fresh_prefix hp input needs
    have push := (ProvableZdr.Llama2c.KeptBytes.store (freshMem d old) (word v 4+16) (word v 7)).trans
      (ProvableZdr.Llama2c.KeptBytes.store _ (word v 4-8) (0x4075e7 : BitVec 64))
    have all := ((ProvableZdr.Llama2c.StackWords.save_kept c.call (spills c.call) c.call.mem).trans body).trans push
    obtain ⟨b,write⟩ := all.eq
    have current : (metaCallMem v (freshMem d old)).currentProcess? = c.call.mem.currentProcess? := by
      change (metaCallMem v (freshMem d old)) = _ at write
      rw [write]; rfl
    have prior : Budget.MetaPrefix sc c.H (freshHeap c.H old) := .here (by cases old <;> rfl)
    have admitted := hp.room (request c) rfl (by have small := input.small; unfold mmapThreshold at small; omega)
    exact Budget.metaRoom prior input.small admitted current (by cases old <;> rfl)

theorem slot_meta_site (room : ∀ c, HeapPre c c.call.args c.call.mem → SlotRoomAt c) : CallSite FreshSite Meta132 "__malloc_alloc_meta" metaCallerSpec 8 := by
  intro c s rs t hp h tid task
  cases h with
  | @need sc d old v input needs regs empty inv inj saves =>
    let m := freshMem d old
    have start := FreshSite.need (s:=s) input needs regs empty inv inj saves
    obtain ⟨wr,push,rd,prepare⟩ := slot_meta_input hp input needs regs inv
    obtain ⟨u,call,entry⟩ := b131_call v m (slotFrames s) wr push rd
    let ctx := {c with call := ⟨u,metaCallMem v m⟩, H := freshHeap c.H old, keep := metaKeep c}
    obtain ⟨localPre,access⟩ := prepare u entry
    have pre : AmPre ctx u (metaCallMem v m) := localPre.withRoom (room c hp input needs start call)
    have currentEq : (metaCallMem v m).current=c.call.mem.current := access.frame.kernel.current
    have atCall : CallsTaskEntry (metaCallMem v m) tid :=
      ⟨currentEq.trans task.current,access.frame.kernel.taskAlone task.alone⟩
    refine ⟨ctx,u,metaCallMem v m,132,some ⟨64,0x4075e7⟩,_,func_alloc_slot,(by change max 1 (((Fn.alloc_slot.ir place_alloc_slot).counts 131).length-0)≤8; decide),call,Nat.zero_le _,pre,atCall,?_,by simp [metaCallerSpec,amSiteSpec,amSpec]⟩
    intro o zs post
    obtain ⟨reps,H',am⟩ := metaCaller_sitePost post
    have tag := am.returns.1
    change o.tag=some ⟨64,memLoad (metaCallMem v m) (word u 4) 64⟩ at tag
    rw [entry.rsp,metaCallMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (push.memStore _ _)] at tag
    have resumed := ret_call_next image "alloc_slot" 132 (some ⟨64,0x4075e7⟩) (slotFrames s) o _
      (Fn.alloc_slot.b132 place_alloc_slot) (by rw [tag];rfl) func_alloc_slot rfl
    refine ⟨_,resumed,SlotReply.mk (P:=FreshSite) (spec:=metaCallerSpec) (context:=slotMetaContext) (d:=ctx) start call ⟨⟨rfl,rfl,rfl,rfl,access⟩,sc,d,old,v,input,needs,regs,empty,saves,entry,rfl,rfl,meta_prior hp input needs regs inv inj saves entry⟩ pre post ?_⟩
    intro r hr
    rw [←currentEq]
    exact reps r hr

end ProvableZdr.Mallocng.Malloc.Public

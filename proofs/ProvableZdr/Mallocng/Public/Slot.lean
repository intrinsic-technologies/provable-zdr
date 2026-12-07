import ProvableZdr.Mallocng.Public.Paths
import ProvableZdr.Mallocng.AllocSlot.EmptyEntry
import ProvableZdr.Mallocng.AllocSlot.DequeueReuse
import ProvableZdr.Llama2c.Img.Evals196

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs Call word StepsLe ExecWithin AllInjective)
open AllocSlot (SlotStack SavedWords NeedsGroup)
abbrev Output := CFG.Output Value KernelData Reg.count
abbrev slotPC : BitVec 64 := 0x4077b5
abbrev slotFrames (s : Frames) : Frames := .call "__libc_malloc_impl" 19 (some ⟨64,slotPC⟩) :: s

noncomputable def slotMem (c : HeapCall) (v : Regs) :=
  memStore (memStore (AllocSlot.saved c.call) (word v 4+12) ((word v 2).setWidth 32)) (word v 4-8) slotPC

structure SlotInput (c : HeapCall) (sc : Nat) (d : Call) : Prop where
  small : request c < mmapThreshold
  chosen : ChosenClass (request c) sc
  source : ∃ v, ClassRegs c sc v ∧ d.mem = slotMem c v ∧
    d.args[5]=v[5] ∧ d.args[13]=v[13] ∧ d.args[14]=v[14] ∧ d.args[22]=v[22] ∧
    ProvableZdr.Llama2c.savedControls d.args = ProvableZdr.Llama2c.savedControls v
  arg : word d.args 7 = BitVec.ofNat 64 sc
  size : word d.args 6 = word c.call.args 7
  rsp : d.rsp=c.call.rsp-80
  pc : d.ret=slotPC
  ret : d.Returnable
  stack : SlotStack d c.H
  inv : HeapInv c.E d.mem c.H
  inj : AllInjective d.mem

inductive SlotStart (c : HeapCall) (s : Frames) : Replies → Thread KernelData → Prop
  | enter {sc d} (input : SlotInput c sc d) :
    SlotStart c s [] (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem (slotFrames s))

/-- The two stores and transfer in malloc block 18. -/
def SlotPush : Prop := ∀ {c sc v}, HeapPre c c.call.args c.call.mem → request c < mmapThreshold →
  ChosenClass (request c) sc → ClassRegs c sc v → ∀ s, ∃ d, SlotInput c sc d ∧
    (blk 18 Fn.__libc_malloc_impl.b18 v (AllocSlot.saved c.call) s).blockStep image =
      .next (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem (slotFrames s))

theorem slot_enter (push : SlotPush) : Edge SlotCall SlotStart 8 := by
  intro c s rs t hp h K L tid task α obs base Q b next
  cases h with
  | entry small chosen regs =>
    obtain ⟨d,input,j⟩ := push hp small chosen regs s
    obtain ⟨n,bound,steps⟩ := StepsLe.blockAt (n:=8) func_malloc j (by decide)
    exact (CallsInvariant.steps (fun hi => hi "__libc_malloc_impl" _ 18 _ func_malloc rfl) steps
      (next [] _ (.enter input))).mono (by omega)

/-- The concrete heap/store alternatives returned by the four reusable-ring theorems. -/
inductive Reused (c : HeapCall) (sc : Nat) (d : Call) (o : Output) : Prop
  | available {g : Meta} (hg : g∈c.H.metas) (hc : g.sc=sc) (head : c.H.active sc=g.addr)
      (nz : g.avail≠0) (ix : word o.values 0=BitVec.ofNat 64 g.avail.ctz.toNat)
      (mem : o.store=memStore (AllocSlot.saved d) (g.addr+24) (AllocSlot.remainingAvail g))
      (inv : HeapInv c.E o.store (c.H.updMetas (AllocSlot.setAvail g.addr (AllocSlot.remainingAvail g)))) : Reused c sc d o
  | singleton {g : Meta} {H i} (hg : g∈c.H.metas) (hc : g.sc=sc) (head : c.H.rings sc=[g.addr])
      (zero : g.avail=0) (inv : HeapInv c.E o.store H) (ix : word o.values 0=BitVec.ofNat 64 i)
      (bound : i≤g.lastIdx) (vac : ∀ t∈c.H.slots,t.owner=g.addr → t.idx≠i)
      (result : AllocSlot.SingletonResult d c.H g o.store H i) : Reused c sc d o
  | multi {g : Meta} {a rest} (hg : g∈c.H.metas) (hc : g.sc=sc) (head : c.H.rings sc=g.addr::a::rest)
      (zero : g.avail=0) (nz : g.freed≠0) (result : AllocSlot.RingTake c.E c.H (AllocSlot.saved d) sc 3 o) : Reused c sc d o
  | exhausted {g : Meta} {a rest} (hg : g∈c.H.metas) (hc : g.sc=sc) (head : c.H.rings sc=g.addr::a::rest)
      (zero : g.avail=0) (empty : g.freed=0) (result : AllocSlot.DequeueTake c.E
        (dequeueState c.H g) (AllocSlot.dequeuedStore (AllocSlot.saved d) g) sc o) : Reused c sc d o

inductive ReuseSite (c : HeapCall) (s : Frames) : Replies → Thread KernelData → Prop
  | returned {sc d o} (input : SlotInput c sc d) (ret : d.Returns o)
      (df : o.values[22]=d.args[22]) (taken : Reused c sc d o) :
    ReuseSite c s [] (blk 19 Fn.__libc_malloc_impl.b19 o.values o.store s)

def freshHeap (H : HeapState) (old : Option Meta) := old.elim H (dequeueState H)
noncomputable def freshMem (d : Call) (old : Option Meta) := old.elim (AllocSlot.saved d) (AllocSlot.dequeuedStore (AllocSlot.saved d))

inductive FreshSite (c : HeapCall) (s : Frames) : Replies → Thread KernelData → Prop
  | need { sc d old v} (input : SlotInput c sc d) (needs : NeedsGroup c.H sc old)
      (regs : AllocSlot.DequeuedRegs d sc v)
      (empty : (freshHeap c.H old).rings sc=[]) (inv : HeapInv c.E (freshMem d old) (freshHeap c.H old))
      (inj : AllInjective (freshMem d old)) (saves : SavedWords d (freshMem d old)) :
    FreshSite c s [] (AllocSlot.blk 131 Fn.alloc_slot.b131 v (freshMem d old) (slotFrames s))

def EitherCut (P Q : Cut) : Cut := fun c s rs t => P c s rs t ∨ Q c s rs t

/-- The second call may return from a reusable ring or reach the metadata call.
These alternatives hold for any allocator caller and return PC. -/
theorem slot_dispatch {c : HeapCall} {sc : Nat} {d : Call} (cls : sc < 48) (inv : HeapInv c.E d.mem c.H) (inj : AllInjective d.mem)
    (arg : word d.args 7 = BitVec.ofNat 64 sc) (stack : SlotStack d c.H) (ret : d.Returnable)
    (code : c.E.code = image.code) :
    (∃ old, NeedsGroup c.H sc old) ∨
    (∃ o, ExecWithin image 4528 (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem []) o ∧
      d.Returns o ∧ o.values[22]=d.args[22] ∧ Reused c sc d o) := by
  have fresh {old} (n : NeedsGroup c.H sc old) : (∃ old, NeedsGroup c.H sc old) := ⟨old,n⟩
  have reuse {B o} (bound : B≤4528) (run : ExecWithin image B (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem []) o)
      (back : d.Returns o) (flag : o.values[22]=d.args[22]) (used : Reused c sc d o) :
      ∃ o, ExecWithin image 4528 (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem []) o ∧
        d.Returns o ∧ o.values[22]=d.args[22] ∧ Reused c sc d o :=
    ⟨o,run.mono bound,back,flag,used⟩
  cases hr : c.H.rings sc with
  | nil => exact Or.inl (fresh (.empty hr))
  | cons a rest =>
    obtain ⟨_,g,hg,ha,hc⟩ := inv.1.ringClass sc a (hr ▸ List.mem_cons_self)
    subst a; subst sc
    by_cases zero : g.avail=0
    · cases rest with
      | nil =>
        by_cases f : g.freed=0
        · exact Or.inl (fresh (.exhausted g hg rfl hr zero f))
        · obtain ⟨o,H,i,path,ret,inv,ix,df,bd,vac,res⟩ := AllocSlot.singleton_reuse d inv inj hg hr arg code
            (.inr f) stack ret
          exact Or.inr (reuse (by decide) path ret df (.singleton hg rfl hr zero inv ix bd vac res))
      | cons a tail =>
        by_cases f : g.freed=0
        · obtain ⟨o,path,ret,df,res⟩ := AllocSlot.exhausted_reuse d inv inj hg hr arg code zero f stack ret
          exact Or.inr (reuse (by decide) path ret df (.exhausted hg rfl hr zero f res))
        · obtain ⟨o,path,ret,df,res⟩ := AllocSlot.multi_reuse d inv inj hg hr arg code zero f stack ret
          exact Or.inr (reuse (by decide) path ret df (.multi hg rfl hr zero f res))
    · have head : c.H.active g.sc=g.addr := by simp [HeapState.active,hr]
      obtain ⟨o,path,ret,ix,df,mem,inv⟩ := AllocSlot.available_run d _ cls arg code inv inj stack ret g hg head zero
      exact Or.inr (reuse (by decide) path ret df (.available hg rfl head zero ix mem inv))

theorem slot_cases : Edge SlotStart (EitherCut ReuseSite FreshSite) 4530 := by
  intro c s rs t hp start K L tid task α obs base Q b next
  cases start with
  | @enter sc d input =>
    have loc : ExpiryLocalImage image → ExpiryLocal image.code (Fn.alloc_slot.b0 place_alloc_slot) :=
      fun hi => hi "alloc_slot" _ 0 _ AllocSlot.func_alloc_slot rfl
    have cls := (input.chosen.fits input.small).1
    have fresh {old} (needs : NeedsGroup c.H sc old) : CallsSegment L tid obs Q (4530+b) (base ++ callsObserved obs [])
        (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem (slotFrames s)) := by
      obtain ⟨w,⟨n,bound,steps⟩,empty,regs,inv,inj,saves⟩ := AllocSlot.newGroup_entry d (slotFrames s) sc cls
        input.inv input.inj needs input.arg hp.code input.stack
      exact (CallsInvariant.steps loc steps (next [] _ (.inr (.need input needs regs empty inv inj saves)))).mono
        (by omega : n+b≤4530+b)
    have reuse {B o} (bound : B≤4528) (run : ExecWithin image B (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem []) o)
        (ret : d.Returns o) (df : o.values[22]=d.args[22]) (taken : Reused c sc d o) : CallsSegment L tid obs Q (4530+b) (base ++ callsObserved obs [])
        (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem (slotFrames s)) := by
      obtain ⟨k,u,hk,steps,last⟩ := run.under rfl (slotFrames s)
      have tag := ret.1.trans (congrArg (fun x : BitVec 64 => some (⟨64,x⟩ : Value)) input.pc)
      have jump := ret_call_next image "__libc_malloc_impl" 19 (some ⟨64,slotPC⟩) s o _
        (Fn.__libc_malloc_impl.b19 place___libc_malloc_impl) (by rw [tag];rfl) func_malloc rfl
      have path := steps.trans (StepsN.succ (last.trans jump) (.zero _))
      exact (CallsInvariant.steps loc path (next [] _ (.inl (.returned input ret df taken)))).mono
        (by omega : k+1+b≤4530+b)
    rcases slot_dispatch cls input.inv input.inj input.arg input.stack input.ret hp.code with
      ⟨old,needs⟩ | ⟨o,run,ret,flag,used⟩
    · exact fresh needs
    · exact reuse (Nat.le_refl _) run ret flag used

end ProvableZdr.Mallocng.Malloc.Public

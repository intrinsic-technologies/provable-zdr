import ProvableZdr.Mallocng.Public.Dedicated
import ProvableZdr.Mallocng.Public.MetaPrior
import ProvableZdr.Mallocng.AllocSlot.MappedSizeRun
import ProvableZdr.Mallocng.AllocSlot.RecursiveCallGame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe ExecWithin savedControls)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

inductive SlotReply (P : Cut) (name : Sym) (spec : CallsSpec)
    (context : HeapCall → spec.Ctx → Regs → KernelData → Prop)
    (label : Nat) (body : Placement → Body KernelData) (pc : BitVec 64)
    (c : HeapCall) (s : Frames) : Replies → Thread KernelData → Prop
  | mk {before zs t d args m o} (start : P c s before t)
      (call : t.blockStep image = .ofOption (Thread.enterFn image name args m (.call "alloc_slot" label (some ⟨64,pc⟩)::slotFrames s)))
      (ctx : context c d args m) (pre : spec.pre d args m) (post : spec.post d o zs)
      (reps : ∀ r∈before++zs, SiteReply c.E c.call.mem.current r) :
    SlotReply P name spec context label body pc c s (before++zs) (AllocSlot.blk label body o.values o.store (slotFrames s))

def slotMetaContext (c d : HeapCall) (args : Regs) (m : KernelData) :=
  metaContext c d args m ∧ ∃ sc alloc old v, SlotInput c sc alloc ∧ NeedsGroup c.H sc old ∧
    DequeuedRegs alloc sc v ∧ (freshHeap c.H old).rings sc=[] ∧ SavedWords alloc (freshMem alloc old) ∧
    MetaCallRegs v (freshMem alloc old) args ∧ m=metaCallMem v (freshMem alloc old) ∧ d.H=freshHeap c.H old ∧
    MetaPrior c sc alloc args m d.H

abbrev Meta132 := SlotReply FreshSite "__malloc_alloc_meta" metaCallerSpec slotMetaContext 132 Fn.alloc_slot.b132 0x4075e7

structure Issued (c : HeapCall) (sc : Nat) (d : Call) (v : Regs) (m : KernelData) (H : HeapState) : Prop where
  pages : H.dataPages ≤ c.H.dataPages+2
  init : H.ctx.initDone=1
  vacancies : Budget.vacancies H=Budget.vacancies c.H
  input : SlotInput c sc d
  memory : MemoryState c m H
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem m H
  caller : SlotCaller c m H sc
  df : v[22].get 1=0
  issued : H.Issued (word v 5)
  unused : word v 5 ∉ H.metaAddrs++H.freeAddrs
  empty : H.rings sc=[]
  nullLinks : memLoad m (word v 5) 128=0
  pair : memLoad m (word v 4) 128=pairOf (word v 5)
  class12 : word v 12=BitVec.ofNat 64 sc
  class14 : word v 14=BitVec.ofNat 64 sc
  ctx : word v 15=ctxAddr
  stride : word v 13=BitVec.ofNat 64 (16*sizeClass sc)
  requestRead : Readable m (word v 4+16) 8
  requestValue : memLoad m (word v 4+16) 64=word c.call.args 7
  site : RecursiveSite H m (word v 4)
  stack : SlotStack d H
  innerSaves : SavedWords d m
  sp : word v 4=d.rsp-88
  control : savedControls v=savedControls d.args

inductive At133 (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {sc d v m H t} (before : Meta132 c s rs t)
      (spill : t.blockStep image = .next (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s)))
      (h : Issued c sc d v m H) :
    At133 c s rs (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s))

def useAt (m : KernelData) (sc : Nat) := (memLoad m (ctxAddr+BitVec.ofNat 64 (0x1d0+8*sc)) 64).toNat
def unitsAt (m : KernelData) (sc : Nat) := sizeClass sc * groupCount sc (useAt m sc)

inductive Group65 (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {sc d v m H w z planned} (before : At133 c s rs (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s)))
      (h : Issued c sc d v m H) (large : 2048 < 16*unitsAt m sc+16)
      (path : StepsLe image 1252 (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s)) (AllocSlot.blk 65 Fn.alloc_slot.b65 w z (slotFrames s)))
      (regs : mapCalleeRegs w=mapCalleeRegs v) (req : word w 7=BitVec.ofNat 64 (request c))
      (state : CounterState c.E H m z) (counts : planned=groupCount sc (useAt m sc) ∨ planned=2 ∨ planned=3 ∨ planned=5)
      (pages : ChosenMapPages sc planned (request c) w) :
    Group65 c s rs (AllocSlot.blk 65 Fn.alloc_slot.b65 w z (slotFrames s))

inductive Group66 (c : HeapCall) (s : Frames) : Replies → Thread KernelData → Prop
  | returned {rs zs v m u o} (before : Group65 c s rs (AllocSlot.blk 65 Fn.alloc_slot.b65 v m (slotFrames s)))
      (entry : MmapCallRegs v u) (post : mmapSpec.post ⟨u,mmapCallMem v m⟩ o zs)
      (effect : MapReply ⟨u,mmapCallMem v m⟩ o zs)
      (df : o.values[22]=v[22]) (replies : ∀ r ∈ rs++zs, SiteReply c.E c.call.mem.current r) :
    Group66 c s (rs++zs) (AllocSlot.blk 66 Fn.alloc_slot.b66 o.values o.store (slotFrames s))

def WarmParent (H : HeapState) (m : KernelData) (sc : Nat) := ∃ p ∈ H.metas,
  p.sc=parentClass (unitsAt m sc) ∧ H.active p.sc=p.addr ∧ p.avail ≠ 0

inductive Parent101 (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {sc d v m H w} (before : At133 c s rs (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s)))
      (h : Issued c sc d v m H) (nested : 16*unitsAt m sc+16≤2048) (cold : ¬WarmParent H m sc)
      (path : StepsLe image 772 (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s)) (AllocSlot.blk 101 Fn.alloc_slot.b101 w m (slotFrames s)))
      (parent : word w 7=BitVec.ofNat 64 (parentClass (unitsAt m sc)))
      (req : word w 6=BitVec.ofNat 64 (16*unitsAt m sc+12))
      (rank : frameBound (parentClass (unitsAt m sc))<frameBound sc)
      (sp : word w 4=word v 4)
      (rdx : word w 2=BitVec.ofNat 64 (groupCount sc (useAt m sc)))
      (rbx : word w 3=BitVec.ofNat 64 (groupCount sc (useAt m sc)))
      (kept : ∀ j (hj : j<Reg.count), j∈[4,5,12,13,14,15,22,39,53] → w[j]=v[j]) :
    Parent101 c s rs (AllocSlot.blk 101 Fn.alloc_slot.b101 w m (slotFrames s))

/-- The frame obligation of the available-parent path at block 133. -/
def WarmFrame : Prop := ∀ {c s rs sc d v m H}, HeapPre c c.call.args c.call.mem →
  At133 c s rs (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s)) → Issued c sc d v m H →
  16*unitsAt m sc+16≤2048 → WarmParent H m sc →
  SlotTail c s rs (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s))

abbrev Planned := EitherCut SlotTail (EitherCut Group65 Parent101)

def WarmFrameFor (result : Cut) : Prop := ∀ {c s rs sc d v m H}, HeapPre c c.call.args c.call.mem →
  At133 c s rs (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s)) → Issued c sc d v m H →
  16*unitsAt m sc+16≤2048 → WarmParent H m sc →
  result c s rs (AllocSlot.blk 133 Fn.alloc_slot.b133 v m (slotFrames s))

theorem size_cases_to {result : Cut} (warm : WarmFrameFor result) :
    Edge At133 (EitherCut result (EitherCut Group65 Parent101)) 1252 := by
  apply PureEdge.edge (P:=At133) (Q:=EitherCut result (EitherCut Group65 Parent101))
  · intro c s rs t hp entry
    cases entry with
    | @mk sc d v m H t before spill h =>
      have start := At133.mk before spill h
      have low := (h.input.chosen.fits h.input.small).1
      by_cases nested : 16*unitsAt m sc+16≤2048
      · by_cases hot : WarmParent H m sc
        · exact ⟨_,(StepsLe.refl image _).mono (by decide),.inl (warm hp start h nested hot)⟩
        · obtain ⟨w,run,parent,req,_,_,_,rank,rdx,rbx,kept⟩ := nested_group_counts v (slotFrames s) sc low h.memory.inv.2.1
            h.ctx h.class12 h.class14 h.stride h.requestRead nested
          have saved (j : Nat) (hj : j<Reg.count) (member : j∈[4,5,12,13,14,15,22,39,53]) : w[j]=v[j] := by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at member
            apply kept j hj <;> omega
          have sp : word w 4=word v 4 := congrArg (Value.get 64) (saved 4 (by decide) (by decide))
          exact ⟨_,run.mono (by decide),.inr (.inr (.mk start h nested hot run parent req rank sp rdx rbx saved))⟩
      · have large := Nat.lt_of_not_ge nested
        obtain ⟨w,z,planned,run,regs,req,state,counts,pages⟩ := mapped_group_to_call v (slotFrames s) sc (request c)
          h.memory.inv h.memory.inj hp.code low h.input.small h.ctx h.class12 h.class14 h.stride h.requestRead
          (by simpa using h.requestValue) large
        exact ⟨_,run,.inr (.inl (.mk start h large run regs req state counts pages))⟩
  · intro c s rs t h hi; cases h; exact hi "alloc_slot" _ 133 _ func_alloc_slot rfl

theorem size_cases (warm : WarmFrame) : Edge At133 Planned 1252 := by
  intro c s rs t; exact size_cases_to (result:=SlotTail) (c:=c) (s:=s) (rs:=rs) (t:=t) warm

/-- Only recursive invocations whose parent lacks a ready bit use this
contract. The post returns to the concrete outer call at 102 and supplies
either the recycling or the successful parent-framing theorem's premises. -/
structure ParentContext where
  c : HeapCall
  s : Frames
  rs : Replies
  v : Regs
  m : KernelData
  args : Regs

def parentSpec : CallsSpec where
  Ctx := ParentContext
  pre x args m := Parent101 x.c x.s x.rs (AllocSlot.blk 101 Fn.alloc_slot.b101 x.v x.m (slotFrames x.s)) ∧
    HeapPre x.c x.c.call.args x.c.call.mem ∧ args=x.args ∧ m=nestedCallMem x.v x.m ∧ RecursiveCallRegs x.v x.args
  post x o zs := (⟨x.args,nestedCallMem x.v x.m⟩ : Call).Returns o ∧
    SlotTail x.c x.s (x.rs++zs) (AllocSlot.blk 102 Fn.alloc_slot.b102 o.values o.store (slotFrames x.s))

def parentSpecFor (result : Cut) : CallsSpec where
  Ctx := ParentContext
  pre := parentSpec.pre
  post x o zs := (⟨x.args,nestedCallMem x.v x.m⟩ : Call).Returns o ∧
    result x.c x.s (x.rs++zs) (AllocSlot.blk 102 Fn.alloc_slot.b102 o.values o.store (slotFrames x.s))

theorem parent_edge_to {result : Cut} (callee : SatisfiesCalls image "alloc_slot" (parentSpecFor result)) :
    Edge Parent101 result (12+(1+callsBudget image "alloc_slot" (parentSpecFor result) 0+1)) := by
  intro c s rs t hp start K L tid task α obs base Q b next
  cases start with
  | mk before h nested cold path parent req rank sp dx bx kept =>
    rename_i sc d v m H w
    have src := Parent101.mk before h nested cold path parent req rank sp dx bx kept
    have site : RecursiveSite H m (word w 4) := sp ▸ h.site
    have alone : CallsTaskEntry m tid :=
      ⟨h.memory.frame.kernel.current.trans task.current,h.memory.frame.kernel.taskAlone task.alone⟩
    have count := (site.access (show (word w 4+24,8) ∈ recursiveWrites w by simp [recursiveWrites])).2
    have cls := (site.access (show (word w 4+16,4) ∈ recursiveWrites w by simp [recursiveWrites])).2
    have push := (site.access (show (word w 4-8,8) ∈ recursiveWrites w by simp [recursiveWrites])).2
    refine (recursive_call (spec:=parentSpecFor result) (size:=0) (budget:=b) callee w m (slotFrames s) alone count cls push ?_).mono (by omega)
    intro u regs
    let x : ParentContext := ⟨c,s,rs,w,m,u⟩
    refine ⟨x,Nat.zero_le _,⟨src,hp,rfl,rfl,regs⟩,?_,by simp [parentSpecFor,parentSpec]⟩
    intro o zs post
    exact ⟨post.1,by simpa [callsObserved,List.flatMap_append,List.append_assoc] using next _ _ post.2⟩

theorem parent_edge (callee : SatisfiesCalls image "alloc_slot" parentSpec) :
    Edge Parent101 SlotTail (12+(1+callsBudget image "alloc_slot" parentSpec 0+1)) := by
  intro c s rs t
  exact parent_edge_to (result:=SlotTail) (c:=c) (s:=s) (rs:=rs) (t:=t) callee

end ProvableZdr.Mallocng.Malloc.Public

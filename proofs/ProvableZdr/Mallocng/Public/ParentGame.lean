import ProvableZdr.Mallocng.Public.ParentReuse
import ProvableZdr.Mallocng.Public.ParentFailure
import ProvableZdr.Mallocng.Public.ParentMetaPre

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word)
open AllocSlot hiding blk

/-- A pending child activation at the real recursive call, including its original reply history. -/
structure ParentActivation (x : ParentContext) (d : Call) (v : Regs) (H : HeapState) (sc : Nat) : Prop where
  pre : HeapPre x.c x.c.call.args x.c.call.mem
  child : Issued x.c sc d v x.m H
  nested : 16*unitsAt x.m sc+16≤2048
  parent : word x.v 7=BitVec.ofNat 64 (parentClass (unitsAt x.m sc))
  size : word x.v 6=BitVec.ofNat 64 (16*unitsAt x.m sc+12)
  count : word x.v 2=BitVec.ofNat 64 (groupCount sc (useAt x.m sc))
  savedCount : word x.v 3=BitVec.ofNat 64 (groupCount sc (useAt x.m sc))
  kept : ∀ j (hj : j<Reg.count), j∈[4,5,12,13,14,15,22,39,53] → x.v[j]=v[j]
  entered : RecursiveCallRegs x.v x.args
  entry : ColdEntry x ⟨x.args,nestedCallMem x.v x.m⟩ H sc (parentClass (unitsAt x.m sc))
    (groupCount sc (useAt x.m sc)) (unitsAt x.m sc) d (word v 5)
  reps : ∀ r∈x.rs, SiteReply x.c.E x.c.call.mem.current r

/-- The remaining recursive execution begins with the empty or exhausted parent ring. -/
def ParentFreshGame (budget : Nat) : Prop :=
  ∀ {x d v H sc}, ParentActivation x d v H sc →
    ParentNeedsMeta x.c.E ⟨x.args,nestedCallMem x.v x.m⟩ H (parentClass (unitsAt x.m sc)) →
    ∀ (s : Frames) (K : Knows) (L : Lifting image K) (tid : Tid), CallsTaskEntry (nestedCallMem x.v x.m) tid →
    ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
    CallsSegment L tid obs (CallsEnd (K:=K) image parentSpec x s tid obs acc) budget acc
      (AllocSlot.blk 0 Fn.alloc_slot.b0 x.args (nestedCallMem x.v x.m) s)

theorem at133_replies {c s rs t} (before : At133 c s rs t) : ∀ r∈rs, SiteReply c.E c.call.mem.current r := by
  cases before with | mk hist _ _ => cases hist with | mk _ _ _ _ _ trace => exact trace

/-- The pending activation chosen at block 101 has the register identities computed by
`nested_group_counts`. This statement keeps the original public cut as its input. -/
def ParentActivationAt : Prop := ∀ {x args m}, parentSpec.pre x args m →
  ∃ d v H sc, ParentActivation x d v H sc

/-- Reusable parent rings discharge the original public call contract directly. Only a parent
requiring a new group enters the metadata allocator in the recursive game. -/
theorem coldParent_of_fresh {budget : Nat} (actual : ParentActivationAt) (freshGame : ParentFreshGame budget) :
    SatisfiesCalls image "alloc_slot" parentSpec := by
  intro limit
  refine ⟨max budget 4528,?_⟩
  intro x args m _ pre s
  obtain ⟨d,v,H,sc,activation⟩ := actual pre
  obtain ⟨_,_,rfl,rfl,_⟩ := pre
  refine ⟨AllocSlot.blk 0 Fn.alloc_slot.b0 x.args (nestedCallMem x.v x.m) s,by rw [Thread.enterFn_of_func func_alloc_slot];rfl,?_⟩
  intro K L tid cur alone α obs acc
  have enter := activation.entry
  have large : 1<parentClass (unitsAt x.m sc) := by rcases enter.parentKind with e|e|e <;> omega
  rcases parent_dispatch (c:=x.c) enter.invariant enter.injective large enter.parentBound enter.small
    enter.chosen enter.arg enter.stack enter.returns enter.code with need|⟨o,P,taken⟩
  · exact (freshGame activation need s K L tid ⟨cur,alone⟩ α obs acc).mono (Nat.le_max_left _ _)
  · have post := parent_reused_post activation.pre activation.child activation.nested activation.parent activation.count
      activation.savedCount activation.kept activation.entered taken activation.reps
    have loc : ExpiryLocalImage image → ExpiryLocal image.code (Fn.alloc_slot.b0 place_alloc_slot) :=
      fun hi => hi "alloc_slot" _ 0 _ func_alloc_slot rfl
    have same : (AllocSlot.blk 0 Fn.alloc_slot.b0 x.args (nestedCallMem x.v x.m) []).withStack s =
        AllocSlot.blk 0 Fn.alloc_slot.b0 x.args (nestedCallMem x.v x.m) s := rfl
    simpa only [same,callsObserved,List.flatMap_nil,List.append_nil] using
      (parent_tail_returned (x:=x) (s:=s) (L:=L) (tid:=tid) (obs:=obs) (acc:=acc)
        taken.run rfl loc post).mono (Nat.le_max_right budget 4528)

end ProvableZdr.Mallocng.Malloc.Public

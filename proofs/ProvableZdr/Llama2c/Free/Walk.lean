import ProvableZdr.Llama2c.Free.Call

namespace ProvableZdr.Llama2c.Free
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

abbrev Replies := List (KernelState × Decision)
def SafeLog (rs : Replies) := ∀ r∈rs, replyRule r

/-- The allocation list after the first n releases in their actual order. -/
def remaining (fields : Nat → BitVec 64) (start : List Range) : Nat → List Range
  | 0 => start
  | n+1 => (remaining fields start n).filter (·.1 != fields n)

structure Plan where
  outer : Call
  env : HeapEnv
  initial : HeapState
  tid : Tid
  fields : Nat → BitVec 64
  holds : Nat → Regs → KernelData → HeapState → Replies → Prop
  frame : Out → Replies → Prop

/-- An ordered sequence of releases, including the exact invocation that
    answered each sublist and the heap at both ends of that invocation. -/
inductive Releases (p : Plan) : Nat → HeapState → Replies → Prop where
  | start : Releases p 0 p.initial []
  | next {i before after prior rs} (previous : Releases p i before prior) (c : HeapCall) (o : Out)
      (env : c.E=p.env) (heap : c.H=before) (ptr : word c.call.args 7=p.fields i)
      (pre : callee.pre c c.call.args c.call.mem) (trace : HeapTrace c.call.mem.current replyRule rs)
      (post : HeapPost c o after freeScratch none) (removed : after.allocs=before.allocs.filter (·.1 != p.fields i))
      (kept : BytesKept c.call.mem o.store after.allocs) : Releases p (i+1) after (prior++rs)

structure Site (k : Owner) (p : Plan) (i : Nat) (v : Regs) (m : KernelData) (H : HeapState) (prior : Replies) : Prop where
  room : Room k i v m
  ptr : memLoad (saved i v m) (k.addr i v) 64=p.fields i
  admission : ∀ w, Args k i v m w → ∃ tp keep,
    let c : HeapCall := ⟨⟨w,k.pushed i v m⟩,p.env,H,tp,keep⟩
    callee.pre c w (k.pushed i v m) ∧ ∀ o rs H', HeapTrace c.call.mem.current replyRule rs →
      HeapPost c o H' freeScratch none → H'.allocs=H.allocs.filter (·.1 != p.fields i) →
      BytesKept c.call.mem o.store H'.allocs → p.holds (i+1) o.values o.store H' (prior++rs)

structure PrefixReady (k : Owner) (p : Plan) : Prop where
  task : p.outer.mem.current=some p.tid
  entry : p.holds 0 p.outer.args p.outer.mem p.initial []
  site : ∀ i<k.calls, ∀ v m H rs, p.holds i v m H rs → Site k p i v m H rs

noncomputable def cost (last : Nat) : Nat → Nat
  | 0 => last
  | n+1 => 4+(callsBudget Img.image "free" callee 0+(cost last n+1))

/-- Carry the exact heap list and ordered replies through a concrete prefix.
    The terminal continuation starts at block 15 or block 9 respectively. -/
theorem walk {K : Knows} {L : Lifting Img.image K} {k : Owner} {p : Plan} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (Q : List α → Thread KernelData → Prop)
    (s : Frames) (last : Nat) (ready : PrefixReady k p)
    (finish : ∀ v m H rs, p.holds k.calls v m H rs → H.allocs=remaining p.fields p.initial.allocs k.calls →
      Releases p k.calls H rs → SafeLog rs → CallsTaskEntry m p.tid →
      CallsSegment L p.tid obs Q last (base++callsObserved obs rs) (k.block k.calls v m s))
    (n : Nat) {i v m H rs} (count : i+n=k.calls) (held : p.holds i v m H rs)
    (live : H.allocs=remaining p.fields p.initial.allocs i) (history : Releases p i H rs)
    (safe : SafeLog rs) (cur : CallsTaskEntry m p.tid) :
    CallsSegment L p.tid obs Q (cost last n) (base++callsObserved obs rs) (k.block i v m s) := by
  induction n generalizing i v m H rs with
  | zero =>
    have eq : i=k.calls := by omega
    subst i; exact finish v m H rs held live history safe cur
  | succ n ih =>
    have bound : i<k.calls := by omega
    obtain ⟨room,ptr,admits⟩ := ready.site i bound v m H rs held
    apply game obs (base++callsObserved obs rs) Q k i bound v m s (cost last n) room cur
    intro w args
    obtain ⟨tp,keep,pre,next⟩ := admits w args
    refine ⟨⟨⟨w,k.pushed i v m⟩,p.env,H,tp,keep⟩,rfl,pre,?_⟩
    intro o tail H' trace heap removed kept active
    rw [ptr] at removed
    have after := next o tail H' trace heap removed kept
    have removed' : H'.allocs=remaining p.fields p.initial.allocs (i+1) := by
      change H'.allocs=H.allocs.filter (·.1 != p.fields i) at removed
      rw [remaining,←live]; exact removed
    have safe' : SafeLog (rs++tail) := fun r hr => (List.mem_append.mp hr).elim (safe r) (trace.allowed r)
    let c : HeapCall := ⟨⟨w,k.pushed i v m⟩,p.env,H,tp,keep⟩
    have full := Releases.next history c o rfl rfl (args.ptr.trans ptr) pre trace heap removed kept
    have segment := ih (by omega) after removed' full safe' active
    simpa only [callsObserved,List.flatMap_append,List.append_assoc] using segment

end ProvableZdr.Llama2c.Free

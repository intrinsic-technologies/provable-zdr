import ProvableZdr.Mallocng.ScratchDepth.MallocPure
import ProvableZdr.Mallocng.Public.Return
import ProvableZdr.Mallocng.Public.Dispatch

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe ExecWithin savedControls)

abbrev Cut := HeapCall → Frames → Replies → Thread KernelData → Prop

/-- A bounded segment with a continuation at its named successor. The reply
list is cumulative, and the observation accumulator contains precisely that list.
The budget of the successor is uniform in the choice of replies. -/
def Edge (P Q : Cut) (cost : Nat) : Prop :=
  ∀ {c s rs t}, HeapPre c c.call.args c.call.mem → P c s rs t →
  ∀ {K : Knows} {L : Lifting image K} {tid : Tid}, CallsTaskEntry c.call.mem tid →
  ∀ {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (endAt : List α → Thread KernelData → Prop) (b : Nat),
    (∀ zs u, Q c s zs u → CallsSegment L tid obs endAt b (base ++ callsObserved obs zs) u) →
    CallsSegment L tid obs endAt (cost+b) (base ++ callsObserved obs rs) t

theorem Edge.trans {P Q R a b} (p : Edge P Q a) (q : Edge Q R b) : Edge P R (a+b) := by
  intro c s rs t hp h K L tid task α obs acc endAt n next
  exact (p hp h task obs acc endAt (b+n) (fun _ _ mid => q hp mid task obs acc endAt n next)).mono (by omega)

/-- Endpoints before the two shared pure tails, with each concrete reply justified. -/
inductive Footer (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | failed {v m H} (state : ReturnState c v m H) (replies : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
    Footer c s rs (blk 23 Fn.__libc_malloc_impl.b23 v m s)
  | selected {v m H g i} (state : Selected c v m H g i) (replies : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
    Footer c s rs (blk 48 Fn.__libc_malloc_impl.b48 v m s)

inductive Dedicated (c : HeapCall) (s : Frames) : Replies → Thread KernelData → Prop
  | entry {v} (large : mmapThreshold ≤ request c) (bounded : request c ≤ requestMax)
      (arg : word v 7 = word c.call.args 7) (regs : PublicRegs c v) :
    Dedicated c s [] (blk 24 Fn.__libc_malloc_impl.b24 v (AllocSlot.saved c.call) s)

inductive SlotCall (c : HeapCall) (s : Frames) : Replies → Thread KernelData → Prop
  | entry {v sc} (small : request c < mmapThreshold) (chosen : ChosenClass (request c) sc)
      (regs : ClassRegs c sc v) :
    SlotCall c s [] (blk 18 Fn.__libc_malloc_impl.b18 v (AllocSlot.saved c.call) s)

/-- The concrete return cut with its accumulated stack bound. The frame relates the function-entry heap to the heap
at entry to the return block. -/
inductive FooterAt (depth : Nat) (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | failed {v m H} (state : ReturnState c v m H)
      (frame : HeapFrameW c.H (ownWrites c depth) c.call.mem m H) (replies : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
      FooterAt depth c s rs (blk 23 Fn.__libc_malloc_impl.b23 v m s)
  | selected {v m H g i} (state : Selected c v m H g i)
      (frame : HeapFrameW c.H (ownWrites c depth) c.call.mem m H) (replies : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
      FooterAt depth c s rs (blk 48 Fn.__libc_malloc_impl.b48 v m s)

theorem footer_game_of_sites {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {c s rs t Rule} (hp : HeapPre c c.call.args c.call.mem)
    (rule : ∀ r, SiteReply c.E c.call.mem.current r → Rule r) (h : FooterAt depth c s rs t)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) :
    CallsSegment L tid obs (CallsEnd image (ScratchDepth.mallocSpecAt depth Rule) c s tid obs base)
      272 (base ++ callsObserved obs rs) t := by
  cases h with
  | failed state prior reps =>
    obtain ⟨o,run,post⟩ := null_post_at_depth hp state prior ⟨fun r hr => (reps r hr).1, fun r hr => rule r (reps r hr)⟩
    exact (ProvableZdr.Llama2c.Musl.Mman.tail_returned (S:=ScratchDepth.mallocSpecAt depth Rule) run rfl
      (fun hi => hi "__libc_malloc_impl" _ 23 _ func_malloc rfl) post (ScratchDepth.malloc_expiry_at_depth depth Rule c rs)).mono (by decide)
  | selected state prior reps =>
    obtain ⟨o,run,post⟩ := selected_post_at_depth lower upper hp state prior ⟨fun r hr => (reps r hr).1, fun r hr => rule r (reps r hr)⟩
    exact ProvableZdr.Llama2c.Musl.Mman.tail_returned (S:=ScratchDepth.mallocSpecAt depth Rule) run rfl
      (fun hi => hi "__libc_malloc_impl" _ 48 _ func_malloc rfl) post (ScratchDepth.malloc_expiry_at_depth depth Rule c rs)

theorem footer_game_at_depth {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {c s rs t Rule} (hp : HeapPre c c.call.args c.call.mem)
    (rule : HeapRuleAt c.call.mem.current Rule) (h : FooterAt depth c s rs t)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) :
    CallsSegment L tid obs (CallsEnd image (ScratchDepth.mallocSpecAt depth Rule) c s tid obs base)
      272 (base ++ callsObserved obs rs) t :=
  footer_game_of_sites lower upper hp (fun r h => rule r h.1) h obs base

theorem footer_game {c s rs t Rule} (hp : HeapPre c c.call.args c.call.mem)
    (rule : HeapRuleAt c.call.mem.current Rule) (h : Footer c s rs t)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) :
    CallsSegment L tid obs (CallsEnd image (mallocSpec Rule) c s tid obs base)
      272 (base ++ callsObserved obs rs) t := by
  apply footer_game_at_depth (depth := stackScratch) (by decide) (Nat.le_refl _) hp rule _ obs base
  cases h with
  | failed state reps => exact .failed state state.frame reps
  | selected state reps => exact .selected state state.frame reps

end ProvableZdr.Mallocng.Malloc.Public

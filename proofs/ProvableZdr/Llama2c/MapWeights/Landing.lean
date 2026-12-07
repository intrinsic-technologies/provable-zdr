import ProvableZdr.Llama2c.MapWeights.Dispatch
import ProvableZdr.Llama2c.MapWeights.TokensSite
import ProvableZdr.Llama2c.MapWeights.SiteInputs

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng Img.Fn.memory_map_weights

/-- The native instructions after an allocator RET end at the first failing
    store or at a specific next block, with its machine-level precondition. -/
def Landing (a : Allocation) (s : Frames) (o : Out) (bound label : Nat)
    (body : Body KernelData) (next : Regs → KernelData → Prop) : Prop :=
  let start := block (a.callLabel+1) a.resumeBody o.values o.store s
  (word o.values 0 = 0 ∧ ∃ u, MapperSteps bound start u ∧ Stuck a s o.store u) ∨
  ∃ v m, MapperSteps bound start (block label body v m s) ∧ next v m

private theorem resumeLocal (a : Allocation) (all : ExpiryLocalImage Img.image) :
    ExpiryLocal Img.image.code a.resumeBody := by
  cases a with
  | embedding => exact all _ _ 5 _ lookup rfl
  | descriptor f =>
    cases f <;> first
      | exact all _ _ 3 _ lookup rfl
      | exact all _ _ 9 _ lookup rfl
      | exact all _ _ 13 _ lookup rfl
      | exact all _ _ 16 _ lookup rfl
      | exact all _ _ 19 _ lookup rfl
      | exact all _ _ 22 _ lookup rfl
      | exact all _ _ 25 _ lookup rfl
      | exact all _ _ 28 _ lookup rfl
      | exact all _ _ 34 _ lookup rfl

/-- Reuse the same native landing in the mapper's public call contract. -/
theorem Landing.walk {a s o bound label body next p g H v m w rs J after n}
    {K : Knows} {LL : Lifting Img.image K} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α)
    (landing : Landing a s o bound label body next)
    (lv : Live p g H m) (out : CallOut p g H a v m w o rs J)
    (order : g.map Grant.alloc ++ a :: after = Allocation.all)
    (cont : ∀ v' m', next v' m' → Walk LL p s obs base n (g++[⟨a,word o.values 0,rs⟩])
      (block label body v' m' s)) :
    Walk LL p s obs base (bound+n) (g++[⟨a,word o.values 0,rs⟩])
      (block (a.callLabel+1) a.resumeBody o.values o.store s) := by
  rcases landing with ⟨z,u,⟨k,hk,steps,_⟩,stuck⟩ | ⟨v',m',⟨k,hk,steps,_⟩,at_⟩
  · obtain ⟨b,eqn⟩ := stuck.store
    have task : CallsTaskEntry u.cursor.store p.tid := eqn ▸ out.task.of_tasks rfl rfl
    have fatal : Fatal u.cursor.store p.tid := eqn ▸ out.fatal.backing _
    have failed := fun (loc : ExpiryLocalImage Img.image) k ex =>
      stuckInsideExpiry u (stuck.name ▸ lookup) stuck.inside
        ((stepsN_expiredKernel loc (resumeLocal a loc) steps 0 {} ⟨.monotonic,0⟩ default).2.1)
        stuck.step (k := k) ex
    have fin := faultEnd LL (s:=s) obs base order lv.nonzero lv.traces out.trace stuck.pc
      stuck.operands stuck.page stuck.step task failed fatal
    rw [z]
    exact (CallsInvariant.steps (resumeLocal a) steps fin).mono (by omega)
  · exact (CallsInvariant.steps (resumeLocal a) steps (cont v' m' at_)).mono (by omega)

/-- Specialize the span to the exact grant and heap of each native RET. -/
def SiteLanding (p : Plan) (g : List Grant) (H : HeapState) (a : Allocation)
    (v : Regs) (m : KernelData) (bound label : Nat) (body : Body KernelData)
    (next : Grant → HeapState → Regs → KernelData → Prop) : Prop :=
  ∀ s {w o rs J}, CallOut p g H a v m w o rs J →
    Landing a s o bound label body (next ⟨a,word o.values 0,rs⟩ J)

theorem SiteInputs.walkLanding {p g H a v m after bound label body next K s n}
    {LL : Lifting Img.image K} {α : Type}
    (site : SiteInputs p g H a v m after)
    (span : SiteLanding p g H a v m bound label body next) (r : Ready p)
    (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    (obs : KernelState → Decision → List α) (base : List α)
    (cont : ∀ e J v' m', next e J v' m' → Walk LL p s obs base n (g++[e])
      (block label body v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((bound+n)+1)))
      g (block a.callLabel a.callBody v m s) := by
  apply siteGame mallocA obs _ _ r site.live a v s (bound+n) site.room site.request site.pieces
    site.sp site.fs site.df site.order
  intro w o rs J out
  rw [walkAcc obs base g ⟨a,word o.values 0,rs⟩]
  exact (span s out).walk obs base site.live out site.order (cont _ _)

end ProvableZdr.Llama2c.MapWeights

import ProvableZdr.Mallocng.ScratchDepth.Interior.Admitted
import ProvableZdr.Llama2c.CallLegs.AnnotatedCall

namespace ProvableZdr.Llama2c.Composition.CallLegs
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Concrete Llama2c Mallocng.ScratchDepth.Interior

/-- A dynamic invocation. Two visits to the same call site have different entry prefixes. -/
structure HeapInvocation where
  key : HeapEntryKey
  start : State Img.image
  stack : List (Frame KernelData)

structure HeapInvocation.Live (l : Launch) (a : HeapInvocation) (now : List Decision) (x : State Img.image) : Prop where
  inside : AllocatorInterior l Img.instrs a.key.entry a.start a.stack now x
  opened : OpenHeapCall l a.key now
  bound : AllocatorStackBound l Img.instrs a.key.entry a.start a.stack
  room : (reg (atPrefix l a.key.entry) .rsp).toNat + 8 < 2^64

theorem HeapInvocation.admits {l : Launch} {a : HeapInvocation} {f S}
    (depth : AdmittedStackBound f S) (c : S.Ctx) (args : Values Value Reg.count) (t : Thread KernelData)
    (pre : S.pre c args a.start.machine.external)
    (entered : Thread.enterFn Img.image f args a.start.machine.external a.stack = some t)
    (ag : Agrees Img.instrs.lifting a.start) (run : Running a.start l.tid t) (only : OnlyTask a.start.machine l.tid)
    (floor : 0x401100 ≤ (reg a.start.machine .rsp).toNat)
    (sockets : ∀ id, a.start.machine.external.socket? id = none) (zombies : NoExternalZombie a.start.machine.external)
    (ex : (Ladder.trace P l.initial a.key.entry).ending = .exhausted) (atEntry : atPrefix l a.key.entry = a.start.machine)
    (opened : OpenHeapCall l a.key a.key.entry) (room : (reg (atPrefix l a.key.entry) .rsp).toNat + 8 < 2^64) :
    a.Live l a.key.entry a.start :=
  ⟨.entryState ex atEntry,opened,depth l a.key.entry a.start a.stack c args t pre entered ag run only floor sockets zombies,room⟩

theorem HeapInvocation.Live.step {l a now x y d} (live : HeapInvocation.Live l a now x)
    (before : ¬ AllocatorRetDecision l a.stack x d)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) : a.Live l (now ++ [d]) y :=
  ⟨live.inside.step before go,live.opened.stepOfStackBound d (live.bound live.inside) live.room,live.bound,live.room⟩

/-- The ticket names the physical successor and the invocation that was active at its RET. -/
structure InvocationReturn where
  call : HeapInvocation
  source : List Decision
  before : State Img.image
  decision : Decision
  after : State Img.image

def InvocationReturn.finish (r : InvocationReturn) := r.source ++ [r.decision]

structure InvocationReturn.First (l : Launch) (r : InvocationReturn) : Prop where
  live : r.call.Live l r.source r.before
  returned : AllocatorRetDecision l r.call.stack r.before r.decision
  go : (linuxUserVM Img.image Img.instrs.knows).step r.before r.decision = .next r.after []

/-- These two machine facts can be supplied in the annotated resume, after the allocator post is available. -/
def InvocationReturn.Physical (l : Launch) (r : InvocationReturn) : Prop :=
  AtPC l (atPrefix l r.finish) r.call.key.caller ∧ Llama2c.Main.BuildTokenizerSampler.poppedAt l r.call.key.entry r.finish

theorem InvocationReturn.First.receipt {l r} (first : InvocationReturn.First l r) (physical : r.Physical l) :
    ReturnedCall l r.call.key.entry r.finish r.call.key.request := by
  have opened : OpenHeapCall l r.call.key r.finish := first.live.opened.stepOfStackBound r.decision (first.live.bound first.live.inside) first.live.room
  obtain ⟨ex,atSource⟩ := first.live.inside.physical
  have path := rowPrefixNext ex (atSource.symm ▸ (step_next first.go).1)
  apply opened.close _ path.1 physical.1 physical.2
  have le := first.live.opened.span.length_le
  simp only [InvocationReturn.finish,List.length_append,List.length_singleton]
  omega

/-- Active frames and pending tickets are separate so an unconditional VM step
    never needs a callee post. Sealing every ticket yields A's original log. -/
structure InvocationLedger (l : Launch) (row now : List Decision) (x : State Img.image)
    (active : List HeapInvocation) (pending : List InvocationReturn) : Prop where
  live : ∀ a ∈ active, a.Live l now x
  first : ∀ r ∈ pending, r.First l
  log : (∀ r ∈ pending, r.Physical l) → RowReceiptLog l row now (active.map HeapInvocation.key)

namespace InvocationLedger
variable {l : Launch} {row now : List Decision} {x y : State Img.image} {d : Decision}
  {active : List HeapInvocation} {pending : List InvocationReturn}

theorem start : InvocationLedger l row row x [] [] :=
  ⟨by simp,by simp,fun _ => .nil⟩

theorem ordinary (h : InvocationLedger l row now x active pending)
    (none : OrdinaryTravel.NoEntry l now (now ++ [d]))
    (before : ∀ a ∈ active, ¬ AllocatorRetDecision l a.stack x d)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) :
    InvocationLedger l row (now ++ [d]) y active pending :=
  ⟨fun a mem => (h.live a mem).step (before a mem) go,h.first,fun p => (h.log p).gap ⟨_,rfl⟩ none⟩

theorem push (a : HeapInvocation) (h : InvocationLedger l row a.key.entry a.start active pending)
    (fresh : a.Live l a.key.entry a.start)
    (before : ∀ f ∈ a :: active, ¬ AllocatorRetDecision l f.stack a.start d)
    (go : (linuxUserVM Img.image Img.instrs.knows).step a.start d = .next y []) :
    InvocationLedger l row (a.key.entry ++ [d]) y (a :: active) pending := by
  refine ⟨?_,h.first,fun p => (h.log p).push d⟩
  intro f mem
  have no := before f mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact fresh.step no go
  · exact (h.live f old).step no go

private theorem popAll {l row now active} (closing : List HeapInvocation)
    (log : RowReceiptLog l row now ((closing ++ active).map HeapInvocation.key))
    (paid : ∀ a ∈ closing, ReturnedCall l a.key.entry now a.key.request ∧ Llama2c.Main.BuildTokenizerSampler.poppedAt l a.key.entry now) :
    RowReceiptLog l row now (active.map HeapInvocation.key) := by
  induction closing with
  | nil => exact log
  | cons a rest ih =>
    have ⟨call,pop⟩ := paid a List.mem_cons_self
    exact ih (log.pop call pop) (fun f mem => paid f (List.mem_cons_of_mem _ mem))

/-- Stop each matching top frame at this decision. Consecutive physical
    entries at the same PC can share a RET, with a separate key for each
    entry prefix. Every outer frame survives this decision. -/
theorem atRet (closing : List HeapInvocation) (h : InvocationLedger l row now x (closing ++ active) pending)
    (none : OrdinaryTravel.NoEntry l now (now ++ [d]))
    (returned : ∀ a ∈ closing, AllocatorRetDecision l a.stack x d)
    (before : ∀ f ∈ active, ¬ AllocatorRetDecision l f.stack x d)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) :
    InvocationLedger l row (now ++ [d]) y active
      ((closing.map fun a => (⟨a,now,x,d,y⟩ : InvocationReturn)) ++ pending) := by
  let ticket (a : HeapInvocation) : InvocationReturn := ⟨a,now,x,d,y⟩
  have first (a) (mem : a ∈ closing) : (ticket a).First l :=
    ⟨h.live a (List.mem_append_left _ mem),returned a mem,go⟩
  refine ⟨fun f mem => (h.live f (List.mem_append_right _ mem)).step (before f mem) go,?_,?_⟩
  · intro r mem
    rcases List.mem_append.mp mem with new | old
    · obtain ⟨a,member,rfl⟩ := List.mem_map.mp new
      exact first a member
    · exact h.first r old
  · intro paid
    have previous := h.log (fun r mem => paid r (List.mem_append_right _ mem))
    apply popAll closing (previous.gap ⟨_,rfl⟩ none)
    intro a member
    have physical := paid (ticket a) (List.mem_append_left _ (List.mem_map.mpr ⟨a,member,rfl⟩))
    exact ⟨(first a member).receipt physical,physical.2⟩

/-- Seal the return at the physical successor exposed by IndexedResume. The
    remaining ledger can immediately open another call with the same saved RIP. -/
theorem «seal» {r : InvocationReturn} (h : InvocationLedger l row r.finish r.after active (r :: pending))
    (physical : r.Physical l) :
    ReturnedCall l r.call.key.entry r.finish r.call.key.request ∧ InvocationLedger l row r.finish r.after active pending := by
  refine ⟨(h.first r List.mem_cons_self).receipt physical,h.live,fun s mem => h.first s (List.mem_cons_of_mem _ mem),?_⟩
  intro paid
  apply h.log
  intro s mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact physical
  · exact paid s old

theorem receiptsOfPaid (h : InvocationLedger l row now x [] pending)
    (paid : ∀ r ∈ pending, r.Physical l) : WalkReceipts l now row now :=
  (h.log paid).receipts

theorem receipts (h : InvocationLedger l row now x [] []) : WalkReceipts l now row now :=
  h.receiptsOfPaid (by simp)

end InvocationLedger

/-- Classification of one accepted physical decision. The owner identifies
    public entries and native RETs from its control-state invariant. -/
inductive InvocationDecision (l : Launch) (d : Decision) (y : State Img.image) :
    List Decision → State Img.image → List HeapInvocation → List InvocationReturn →
    List HeapInvocation → List InvocationReturn → Prop where
  | ordinary {now x active pending}
      (none : OrdinaryTravel.NoEntry l now (now ++ [d]))
      (before : ∀ a ∈ active, ¬ AllocatorRetDecision l a.stack x d) :
      InvocationDecision l d y now x active pending active pending
  | enter {active pending} (a : HeapInvocation) (fresh : a.Live l a.key.entry a.start)
      (before : ∀ f ∈ a :: active, ¬ AllocatorRetDecision l f.stack a.start d) :
      InvocationDecision l d y a.key.entry a.start active pending (a :: active) pending
  | returned {now x active pending} (closing : List HeapInvocation)
      (none : OrdinaryTravel.NoEntry l now (now ++ [d]))
      (returned : ∀ a ∈ closing, AllocatorRetDecision l a.stack x d)
      (before : ∀ f ∈ active, ¬ AllocatorRetDecision l f.stack x d) :
      InvocationDecision l d y now x (closing ++ active) pending active
        ((closing.map fun a => (⟨a,now,x,d,y⟩ : InvocationReturn)) ++ pending)

theorem InvocationDecision.advance {l row now x d y active pending next tickets}
    (event : InvocationDecision l d y now x active pending next tickets)
    (h : InvocationLedger l row now x active pending)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) :
    InvocationLedger l row (now ++ [d]) y next tickets := by
  cases event with
  | ordinary none before => exact h.ordinary none before go
  | enter a fresh before => exact InvocationLedger.push a h fresh before go
  | returned closing none returned before => exact h.atRet closing none returned before go

/-- The owner's control-state relation names the active invocation in its
    continuation and the newly finished ticket at the physical successor. -/
def InvocationTrack (l : Launch) (ds : List Decision)
    (phase : List Decision → State Img.image → List HeapInvocation → List InvocationReturn → Prop)
    (p : List Decision) (x : State Img.image) : Prop :=
  ∃ active pending, phase p x active pending ∧ InvocationLedger l ds (ds ++ p) x active pending

noncomputable def RowWalk.trackInvocations {l site entry I} (w : RowWalk l site entry Img.instrs I)
    (ds : List Decision) (phase : List Decision → State Img.image → List HeapInvocation → List InvocationReturn → Prop)
    (classify : ∀ {p x y d active pending}, I p x → phase p x active pending →
      InvocationLedger l ds (ds ++ p) x active pending → ¬ RowStop l site entry x.machine →
      (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted → atPrefix l (ds ++ p) = x.machine →
      Agrees Img.instrs.lifting x → Agrees Img.instrs.lifting y →
      (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] → PipeEffects l x.machine d y.machine →
      ∃ next tickets, InvocationDecision l d y (ds ++ p) x active pending next tickets ∧
        phase (p ++ [d]) y next tickets) :=
  w.track ds (InvocationTrack l ds phase) (by
    rintro p x y d inv ⟨active,pending,atPhase,ledger⟩ before ex atX _ _ ag ag' go pipe
    obtain ⟨next,tickets,event,atNext⟩ := classify inv atPhase ledger before ex atX ag ag' go pipe
    exact ⟨next,tickets,atNext,by simpa only [List.append_assoc] using event.advance ledger go⟩)

end ProvableZdr.Llama2c.Composition.CallLegs

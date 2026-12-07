import ProvableZdr.Llama2c.Musl.Fmt.Print.WriteTrace

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio Stdio.Formats

def replayCost (localCost writerCost : Nat) : Nat → Nat
  | 0 => localCost
  | n+1 => localCost+(writerCost+(replayCost localCost writerCost n+1))

theorem localLeReplay (l b n : Nat) : l≤replayCost l b n := by cases n <;> simp [replayCost]

private theorem observedAppend {α : Type} (obs : KernelState → Decision → List α)
    (a b : Transcript) : callsObserved obs (a++b)=callsObserved obs a++callsObserved obs b :=
  List.flatMap_append

private theorem finishAtReturn {writer s f finish bs t cost} (end_ : LocalEnd s f finish bs t cost)
    {K : Knows} {L : Lifting image K} {α : Type} {tid : Tid} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {acc : List α} (stack : List (Frame KernelData))
    (done_ : ∀ o log, finish o → SuccessfulBytes s f bs.flatten t.cursor.store o.store →
      ReturnTrace s writer f bs o log → ∀ u m, TimersExpired o.store m → ReturnThread image stack {o with store:=m} u → Q (acc++callsObserved obs log) u) :
    CallsSegment L tid obs Q cost acc (t.withStack stack) := by
  obtain ⟨o,path,result,bytes,rest,_⟩ := end_.execution
  apply CallReturn.segmentReturning path end_.start.empty stack end_.start.expiry
  intro u m elapsed ret
  simpa [callsObserved] using done_ o [] result bytes ⟨[],bs,rfl,.nil,rest⟩ u m elapsed ret

/-- Compose the real children in program order in the every-reply game.
Every ordinary return, process exit and certified fault carries the writer
observations up to that point in their original order. -/
theorem WriteProgram.replayAtReturn {s writer limit cost f finish bs t b}
    (program : WriteProgram s writer limit cost f finish bs t)
    (budget : ∀ action : WriteAction, CallsBudgetAt image action.name (action.spec s writer) limit b)
    {K : Knows} {L : Lifting image K} {α : Type} {tid : Tid} (current : CallsTaskEntry t.cursor.store tid)
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc : List α} (stack : List (Frame KernelData))
    (done_ : ∀ o log, finish o → SuccessfulBytes s f bs.flatten t.cursor.store o.store →
      ReturnTrace s writer f bs o log → ∀ u m, TimersExpired o.store m → ReturnThread image stack {o with store:=m} u → Q (acc++callsObserved obs log) u)
    (stop : ∀ (kind : WriteAction) (ctx : (kind.spec s writer).Ctx) d bytes prior u log,
      BeforeWrite s writer f bs bytes prior → kind.bytes f bytes d → (kind.spec s writer).pre ctx d.args d.mem → Calls.Stopped image tid u → (kind.spec s writer).exit ctx tid u log →
      Q (acc++callsObserved obs (prior++log)) u)
    (fault : ∀ (kind : WriteAction) (ctx : (kind.spec s writer).Ctx) d bytes prior u log,
      BeforeWrite s writer f bs bytes prior → kind.bytes f bytes d → (kind.spec s writer).pre ctx d.args d.mem → (kind.spec s writer).StoreFaultEvidence K image tid u → (kind.spec s writer).fault K ctx tid u log →
      Q (acc++callsObserved obs (prior++log)) u) :
    CallsSegment L tid obs Q (replayCost cost b bs.length) acc (t.withStack stack) := by
  induction bs generalizing t acc with
  | nil => exact finishAtReturn program stack done_
  | cons x xs ih =>
    rcases program with early|⟨kind,d,ctx,frame,visit,resume⟩
    · exact (finishAtReturn early stack done_).mono (localLeReplay ..)
    obtain ⟨entry,ent,path⟩ := visit.reached.path stack
    obtain ⟨child,entered,body⟩ := budget kind ctx d.args d.mem visit.size visit.admitted (frame::stack)
    have same : child=entry := Option.some.inj (entered.symm.trans ent)
    subst child
    have eq := Option.some.inj (ent.symm.trans (kind.enters d _))
    subst entry
    obtain ⟨j,bound,steps⟩ := path
    have store := stepsN_store steps
    have memory := kind.store d (frame::stack)
    rw [memory] at store
    have nested : CallsTaskEntry d.mem tid := current.of_tasks (by rw [store]; rfl) (by rw [store]; rfl)
    have childTask : CallsTaskEntry (kind.entry d.args d.mem (frame::stack)).cursor.store tid := by rw [memory]; exact nested
    have tail_ : CallsSegment L tid obs Q (b+(replayCost cost b xs.length+1)) acc
        (kind.entry d.args d.mem (frame::stack)) := by
      apply Calls.resumeOrStop (b:=replayCost cost b xs.length) (body K L tid nested.current nested.alone α obs acc) childTask
      · intro o rs post task
        obtain ⟨effect,next,mem,back,tailProg⟩ := resume o rs post
        refine ⟨_,back stack,?_⟩
        apply ih tailProg (mem ▸ task)
        · intro final tailLog result tailBytes trace u m elapsed ret
          have tailBytes' : SuccessfulBytes s f xs.flatten o.store final.store := mem ▸ tailBytes
          have allBytes := visit.quiet.append (effect.append tailBytes')
          have ok := done_ final (rs++tailLog) result (by simpa using allBytes) (trace.cons visit.args visit.admitted post) u m elapsed ret
          simpa only [observedAppend,List.append_assoc] using ok
        · intro action a kid bytes prior u log trail carries admitted stopped past
          have ok := stop action a kid bytes (rs++prior) u log (trail.cons visit.args visit.admitted post) carries admitted stopped past
          simpa only [observedAppend,List.append_assoc] using ok
        · intro action a kid bytes prior u log trail carries admitted broken past
          have ok := fault action a kid bytes (rs++prior) u log (trail.cons visit.args visit.admitted post) carries admitted broken past
          simpa only [observedAppend,List.append_assoc] using ok
      · intro u log stopped past
        simpa using stop kind ctx d x [] u log ⟨[],xs,rfl,.nil⟩ visit.args visit.admitted stopped past
      · intro u log broken past
        simpa using fault kind ctx d x [] u log ⟨[],xs,rfl,.nil⟩ visit.args visit.admitted broken past
    exact (CallsInvariant.steps (t:=t.withStack stack) visit.reached.start.expiry steps tail_).mono (by
      change j+(b+(replayCost cost b xs.length+1))≤cost+(b+(replayCost cost b xs.length+1)); omega)

theorem WriteProgram.replay {s writer limit cost f finish bs t b}
    (program : WriteProgram s writer limit cost f finish bs t)
    (timers : ∀ o, finish o → NoArmedTimer o.store)
    (budget : ∀ action : WriteAction, CallsBudgetAt image action.name (action.spec s writer) limit b)
    {K : Knows} {L : Lifting image K} {α : Type} {tid : Tid} (current : CallsTaskEntry t.cursor.store tid)
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc : List α} (stack : List (Frame KernelData))
    (done_ : ∀ o log, finish o → SuccessfulBytes s f bs.flatten t.cursor.store o.store →
      ReturnTrace s writer f bs o log → ∀ u, ReturnThread image stack o u → Q (acc++callsObserved obs log) u)
    (stop : ∀ (kind : WriteAction) (ctx : (kind.spec s writer).Ctx) d bytes prior u log,
      BeforeWrite s writer f bs bytes prior → kind.bytes f bytes d → (kind.spec s writer).pre ctx d.args d.mem → Calls.Stopped image tid u → (kind.spec s writer).exit ctx tid u log →
      Q (acc++callsObserved obs (prior++log)) u)
    (fault : ∀ (kind : WriteAction) (ctx : (kind.spec s writer).Ctx) d bytes prior u log,
      BeforeWrite s writer f bs bytes prior → kind.bytes f bytes d → (kind.spec s writer).pre ctx d.args d.mem → (kind.spec s writer).StoreFaultEvidence K image tid u → (kind.spec s writer).fault K ctx tid u log →
      Q (acc++callsObserved obs (prior++log)) u) :
    CallsSegment L tid obs Q (replayCost cost b bs.length) acc (t.withStack stack) := by
  refine program.replayAtReturn budget current stack ?_ stop fault
  intro o log result bytes trace u m elapsed actual
  obtain rfl := CallReturn.expiry_eq (timers o result) elapsed
  exact done_ o log result bytes trace u actual

end ProvableZdr.Llama2c.Musl.Fmt.Print

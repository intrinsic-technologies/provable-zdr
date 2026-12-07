import ProvableZdr.Llama2c.CallLegs.RowReceipts

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86 X86Proofs X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM
open Spec Spec.Llama2c Concrete

variable {l : Launch} {img : Image KernelData} {G : Image.Instrs engineMachine img}
  {stop : KernelState → Prop}

/-- A composed physical continuation survives each accepted event-free transition
    up to its cut. Keeping this proof in an admission requires no heap post in
    its unconditional step-preservation callback. -/
theorem ToCut.afterNext {s t d b} (h : ToCut l stop s b) (before : ¬ stop s)
    (go : Engine.step P s d = .next t []) : ToCut l stop t b := by
  obtain ⟨seg, n, le, live⟩ := h
  rcases seg.unfold live with reached | ⟨_, _, each⟩
  · exact (before reached).elim
  have step := each d (noOutsidePipeActions_of_ne fun _ hid => by
    subst hid
    exact LinuxUserProofs.engine_externalPipeEnd_ne_next go)
  simp only [Step, go] at step
  obtain ⟨k, kept, bound⟩ := step.2.2.2
  exact ⟨seg, k, by omega, kept⟩

/-- The owner can retain its ordinary memory/pipe frame while assembling
    the heap history in native-call continuations. -/
def CallerFrame.withContinuation (F : CallerFrame l G stop) (budget : Nat) : CallerFrame l G stop where
  holds x := F.holds x ∧ ToCut l stop x.machine budget
  safe h := F.safe h.1
  pipes h := F.pipes h.1
  observeOther h := F.observeOther h.1
  expiryBudget := F.expiryBudget
  quiet h := F.quiet h.1
  reads h := F.reads h.1
  calls h := F.calls h.1
  keepWithPipe h before go effects :=
    ⟨F.keepWithPipe h.1 before go effects, h.2.afterNext before (step_next go).1⟩

/-- Extend the first-return certificate at the current decision using the
    callee's stack upper bound, including the instruction immediately before RET. -/
theorem OpenHeapCall.stepOfStackBound {k now} (h : OpenHeapCall l k now) (d : Decision)
    (bound : (reg (atPrefix l now) .rsp).toNat ≤ (reg (atPrefix l k.entry) .rsp).toNat)
    (room : (reg (atPrefix l k.entry) .rsp).toNat + 8 < 2^64) :
    OpenHeapCall l k (now ++ [d]) := by
  apply h.step d
  intro pop
  have eqn := congrArg BitVec.toNat pop.1
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by exact room)] at eqn
  change (reg (atPrefix l now) .rsp).toNat = (reg (atPrefix l k.entry) .rsp).toNat + 8 at eqn
  omega

/-- Reflect a native allocator's own segment, then execute its RET. The
    continuation receives the post certified by that segment, at its actual
    physical successor. The row's remaining annotated walk runs inside it. -/
theorem allocatorToCut (F : CallerFrame l G stop)
    {S : CallsSpec false} {c : S.Ctx} {stack : List (Frame KernelData)} {x : State img}
    {t : Thread KernelData} {n suffix : Nat}
    (body : CallsSegment G.lifting l.tid ReplyHistory
      (CallsEnd (K := G.knows) img S c stack l.tid ReplyHistory []) n [] t)
    (held : F.holds x) (ag : Agrees G.lifting x) (run : Running x l.tid t)
    (alone : OnlyTask x.machine l.tid) (room : F.expiryBudget ≤ suffix)
    (returns : ∀ u rs, ¬ S.exit c l.tid u rs)
    (resume : ∀ z u out rs, F.holds z →
      Agrees G.lifting z → Running z l.tid u → OnlyTask z.machine l.tid →
      ReturnThread img stack out u → S.post c out rs →
      ∃ v, Thread.ret img stack out = .next v ∧
        ∀ i y, ¬ stop z.machine → (linuxUserVM img G.knows).step z (.run i) = .next y [] →
          F.holds y → Agrees G.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
          out.store = y.machine.external →
          ToCut l stop y.machine suffix) :
    ToCut l stop x.machine (suffix + 1 + n) := by
  obtain ⟨inv, progress, _, initial⟩ := body
  refine callStepsToCut F (progress.callSteps n [] t initial) held ag run alone (by change F.expiryBudget ≤ suffix+1; omega) ?_
  intro z acc u hz agree running only ends
  rcases ends.returnOrStop with ⟨out, rs, ret, post, _⟩ | ⟨_, rs, halt, _⟩
  · obtain ⟨v, pop, cont⟩ := resume z u out rs hz agree running only ret post
    by_cases done_ : stop z.machine
    · exact .finish done_
    have inst := ret.step.trans pop
    obtain ⟨_, enabled, _⟩ := G.run_step inst agree running {}
    apply ToCut.turn (F.safe hz) (advanceOfProductive (step_next enabled).1 rfl)
      (facts := StateFacts.of_running agree running)
    intro d passive
    rcases agree.lone_running G running only inst d with reject | ⟨rfl, sched⟩ |
      ⟨i,y,rfl,go,run',ag',only',_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (.inl (step_reject.mp reject))
    · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
    · have kept := F.kept hz done_ go
      have stored : out.store = y.machine.external := by
        obtain ⟨task, found, user⟩ := run'.user
        exact (LinuxUserProofs.VM.ret_store pop).symm.trans ((ag'.tasks l.tid _ run'.position).user found user).2.2.2.2.2
      exact .inr ⟨_,(step_next go).1,F.observe hz done_ go,
        cont i y done_ go kept ag' run' only' stored⟩
    all_goals first | exact F.environment hz trivial room | exact passive.elim
  · exact (returns u rs halt).elim

/-- Prefix-indexed specialization for a returning row. -/
theorem allocatorThen {site entry ds} {I : List Decision → State img → Prop}
    (device : PipeDevice l) (w : RowWalk l site entry G I)
    {S : CallsSpec false} {c : S.Ctx} {stack : List (Frame KernelData)} {x : State img}
    {t : Thread KernelData} {n suffix : Nat}
    (body : CallsSegment G.lifting l.tid ReplyHistory
      (CallsEnd (K := G.knows) img S c stack l.tid ReplyHistory []) n [] t)
    (held : RowHeld l ds I x) (ag : Agrees G.lifting x) (run : Running x l.tid t)
    (alone : OnlyTask x.machine l.tid) (room : w.budget ≤ suffix)
    (returns : ∀ u rs, ¬ S.exit c l.tid u rs)
    (resume : ∀ p z u out rs, I p z →
      (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted → atPrefix l (ds ++ p) = z.machine →
      Agrees G.lifting z → Running z l.tid u → OnlyTask z.machine l.tid →
      ReturnThread img stack out u → S.post c out rs →
      ∃ v, Thread.ret img stack out = .next v ∧
        ∀ i y, (linuxUserVM img G.knows).step z (.run i) = .next y [] →
          I (p ++ [.run i]) y → Agrees G.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
          (Ladder.trace P l.initial ((ds ++ p) ++ [.run i])).ending = .exhausted →
          atPrefix l ((ds ++ p) ++ [.run i]) = y.machine →
          out.store = (atPrefix l ((ds ++ p) ++ [.run i])).external →
          ToCut l (RowStop l site entry) y.machine suffix) :
    ToCut l (RowStop l site entry) x.machine (suffix + 1 + n) := by
  let F := rowFrame ds device w
  apply allocatorToCut F body held ag run alone room returns
  intro z u out rs hz agree running only ret post
  obtain ⟨p, ex, eqn, resources⟩ := hz
  obtain ⟨v, pop, cont⟩ := resume p z u out rs resources ex eqn agree running only ret post
  refine ⟨v, pop, ?_⟩
  intro i y done_ go _ ag' run' only' stored
  have next := rowPrefixNext ex (eqn.symm ▸ (step_next go).1)
  have hh : F.holds z := ⟨p, ex, eqn, resources⟩
  have kept := w.step resources done_ go ((F.pipes hh done_).effects (step_next go).1)
  exact cont i y go kept ag' run' only' next.1 next.2 (stored.trans (congrArg (fun s : KernelState => s.external) next.2).symm)

/-- Convert the allocator's native post into an account at the physical pop.
    The entry snapshot and first-pop certificate belong to the open log entry.
    The owner projects the allocator-specific charge and the physical RAX. -/
theorem heapAtAnnotatedPop {a b I J request outStore result}
    (entry : HeapAt l a I) (receipt : ReturnedCall l a b request)
    (store : outStore = (atPrefix l b).external)
    (rax : result = reg (atPrefix l b) .rax)
    (inv : Mallocng.HeapInv (heapEnv l) outStore J) (base : J.dataBase = I.dataBase)
    (charge : Mallocng.Budget.CallCharge request result I J) : HeapAt l b J := by
  subst outStore
  subst result
  exact heapAtReturn entry receipt inv base charge

/-- Instantiate a native site admission after composing its annotated body.
    The physical continuation carries the actual heap posts to the back cut;
    the ordinary native contract is still supplied to rowOfSatisfiesCalls. -/
def Admission.ofAnnotated {site f mayFault} {S : CallsSpec mayFault} {limit suffix s}
    (c : S.Ctx) (args : CFG.Values Value Reg.count) (stack : List (Frame KernelData))
    (small : S.size c ≤ limit) (pre : S.pre c args s.external) (only : TaskAlone s.external l.tid)
    (F : CallerFrame l G (RowStop l site s)) (room : F.expiryBudget ≤ suffix)
    (x : State img) (machine : x.machine = s) (held : F.holds x) (ag : Agrees G.lifting x)
    (entered : ∀ t, Thread.enterFn img f args s.external stack = some t → Running x l.tid t)
    (composed : ToCut l (RowStop l site s) x.machine suffix) :
    Admission Concrete.carry l site G f S limit suffix s where
  context := c
  args := args
  stack := stack
  small := small
  pre := pre
  only := only
  frame := F.withContinuation suffix
  timerRoom := room
  vm := x
  machine := machine
  held := ⟨held, composed⟩
  agree := ag
  entered := entered
  endpoint := fun _ _ _ h _ _ _ _ => h.2

end ProvableZdr.Llama2c.Composition.CallLegs

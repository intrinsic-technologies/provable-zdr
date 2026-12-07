import ProvableZdr.Llama2c.CallLegs.CutBlock
import ProvableZdr.Llama2c.CallLegs.Instructions
import LinuxUserProofs.VM.CallContract

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86 X86Proofs X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.Platform
open LinuxUserProofs.VM ProvableZdr.Spec

variable {l : Launch} {img : Image KernelData} {G : Image.Instrs engineMachine img}
  {stop : KernelState → Prop}

private theorem pendingToCut (F : CallerFrame l G stop) {x : State img}
    {f : Sym} {site cont : Nat} {stack : List (Frame KernelData)} {regs}
    (held : F.holds x) (agree : Agrees G.lifting x)
    (pending : PendingCall x l.tid f site cont stack regs) (replies : ReplyEvery G.knows l.tid x)
    {b : Nat} (room : F.expiryBudget ≤ b) (rest : ∀ answers z u, (linuxUserVM img G.knows).step x (.reply answers) = .next z [] →
      Running z l.tid u → F.holds z → Agrees G.lifting z → OnlyTask z.machine l.tid →
      ToCut l stop z.machine b) : ToCut l stop x.machine (b+1) := by
  by_cases done_ : stop x.machine
  · exact .finish done_
  obtain ⟨answers, z, enabled⟩ := replies.some
  apply ToCut.turn (F.safe held) (F.replyAdvance held done_ enabled)
    (facts := F.pendingFacts held done_ pending)
  intro d passive
  rcases pending.any agree d with rej | ⟨rfl, sched⟩ | ⟨a, rfl⟩ |
      ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact .inl (.inl (step_reject.mp rej))
  · exact .inl (.inr ⟨_, rfl, (step_next sched).1⟩)
  · rcases replies.every a with rej | ⟨y, u, go, run, only, _⟩
    · exact .inl (.inl (step_reject.mp rej))
    exact .inr ⟨_, (step_next go).1, F.observe held done_ go,
      rest a y u go run (F.kept held done_ go) (agree.of_step G.runRule go) only⟩
  all_goals first | exact F.environment held trivial room | exact passive.elim

/-- Reflect every ordinary instruction and both halves of every syscall. The endpoint handler
    spends its own fixed reserve on the final RET or the verified fatal continuation. -/
theorem callStepsToCut (F : CallerFrame l G stop) {α : Type} {obs : KernelState → Decision → List α}
    {keep : (KernelData → Prop) → Prop} {Q : List α → Thread KernelData → Prop}
    {n suffix : Nat} {acc : List α} {u : Thread KernelData}
    (walk : CallSteps G.lifting l.tid obs keep Q n acc u) {x : State img}
    (held : F.holds x) (agree : Agrees G.lifting x) (run : Running x l.tid u)
    (alone : OnlyTask x.machine l.tid)
    (room : F.expiryBudget ≤ suffix)
    (endAt : ∀ y acc v, F.holds y → Agrees G.lifting y → Running y l.tid v →
      OnlyTask y.machine l.tid → Q acc v → ToCut l stop y.machine suffix) :
    ToCut l stop x.machine (suffix+n) := by
  induction walk generalizing x with
  | stop h => exact (endAt _ _ _ held agree run alone h).weaken (by omega)
  | step hs _ ih => exact F.instruction (Nat.le_trans room (Nat.le_add_right _ _)) held agree run alone hs fun _ hh ha hr ho => ih hh ha hr ho
  | @call n acc th args m f fn site cont st pred keep inst syscall ready reply tail ih =>
    by_cases done_ : stop x.machine
    · exact .finish done_
    obtain ⟨_, enabled, _⟩ := agree.run_call G run inst syscall {}
    apply ToCut.turn (F.safe held) (advanceOfProductive (step_next enabled).1 rfl)
      (facts := StateFacts.of_running agree run)
    intro d passive
    rcases agree.lone_call G run alone inst syscall d with rejected | ⟨rfl, sched⟩ |
      ⟨i, y, rfl, go, ag, only, phase, regs, pending, number, live⟩ |
      ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact .inl (.inl (step_reject.mp rejected))
    · exact .inl (.inr ⟨_, rfl, (step_next sched).1⟩)
    · have store : th.cursor.store = x.machine.external := by
        obtain ⟨task, ht, hu⟩ := run.user
        exact ((agree.tasks l.tid _ run.position).user ht hu).2.2.2.2.2
      have atCall : CallAt G.lifting l.tid args fn f site cont st pred y regs x.machine.external :=
        ⟨ag, pending, number, live, only, store ▸ ready, phase⟩
      refine .inr ⟨_, (step_next go).1, F.observe held done_ go,
        pendingToCut F (F.kept held done_ go) ag pending (reply _ _ _ atCall) (Nat.le_trans room (Nat.le_add_right _ _)) ?_⟩
      intro ans z u hz hr hh ha ho
      exact ih _ _ _ ans z u atCall hz hr hh ha hr ho
    all_goals first | exact F.environment held trivial (Nat.le_trans room (Nat.le_add_right _ _)) |
      exact passive.elim

/-- A segment containing syscalls may end at an internal cut of a larger native contract. -/
theorem legOfCallSteps {carry : Carry} {a b : Cut} (G : Image.Instrs engineMachine img)
    {α : Type} (obs : KernelState → Decision → List α) (limit suffix : Nat)
    (admits : ∀ s, Here carry l a s →
      ∃ (F : CallerFrame l G (Here carry l b)) (x : State img) (t : Thread KernelData) (n : Nat)
        (Q : List α → Thread KernelData → Prop),
        x.machine = s ∧ F.holds x ∧ Agrees G.lifting x ∧ Running x l.tid t ∧ OnlyTask x.machine l.tid ∧
        n ≤ limit ∧ F.expiryBudget ≤ suffix ∧ CallSteps G.lifting l.tid obs ExpiryKeeps Q n [] t ∧
        ∀ y acc u, F.holds y → Agrees G.lifting y → Running y l.tid u → OnlyTask y.machine l.tid →
          Q acc u → ToCut l (Here carry l b) y.machine suffix) : Leg carry l a b := by
  refine ⟨segmentOfToCut (suffix+limit) ?_⟩
  intro s hs
  obtain ⟨F, x, t, n, Q, rfl, held, ag, hr, only, le, room, steps, ends⟩ := admits s hs
  exact (callStepsToCut F steps held ag hr only room ends).weaken (by omega)

abbrev ReplyHistory (s : KernelState) (d : Decision) : List (KernelState × Decision) := [(s,d)]

def Back (carry : Carry) (l : Launch) (site : Site) (entry t : KernelState) : Prop :=
  Here carry l site.back t ∧ reg t .rsp = reg entry .rsp + 8

/-- Information supplied at one physical call site. The function contract supplies the entire
    body. 'endpoint' only sees a native CallsEnd on the admitted caller's real frame stack. -/
structure Admission (carry : Carry) (l : Launch) (site : Site) (G : Image.Instrs engineMachine img)
    (f : Sym) {mayFault : Bool} (S : CallsSpec mayFault) (limit suffix : Nat) (s : KernelState) where
  context : S.Ctx
  args : CFG.Values Value Reg.count
  stack : List (Frame KernelData)
  small : S.size context ≤ limit
  pre : S.pre context args s.external
  only : TaskAlone s.external l.tid
  frame : CallerFrame l G (Back carry l site s)
  timerRoom : frame.expiryBudget ≤ suffix
  vm : State img
  machine : vm.machine = s
  held : frame.holds vm
  agree : Agrees G.lifting vm
  entered : ∀ t, Thread.enterFn img f args s.external stack = some t → Running vm l.tid t
  endpoint : ∀ y acc t, frame.holds y → Agrees G.lifting y → Running y l.tid t → OnlyTask y.machine l.tid →
    CallsEnd (K := G.knows) img S context stack l.tid ReplyHistory [] acc t →
    ToCut l (Back carry l site s) y.machine suffix

theorem rowOfSatisfiesCalls {carry : Carry} {site : Site} (G : Image.Instrs engineMachine img)
    {f : Sym} {mayFault : Bool} {S : CallsSpec mayFault} (verified : SatisfiesCalls img f S)
    (limit suffix : Nat) (admits : ∀ s, Here carry l site.entry s → Word s (reg s .rsp) 8 site.back.pc.toNat →
      Nonempty (Admission carry l site G f S limit suffix s)) : SatisfiesCallsAt carry l site := by
  obtain ⟨n, budget⟩ := verified limit
  refine ⟨suffix+n, fun s hs back => ?_⟩
  obtain ⟨a⟩ := admits s hs back
  obtain ⟨t, entry, segment⟩ := budget a.context a.args s.external a.small a.pre a.stack
  obtain ⟨inv, progress, _, initial⟩ :=
    segment G.knows G.lifting l.tid hs.1.1.current a.only _ ReplyHistory []
  have walk := progress.callSteps n [] t initial
  have alone : OnlyTask a.vm.machine l.tid := by
    rw [a.machine]
    exact a.only.onlyTask
  have physical := callStepsToCut a.frame walk a.held a.agree (a.entered t entry) alone a.timerRoom a.endpoint
  refine ⟨segmentOfToCut (suffix+n) (fun y (hy : y = s) => ?_), Nat.le_refl _⟩
  rw [a.machine] at physical
  exact hy ▸ physical

/-- Execute the contract's final machine RET and use the caller's normal-return post. -/
theorem returnToCut (F : CallerFrame l G stop) {x : State img} {u v : Thread KernelData}
    {st : List (Frame KernelData)} {out : CFG.Output Value KernelData Reg.count}
    (held : F.holds x) (ag : Agrees G.lifting x) (run : Running x l.tid u) (only : OnlyTask x.machine l.tid)
    (ret : ReturnThread img st out u) (back : Thread.ret img st out = .next v)
    (normal : ∀ y, F.holds y → Agrees G.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      stop y.machine) : ToCut l stop x.machine (F.expiryBudget+1) :=
  F.instruction (Nat.le_refl _) held ag run only (ret.step.trans back) fun y hh ha hr ho => .finish (normal y hh ha hr ho)

end ProvableZdr.Llama2c.Composition.CallLegs

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM X86Proofs.VM ProvableZdr.Spec

def NativeCallAt (carry : Carry) (l : Launch) (site : Site) : Prop :=
  ∃ (G : Image.Instrs engineMachine Llama2c.Img.image) (mayFault : Bool) (spec : CallsSpec mayFault)
      (limit suffix : Nat), SatisfiesCalls Llama2c.Img.image site.entry.block.1 spec ∧
    ∀ s, Here carry l site.entry s → Word s (reg s .rsp) 8 site.back.pc.toNat →
      Nonempty (CallLegs.Admission carry l site G site.entry.block.1 spec limit suffix s)

theorem NativeCallAt.segment {carry l site} (h : NativeCallAt carry l site) :
    SatisfiesCallsAt carry l site := by
  obtain ⟨G, _, _, limit, suffix, body, admission⟩ := h
  exact CallLegs.rowOfSatisfiesCalls G body limit suffix admission

end ProvableZdr.Llama2c.Composition

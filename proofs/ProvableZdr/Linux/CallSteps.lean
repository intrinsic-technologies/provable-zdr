import LinuxUserProofs.VM.CallSteps

/-!
# A run through calls with a state invariant (upstream request U26)

A copy of lean-x86-proofs' run through calls and its game (`LinuxUserProofs/VM/CallSteps.lean`,
sections "A thread's run through its calls" and "The game": `CallSteps`, `PendingSteps`,
`CallsHold`, `ProcessControl.leadCalls`, `leadCalls_holds`, `leadCalls_unarmed`,
`leadCalls_statement`), with a parameter `Inv : KernelData → Prop` that holds of the kernel data at
every state the game's invariant describes, the running ones included:

- `CallStepsI.step` asks `Inv` of the next thread's store;
- `CallStepsI.call` asks `Inv` of the kernel data at every state where the call is pending as the
  step made it (`CallAt`) and of the store of every thread a reply returns to;
- `CallsHoldI` has `Inv x.machine.external` where the task runs, and `PendingStepsI` gives it where
  the call is pending (`PendingStepsI.inv`);
- so `leadCallsI_inv`: `leadCallsI`'s invariant is `C`'s or `Inv` of the kernel data, and
  `leadCallsAll` (the `unarmed` game over every decision) keeps it on every prefix
  (`leadCallsAll_inv`, through `ProcessControl.toControl` and `Control.trace_ok`).

The proofs are the library's, with the new conjuncts threaded through. `CallStepsI.steps` takes a
preservation of `Inv` by an instruction step; `CallStepsI.steps_backing` gives it for an `Inv` that
ignores the backing store (`thread_step_store`).
-/

namespace ProvableZdr.Linux

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM

/-! ## A thread's run through its calls -/

section Calls

variable {img : Image KernelData} {K : Knows} {α : Type}

/-- **A thread's run through its calls, every reply answered, `Inv` along it.** As `CallSteps`, and
`Inv` holds of the store of every thread an instruction step goes on to, of the kernel data at every
state where a call is pending as its step made it, and of the store of every thread a reply returns
to. -/
inductive CallStepsI (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Keep : (KernelData → Prop) → Prop) (Inv : KernelData → Prop)
    (Q : List α → Thread KernelData → Prop) :
    Nat → List α → Thread KernelData → Prop where
  /-- `Q` holds. -/
  | stop {n : Nat} {acc : List α} {t : Thread KernelData} (h : Q acc t) :
      CallStepsI L tid obs Keep Inv Q n acc t
  /-- An instruction step to a thread whose store meets `Inv`, then the rest. -/
  | step {n : Nat} {acc : List α} {t u : Thread KernelData} (h : t.step img = .next u)
      (inv : Inv u.cursor.store)
      (tail : CallStepsI L tid obs Keep Inv Q n acc u) : CallStepsI L tid obs Keep Inv Q (n + 1) acc t
  /-- A call at a one-`syscall` block, `Inv` at every state where it is pending, every reply
  answered, then the rest from every thread a reply returns to, its store meeting `Inv`. -/
  | call {n : Nat} {acc : List α} {t : Thread KernelData} {args : CFG.Values Value Reg.count}
      {m : KernelData} {f : Sym} {F : Func KernelData} {site cont : Nat}
      {s : List (Frame KernelData)} (P : KernelData → Prop) (keep : Keep P)
      (h : t.step img = .kernel args m (.block f site cont s)) (hsite : SysCall img f F site cont)
      (ready : P t.cursor.store)
      (pend : ∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ → Inv y.machine.external)
      (reply : ∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ → ReplyEvery K tid y)
      (ret : ∀ y regs k₀ answers z u, CallAt L tid args F f site cont s P y regs k₀ →
        (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid u →
        Inv u.cursor.store)
      (tail : ∀ y regs k₀ answers z u, CallAt L tid args F f site cont s P y regs k₀ →
        (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid u →
        CallStepsI L tid obs Keep Inv Q n (acc ++ obs y.machine (.reply answers)) u) :
      CallStepsI L tid obs Keep Inv Q (n + 2) acc t

variable {L : Lifting img K} {tid : Tid} {obs : KernelState → Decision → List α}
  {Keep : (KernelData → Prop) → Prop} {Inv : KernelData → Prop}
  {Q : List α → Thread KernelData → Prop}

/-- A larger count. -/
theorem CallStepsI.mono {n n' : Nat} {acc : List α} {t : Thread KernelData}
    (h : CallStepsI L tid obs Keep Inv Q n acc t) (hn : n ≤ n') :
    CallStepsI L tid obs Keep Inv Q n' acc t := by
  induction h generalizing n' with
  | stop hq => exact .stop hq
  | step hs hinv _ ih =>
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
    exact .step hs hinv (ih (by omega))
  | call P keep hs hsite ready pend reply ret _ ih =>
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 2 := ⟨n' - 2, by omega⟩
    exact .call P keep hs hsite ready pend reply ret fun y regs k₀ answers z u hc hz hr =>
      ih y regs k₀ answers z u hc hz hr (by omega)

/-- Instruction steps, then a run through calls, for an `Inv` every instruction step keeps, from a
thread whose store meets it. -/
theorem CallStepsI.steps
    (hInv : ∀ a b : Thread KernelData, a.step img = .next b → Inv a.cursor.store →
      Inv b.cursor.store)
    {k n : Nat} {acc : List α} {t u : Thread KernelData}
    (hs : StepsN img k t u) (ht : Inv t.cursor.store)
    (h : CallStepsI L tid obs Keep Inv Q n acc u) :
    CallStepsI L tid obs Keep Inv Q (k + n) acc t := by
  induction hs with
  | zero => simpa using h
  | @succ k a b c hstep _ ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega]
    have hb := hInv a b hstep ht
    exact .step hstep hb (ih hb h)

/-- **Instruction steps, then a run through calls, for an `Inv` that ignores the backing store**
(an instruction step changes at most it: `thread_step_store`). -/
theorem CallStepsI.steps_backing
    (hInv : ∀ k (b : BackingStore), Inv k → Inv { k with backing := b })
    {k n : Nat} {acc : List α} {t u : Thread KernelData}
    (hs : StepsN img k t u) (ht : Inv t.cursor.store)
    (h : CallStepsI L tid obs Keep Inv Q n acc u) :
    CallStepsI L tid obs Keep Inv Q (k + n) acc t :=
  CallStepsI.steps (fun a b hstep ha => by
    rw [thread_step_store hstep]; exact hInv _ _ ha) hs ht h

/-- A weaker end. -/
theorem CallStepsI.imp {Q' : List α → Thread KernelData → Prop} {n : Nat} {acc : List α}
    {t : Thread KernelData} (h : CallStepsI L tid obs Keep Inv Q n acc t)
    (hQ : ∀ acc u, Q acc u → Q' acc u) : CallStepsI L tid obs Keep Inv Q' n acc t := by
  induction h with
  | stop hq => exact .stop (hQ _ _ hq)
  | step hs hinv _ ih => exact .step hs hinv ih
  | call P keep hs hsite ready pend reply ret _ ih =>
    exact .call P keep hs hsite ready pend reply ret ih

/-- **One segment, then another.** A run through calls to threads from which another run through
calls, within `m`, reaches `Q'`: a run to `Q'` within `n + m`. -/
theorem CallStepsI.bind {Q' : List α → Thread KernelData → Prop} {n m : Nat} {acc : List α}
    {t : Thread KernelData} (h : CallStepsI L tid obs Keep Inv Q n acc t)
    (hQ : ∀ acc u, Q acc u → CallStepsI L tid obs Keep Inv Q' m acc u) :
    CallStepsI L tid obs Keep Inv Q' (n + m) acc t := by
  induction h with
  | stop hq => exact (hQ _ _ hq).mono (by omega)
  | @step n' _ _ _ hs hinv _ ih =>
    rw [show n' + 1 + m = (n' + m) + 1 by omega]
    exact .step hs hinv ih
  | @call n' _ _ _ _ _ _ _ _ _ P keep hs hsite ready pend reply ret _ ih =>
    rw [show n' + 2 + m = (n' + m) + 2 by omega]
    exact .call P keep hs hsite ready pend reply ret ih

/-- **A call from one characterization of every reply.** As `CallStepsI.call`, from `Inv` at every
state `CallAt` describes and a single statement at each: some reply goes on, and every reply is
rejected or returns to a running thread, the armed count not raised and the processes kept, its
store meeting `Inv`, from which the run goes on. -/
theorem CallStepsI.call_of {n : Nat} {acc : List α} {t : Thread KernelData}
    {args : CFG.Values Value Reg.count} {m : KernelData} {f : Sym} {F : Func KernelData}
    {site cont : Nat} {s : List (Frame KernelData)} (P : KernelData → Prop) (keep : Keep P)
    (h : t.step img = .kernel args m (.block f site cont s)) (hsite : SysCall img f F site cont)
    (ready : P t.cursor.store)
    (hpend : ∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ → Inv y.machine.external)
    (hreply : ∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ →
      (∃ answers z, (linuxUserVM img K).step y (.reply answers) = .next z []) ∧
      ∀ answers, (linuxUserVM img K).step y (.reply answers) = .reject ∨
        ∃ z u, (linuxUserVM img K).step y (.reply answers) = .next z [] ∧ Running z tid u ∧
          OnlyTask z.machine tid ∧ armedCount z.machine.external ≤ armedCount y.machine.external ∧
          z.machine.external.processes = y.machine.external.processes ∧ Inv u.cursor.store ∧
          CallStepsI L tid obs Keep Inv Q n (acc ++ obs y.machine (.reply answers)) u) :
    CallStepsI L tid obs Keep Inv Q (n + 2) acc t := by
  refine .call P keep h hsite ready hpend
    (fun y regs k₀ hc => ⟨(hreply y regs k₀ hc).1, fun answers => ?_⟩)
    (fun y regs k₀ answers z u hc hz hr => ?_)
    (fun y regs k₀ answers z u hc hz hr => ?_)
  · rcases (hreply y regs k₀ hc).2 answers with hr | ⟨z, u, hz, hrun, halone, harmed, hkept, -⟩
    · exact .inl hr
    · exact .inr ⟨z, u, hz, hrun, halone, harmed, hkept⟩
  · rcases (hreply y regs k₀ hc).2 answers with hrej | ⟨z', u', hz', hrun', -, -, -, hinv, -⟩
    · rw [hrej] at hz; cases hz
    · rw [hz] at hz'
      cases hz'
      rwa [hr.thread_eq hrun']
  · rcases (hreply y regs k₀ hc).2 answers with hrej | ⟨z', u', hz', hrun', -, -, -, -, hsteps⟩
    · rw [hrej] at hz; cases hz
    · rw [hz] at hz'
      cases hz'
      rwa [hr.thread_eq hrun']

/-- A running task's thread's store is the kernel data, at an agreeing state. -/
theorem Running.store_eq {x : State img} {th : Thread KernelData} (ha : Agrees L x)
    (hrun : Running x tid th) : th.cursor.store = x.machine.external := by
  obtain ⟨task, htask, huser⟩ := hrun.user
  exact ((ha.tasks tid _ hrun.position).user htask huser).2.2.2.2.2

end Calls

/-! ## The game -/

section Game

variable {img : Image KernelData} {K : Knows} {α : Type}

/-- **A call pending as a `CallStepsI` call made it**, the run going on within `n` after the reply:
`x` is a state the call's `CallAt` describes, whose readiness `Keep` allows, and the call's four
clauses (`Inv` at every such state, every reply answered, `Inv` at every thread a reply returns to,
and the run from it) at every such state. -/
def PendingStepsI (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Keep : (KernelData → Prop) → Prop) (Inv : KernelData → Prop)
    (Q : List α → Thread KernelData → Prop) (n : Nat) (acc : List α) (x : State img) : Prop :=
  ∃ (args : CFG.Values Value Reg.count) (F : Func KernelData) (f : Sym) (site cont : Nat)
    (s : List (Frame KernelData)) (P : KernelData → Prop) (regs : CFG.Values Value Reg.count)
    (k₀ : KernelData), Keep P ∧ CallAt L tid args F f site cont s P x regs k₀ ∧
    (∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ → Inv y.machine.external) ∧
    (∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ → ReplyEvery K tid y) ∧
    (∀ y regs k₀ answers z u, CallAt L tid args F f site cont s P y regs k₀ →
      (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid u →
      Inv u.cursor.store) ∧
    ∀ y regs k₀ answers z u, CallAt L tid args F f site cont s P y regs k₀ →
      (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid u →
      CallStepsI L tid obs Keep Inv Q n (acc ++ obs y.machine (.reply answers)) u

/-- Where a call is pending as a `CallStepsI` call made it, the kernel data meets `Inv`. -/
theorem PendingStepsI.inv {L : Lifting img K} {tid : Tid} {obs : KernelState → Decision → List α}
    {Keep : (KernelData → Prop) → Prop} {Inv : KernelData → Prop}
    {Q : List α → Thread KernelData → Prop} {n : Nat} {acc : List α} {x : State img}
    (h : PendingStepsI L tid obs Keep Inv Q n acc x) : Inv x.machine.external := by
  obtain ⟨args, F, f, site, cont, s, P, regs, k₀, -, hcall, hpend, -⟩ := h
  exact hpend x regs k₀ hcall

/-- **The segment's part of `leadCallsI`'s invariant**, at budget `b`: as `CallsHold`, and where the
task runs, the kernel data meets `Inv` (where a call is pending, `PendingStepsI.inv`). -/
def CallsHoldI (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Keep : (KernelData → Prop) → Prop) (Inv : KernelData → Prop)
    (Q : Nat → List α → Thread KernelData → Prop)
    (x : State img) (acc : List α) (b : Nat) : Prop :=
  NoExternalZombie x.machine.external ∧
  ((∃ th n, Running x tid th ∧ OnlyTask x.machine tid ∧ Inv x.machine.external ∧ n ≤ b ∧
    CallStepsI L tid obs Keep Inv (Q (b - n)) n acc th) ∨
  ∃ n, n + 1 ≤ b ∧ PendingStepsI L tid obs Keep Inv (Q (b - (n + 1))) n acc x)

variable (G : Image.Instrs engineMachine img) {obs : KernelState → Decision → List α}

/-- **A run through calls, `Inv` along it, then a game.** As `ProcessControl.leadCalls`, over
`CallStepsI`: its invariant is `C`'s or the run's (`CallsHoldI`). -/
def leadCallsI (C : ProcessControl G.lifting programDecision obs) (tid : Tid)
    (Keep : (KernelData → Prop) → Prop) (Inv : KernelData → Prop)
    (Q : List Event → Nat → List α → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = []) :
    ProcessControl G.lifting programDecision obs where
  Holds x evs acc b := C.Holds x evs acc b ∨ CallsHoldI G.lifting tid obs Keep Inv (Q evs) x acc b
  Done := C.Done
  step x evs acc b d ha hx hd := by
    rcases hx with hc | ⟨hzombies, ⟨th, n, hrun, halone, hinvx, hn, hsteps⟩ |
      ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep, hcall, hpend, hreply, hret, htail⟩⟩
    · exact StepOk.mono (C.step x evs acc b d ha hc hd) fun _ _ _ _ h => .inl h
    · cases hsteps with
      | stop hq =>
        exact StepOk.budget (StepOk.mono (C.step x evs acc (b - n) d ha
          (hterminal x evs acc (b - n) th ha hrun halone hq) hd) fun _ _ _ _ h => .inl h)
          (Nat.sub_le b n)
      | @step n' _ _ th' hs hinv' hrest =>
        unfold DecisionSemantics.StepOk
        rcases ha.lone_running G hrun halone hs d with hrej | ⟨rfl, hvm⟩ |
          ⟨inputs, y, rfl, hvm, hrun', hy, halone', same⟩ | ⟨file, answers, rfl, -⟩ |
          ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
        · rw [hrej]; trivial
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hschedObs]
          exact ⟨b, .inr ⟨hzombies, .inl ⟨th, n' + 1, hrun, halone, hinvx, hn,
            .step hs hinv' hrest⟩⟩, by simp [costOf, productive]⟩
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hrunObs]
          refine ⟨b - 1, .inr ⟨hzombies.of_processes same.processes,
            .inl ⟨th', n', hrun', halone', Running.store_eq hy hrun' ▸ hinv', by omega, ?_⟩⟩,
            by simp only [costOf, productive, ↓reduceIte]; omega⟩
          rwa [show b - 1 - n' = b - (n' + 1) by omega]
        · exact hd.elim
        · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)]; trivial
        · exact hd.elim
        · exact hd.elim
      | @call n' _ _ args m f F site cont s P keep hs hsite ready pend reply ret tail =>
        unfold DecisionSemantics.StepOk
        rcases ha.lone_call G hrun halone hs hsite d with hrej | ⟨rfl, hvm⟩ |
          ⟨inputs, y, rfl, hvm, hy, halone', hphase, regs, hp, hnum, hlive⟩ |
          ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
        · rw [hrej]; trivial
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hschedObs]
          exact ⟨b, .inr ⟨hzombies, .inl ⟨th, n' + 2, hrun, halone, hinvx, hn,
            .call P keep hs hsite ready pend reply ret tail⟩⟩, by simp [costOf, productive]⟩
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hrunObs]
          have hstore : th.cursor.store = x.machine.external := Running.store_eq ha hrun
          have hc : CallAt G.lifting tid args F f site cont s P y regs x.machine.external :=
            ⟨hy, hp, hnum, hlive, halone', hstore ▸ ready, hphase⟩
          refine ⟨b - 1, .inr ⟨hzombies.of_processes hphase.processes,
            .inr ⟨n', by omega, args, F, f, site, cont, s, P, regs,
            x.machine.external, keep, hc, pend, reply, ret,
            fun y' regs' k₀' answers z u hc' hz hr => ?_⟩⟩,
            by simp only [costOf, productive, ↓reduceIte]; omega⟩
          rw [show b - 1 - (n' + 1) = b - (n' + 2) by omega]
          exact tail y' regs' k₀' answers z u hc' hz hr
        · exact hd.elim
        · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)]; trivial
        · exact hd.elim
        · exact hd.elim
    · unfold DecisionSemantics.StepOk
      rcases hcall.pending.any hcall.agrees d with hrej | ⟨rfl, hvm⟩ | ⟨answers, rfl⟩ |
        ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [hrej]; trivial
      · rw [hvm]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
          hschedObs]
        exact ⟨b, .inr ⟨hzombies, .inr ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep,
          hcall, hpend, hreply, hret, htail⟩⟩, by simp [costOf, productive]⟩
      · rcases (hreply x regs k₀ hcall).every answers with hrej |
          ⟨z, u, hz, hrun, halone, -, hprocesses⟩
        · rw [hrej]; trivial
        · rw [hz]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          have hzinv : Inv z.machine.external :=
            Running.store_eq (Agrees.of_step G.runRule hcall.agrees hz) hrun ▸
              hret x regs k₀ answers z u hcall hz hrun
          refine ⟨b - 1, .inr ⟨hzombies.of_processes hprocesses,
            .inl ⟨u, n, hrun, halone, hzinv, by omega, ?_⟩⟩,
            by simp only [costOf, productive, ↓reduceIte]; omega⟩
          rw [show b - 1 - n = b - (n + 1) by omega]
          exact htail x regs k₀ answers z u hcall hz hrun
      · exact hd.elim
      · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)]; trivial
      · exact hd.elim
      · exact hd.elim
  advance x evs acc b ha hx := by
    rcases hx with hc | ⟨-, ⟨th, n, hrun, halone, -, hn, hsteps⟩ |
      ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep, hcall, -, hreply, -, htail⟩⟩
    · exact C.advance _ _ _ _ ha hc
    · cases hsteps with
      | stop hq => exact C.advance _ _ _ _ ha (hterminal x evs acc _ th ha hrun halone hq)
      | step hs _ _ =>
        obtain ⟨y, hvm, -, -⟩ := G.run_step hs ha hrun {}
        exact DecisionSemantics.advancesFrom_step _ _ _ (d := .run {}) trivial hvm (.inl rfl)
      | call P keep hs hsite =>
        obtain ⟨y, hvm, -⟩ := ha.run_call G hrun hs hsite {}
        exact DecisionSemantics.advancesFrom_step _ _ _ (d := .run {}) trivial hvm (.inl rfl)
    · obtain ⟨answers, z, hz⟩ := (hreply x regs k₀ hcall).some
      exact DecisionSemantics.advancesFrom_step _ _ _ (d := .reply answers) trivial hz (.inl rfl)

section LeadCallsI

variable {C : ProcessControl G.lifting programDecision obs} {tid : Tid}
  {Keep : (KernelData → Prop) → Prop} {Inv : KernelData → Prop}
  {Q : List Event → Nat → List α → Thread KernelData → Prop}
  {hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
    OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b}
  {hrunObs : ∀ s inputs, obs s (.run inputs) = []}
  {hschedObs : ∀ s t, obs s (.schedule t) = []}

/-- **Where the run starts.** As `ProcessControl.leadCalls_holds`, the kernel data meeting `Inv`. -/
theorem leadCallsI_holds {x : State img} {evs : List Event} {acc : List α}
    {b n : Nat} {th : Thread KernelData} (hrun : Running x tid th) (halone : OnlyTask x.machine tid)
    (hzombies : NoExternalZombie x.machine.external) (hinv : Inv x.machine.external)
    (h : CallStepsI G.lifting tid obs Keep Inv (Q evs b) n acc th) :
    (leadCallsI G C tid Keep Inv Q hterminal hrunObs hschedObs).Holds x evs acc (b + n) :=
  .inr ⟨hzombies, .inl ⟨th, n, hrun, halone, hinv, by omega, by rwa [Nat.add_sub_cancel]⟩⟩

/-- **`Inv` along the run.** Where `leadCallsI`'s invariant holds, `C`'s does or the kernel data
meets `Inv`. -/
theorem leadCallsI_inv {x : State img} {evs : List Event} {acc : List α} {b : Nat}
    (h : (leadCallsI G C tid Keep Inv Q hterminal hrunObs hschedObs).Holds x evs acc b) :
    C.Holds x evs acc b ∨ Inv x.machine.external := by
  rcases h with hc | ⟨-, ⟨th, n, -, -, hinv, -⟩ | ⟨n, -, hpending⟩⟩
  · exact .inl hc
  · exact .inr hinv
  · exact .inr (PendingStepsI.inv hpending)

/-- **No armed timer along the run.** As `ProcessControl.leadCalls_unarmed`. -/
theorem leadCallsI_unarmed
    (hkeep : ∀ x evs acc b d y events, Agrees G.lifting x → C.Holds x evs acc b →
      NoArmedTimer x.machine.external → programDecision d →
      (linuxUserVM img G.knows).step x d = .next y events → NoArmedTimer y.machine.external) :
    ∀ x evs acc b d y events, Agrees G.lifting x →
      (leadCallsI G C tid Keep Inv Q hterminal hrunObs hschedObs).Holds x evs acc b →
      NoArmedTimer x.machine.external → programDecision d →
      (linuxUserVM img G.knows).step x d = .next y events → NoArmedTimer y.machine.external := by
  intro x evs acc b d y events ha hx hnone hd hstep
  rcases hx with hc | ⟨hzombies, ⟨th, n, hrun, halone, -, hn, hsteps⟩ |
    ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep', hcall, -, hreply, -, htail⟩⟩
  · exact hkeep x evs acc b d y events ha hc hnone hd hstep
  · cases hsteps with
    | stop hq =>
      exact hkeep x evs acc _ d y events ha (hterminal x evs acc _ th ha hrun halone hq) hnone hd
        hstep
    | step hs _ _ =>
      rcases ha.lone_running G hrun halone hs d with hrej | ⟨-, hvm⟩ |
        ⟨inputs, z, rfl, hvm, -, -, -, same⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ |
        ⟨_, rfl, -⟩
      · rw [hrej] at hstep; cases hstep
      · rw [hvm] at hstep; cases hstep; exact hnone
      · rw [hvm] at hstep; cases hstep; exact hnone.of_openFiles same.openFiles
      · exact hd.elim
      · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)] at hstep; cases hstep
      · exact hd.elim
      · exact hd.elim
    | call P keep hs hsite =>
      rcases ha.lone_call G hrun halone hs hsite d with hrej | ⟨-, hvm⟩ |
        ⟨inputs, z, rfl, hvm, -, -, hphase, -⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ |
        ⟨_, rfl, -⟩
      · rw [hrej] at hstep; cases hstep
      · rw [hvm] at hstep; cases hstep; exact hnone
      · rw [hvm] at hstep; cases hstep; exact hphase.noArmedTimer hnone
      · exact hd.elim
      · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)] at hstep; cases hstep
      · exact hd.elim
      · exact hd.elim
  · rcases hcall.pending.any hcall.agrees d with hrej | ⟨-, hvm⟩ | ⟨answers, rfl⟩ |
      ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
    · rw [hrej] at hstep; cases hstep
    · rw [hvm] at hstep; cases hstep; exact hnone
    · rcases (hreply x regs k₀ hcall).every answers with hrej | ⟨z, u, hz, -, -, harmed, -⟩
      · rw [hrej] at hstep; cases hstep
      · rw [hz] at hstep
        cases hstep
        exact noArmedTimer_of_armedCount (by have := armedCount_eq_zero hnone; omega)
    · exact hd.elim
    · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)] at hstep; cases hstep
    · exact hd.elim
    · exact hd.elim

end LeadCallsI

/-- **The game over the decisions without outside pipe-end actions.** `leadCallsI`, with network
events rejected, no timer armed, and `C`'s decisions keeping none armed (`ProcessControl.unarmed`,
`leadCallsI_unarmed`, `ProcessControl.withNetwork`): a process control over every decision but
`Decision.externalPipeEnd` (`NoOutsidePipeActions`; the statements assume the outside reader
passive, `Spec.PassiveOutside`), with `C`'s `Done` (`leadCallsAll_done`), whose invariant is `C`'s
or `Inv` of the kernel data (`leadCallsAll_inv`). -/
def leadCallsAll (C : ProcessControl G.lifting programDecision obs) (tid : Tid)
    (Keep : (KernelData → Prop) → Prop) (Inv : KernelData → Prop)
    (Q : List Event → Nat → List α → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (hkeep : ∀ x evs acc b d y events, Agrees G.lifting x → C.Holds x evs acc b →
      NoArmedTimer x.machine.external → programDecision d →
      (linuxUserVM img G.knows).step x d = .next y events → NoArmedTimer y.machine.external)
    (network : (leadCallsI G C tid Keep Inv Q hterminal hrunObs hschedObs).RejectsNetwork) :
    ProcessControl G.lifting NoOutsidePipeActions obs :=
  ((leadCallsI G C tid Keep Inv Q hterminal hrunObs hschedObs).unarmed
    (leadCallsI_unarmed G hkeep)).withNetwork fun x evs acc b ha hx => network x evs acc b ha hx.1

section LeadCallsAll

variable {C : ProcessControl G.lifting programDecision obs} {tid : Tid}
  {Keep : (KernelData → Prop) → Prop} {Inv : KernelData → Prop}
  {Q : List Event → Nat → List α → Thread KernelData → Prop}
  {hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
    OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b}
  {hrunObs : ∀ s inputs, obs s (.run inputs) = []}
  {hschedObs : ∀ s t, obs s (.schedule t) = []}
  {hkeep : ∀ x evs acc b d y events, Agrees G.lifting x → C.Holds x evs acc b →
    NoArmedTimer x.machine.external → programDecision d →
    (linuxUserVM img G.knows).step x d = .next y events → NoArmedTimer y.machine.external}
  {network : (leadCallsI G C tid Keep Inv Q hterminal hrunObs hschedObs).RejectsNetwork}

/-- `leadCallsAll`'s `Done` is `C`'s. -/
theorem leadCallsAll_done :
    (leadCallsAll G C tid Keep Inv Q hterminal hrunObs hschedObs hkeep network).Done = C.Done := rfl

/-- **Where the run starts**, no timer armed: `leadCallsAll` holds with budget `b + n`. -/
theorem leadCallsAll_holds {x : State img} {evs : List Event} {acc : List α}
    {b n : Nat} {th : Thread KernelData} (hrun : Running x tid th) (halone : OnlyTask x.machine tid)
    (hnone : NoArmedTimer x.machine.external) (hzombies : NoExternalZombie x.machine.external)
    (hinv : Inv x.machine.external)
    (h : CallStepsI G.lifting tid obs Keep Inv (Q evs b) n acc th) :
    (leadCallsAll G C tid Keep Inv Q hterminal hrunObs hschedObs hkeep network).Holds x evs acc (b + n) :=
  ⟨leadCallsI_holds G hrun halone hzombies hinv h, hnone⟩

/-- **`Inv` along the game.** Where `leadCallsAll`'s invariant holds, `C`'s does or the kernel data
meets `Inv`. -/
theorem leadCallsAll_inv {x : State img} {evs : List Event} {acc : List α} {b : Nat}
    (h : (leadCallsAll G C tid Keep Inv Q hterminal hrunObs hschedObs hkeep network).Holds x evs acc b) :
    C.Holds x evs acc b ∨ Inv x.machine.external :=
  leadCallsI_inv G h.1

/-- **`Inv` on every prefix.** Along every list of decisions without outside pipe-end actions from an
agreeing state where `leadCallsAll` holds, the VM's trace (`ProcessControl.toControl`,
`Control.trace_ok`), where it has not stopped, is at an agreeing state where `C` holds or the kernel
data meets `Inv`. -/
theorem leadCallsAll_trace {x : State img} {evs : List Event} {acc : List α} {b : Nat}
    (ha : Agrees G.lifting x)
    (hx : (leadCallsAll G C tid Keep Inv Q hterminal hrunObs hschedObs hkeep network).Holds x evs acc b)
    (decisions : List Decision) (hpassive : ∀ d ∈ decisions, NoOutsidePipeActions d)
    (hend : ((linuxUserVM img G.knows).trace exitStops x decisions).ending ≠ .stopped) :
    Agrees G.lifting ((linuxUserVM img G.knows).trace exitStops x decisions).state ∧
      ((∃ b', C.Holds ((linuxUserVM img G.knows).trace exitStops x decisions).state
          (evs ++ ((linuxUserVM img G.knows).trace exitStops x decisions).events)
          (acc ++ (linuxUserVM img G.knows).records exitStops (fun x d => obs x.machine d) x
            decisions) b') ∨
        Inv ((linuxUserVM img G.knows).trace exitStops x decisions).state.machine.external) := by
  obtain ⟨-, -, hholds⟩ := ((leadCallsAll G C tid Keep Inv Q hterminal hrunObs hschedObs
    hkeep network).toControl G.runRule).trace_ok ⟨ha, hx⟩ decisions hpassive
  obtain ⟨b', ⟨hag, hh⟩, -⟩ := hholds hend
  rcases leadCallsAll_inv G (network := network) hh with hc | hinv
  · exact ⟨hag, .inl ⟨b', hc⟩⟩
  · exact ⟨hag, .inr hinv⟩

end LeadCallsAll

/-- **The statements' form, with `Inv` along the calls, network events rejected, no timer armed and
the outside reader passive.** As `ProcessControl.leadCalls_statement`, over `CallStepsI`, the
kernel data meeting `Inv` at the start, for decisions without outside pipe-end actions
(`ProcessControl.statement_allowed`). -/
theorem leadCallsI_statement {C : ProcessControl G.lifting programDecision obs} {tid : Tid}
    (Keep : (KernelData → Prop) → Prop) (Inv : KernelData → Prop)
    (Q : List Event → Nat → List α → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (hkeep : ∀ x evs acc b d y events, Agrees G.lifting x → C.Holds x evs acc b →
      NoArmedTimer x.machine.external → programDecision d →
      (linuxUserVM img G.knows).step x d = .next y events → NoArmedTimer y.machine.external)
    (network : (leadCallsI G C tid Keep Inv Q hterminal hrunObs hschedObs).RejectsNetwork)
    {x : State img} {th : Thread KernelData} {n b : Nat} (ha : Agrees G.lifting x)
    (hrun : Running x tid th) (halone : OnlyTask x.machine tid)
    (hnone : NoArmedTimer x.machine.external) (hzombies : NoExternalZombie x.machine.external)
    (hinv : Inv x.machine.external)
    (h : CallStepsI G.lifting tid obs Keep Inv (Q [] b) n [] th) :
    CanAdvanceFromAllowed x.machine NoOutsidePipeActions ∧
    ∀ decisions : Nat → Decision, (∀ i, NoOutsidePipeActions (decisions i)) → Fair decisions →
      (∀ n, (machine.trace exitStops x.machine (prefixOf decisions n)).ending ≠ .rejected) →
      ∃ n y, (machine.trace exitStops x.machine (prefixOf decisions n)).ending = .stopped ∧
        y.machine = (machine.trace exitStops x.machine (prefixOf decisions n)).state ∧
        Agrees G.lifting y ∧
        C.Done y (machine.trace exitStops x.machine (prefixOf decisions n)).events
          (machine.records exitStops obs x.machine (prefixOf decisions n)) :=
  (leadCallsAll G C tid Keep Inv Q hterminal hrunObs hschedObs hkeep network).statement_allowed
    G.runRule ha (leadCallsAll_holds G (network := network) hrun halone hnone hzombies hinv h)

end Game

end ProvableZdr.Linux

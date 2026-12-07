import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Walk

/-! The game and site cover of one `NullRead.spec` call: strong induction on
    the walk's rank plus the armed timers. The caller supplies a state
    invariant, the per-state facts, and the continuation at the endpoint. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.BuildTokenizer.Machine ProvableZdr.Llama2c
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition.Concrete

/-- A pending call of the NULL-destination read is the callback's `read`/`readv` on the
    FILE's descriptor, open in the current table. -/
theorem NState.reads {tid : Tid} {c : Call} {outer : List (Frame KernelData)} {sp : BitVec 64}
    {t₀ : Thread KernelData} {n acc x} (st : NState tid c outer sp t₀ n acc x) :
    PendingReadOpen x.machine tid := by
  cases st with
  | user _ run =>
    obtain ⟨_, found, user⟩ := run.user
    exact PendingReadOpen.of_user found user
  | pending facts _ call every tail =>
    obtain ⟨z, machine, short⟩ := shortCall call
    obtain ⟨a₀, _, go₀⟩ := (every _ _ _ short).some
    rcases (every _ _ _ short).every a₀ with reject | ⟨back, tb, accepted, runs, only', _, _⟩
    · rw [go₀] at reject; cases reject
    have more := tail _ _ _ _ _ _ short accepted runs
    have factsZ : CallFacts z.machine.external := machine ▸ facts
    obtain ⟨a, env, _, made, _⟩ :=
      nullReply_kernel short.agrees short.pending factsZ accepted runs only' more
    rw [← machine]
    apply PendingReadOpen.of_madeCall made
    rintro - args ⟨harg1, -⟩
    have hfd : (args.arg1.setWidth 32).toNat = env.file.file.descriptor := by
      rw [harg1, env.descriptor, BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
      have limit := a.fd.isLt
      split <;> omega
    rw [hfd]
    exact ⟨_, descriptorFile_of_context short.pending.current env.file.selected
      env.file.file.toDescriptorContext⟩

/-- A `read` or `readv` whose registers meet `ttyArgsOk` meets the completed-call rules. -/
private theorem readCallArgsOk {s : KernelState} {p : Prop} [Decidable p] {args : Syscalls.RawArguments}
    (tty : Spec.Llama2c.ttyArgsOk (if p then 0 else 19) args = true) :
    CallArgsOk s (if p then (0 : BitVec 64) else 19).toNat args := by
  have num : (if p then (0 : BitVec 64) else 19).toNat = if p then 0 else 19 := by split <;> rfl
  rw [num]
  exact CallArgsOk.of_ttyArgsOk tty (by split <;> decide)

/-- A pending call of the NULL-destination read is the callback's `read`/`readv` on the FILE's
    descriptor, with the registers `ttyArgsOk` allows. -/
theorem NState.calls {tid : Tid} {c : Call} {outer : List (Frame KernelData)} {sp : BitVec 64}
    {t₀ : Thread KernelData} {n acc x} (st : NState tid c outer sp t₀ n acc x) :
    PendingCallAllowed x.machine tid := by
  cases st with
  | user _ run =>
    obtain ⟨_, found, user⟩ := run.user
    exact PendingCallAllowed.of_user found user
  | pending facts _ call every tail =>
    obtain ⟨z, machine, short⟩ := shortCall call
    obtain ⟨a₀, _, go₀⟩ := (every _ _ _ short).some
    rcases (every _ _ _ short).every a₀ with reject | ⟨back, tb, accepted, runs, only', _, _⟩
    · rw [go₀] at reject; cases reject
    have more := tail _ _ _ _ _ _ short accepted runs
    have factsZ : CallFacts z.machine.external := machine ▸ facts
    obtain ⟨a, env, _, made, _⟩ :=
      nullReply_kernel short.agrees short.pending factsZ accepted runs only' more
    rw [← machine]
    exact PendingCallAllowed.of_madeCall made fun _ ⟨_, _, _, tty⟩ => readCallArgsOk tty

/-- What the caller provides at every reached state of the call. -/
structure NRun (l : Launch) (dest : Cut) (stop : KernelState → Prop) (b : Nat) (c : Call)
    (outer : List (Frame KernelData)) (sp : BitVec 64) (t₀ : Thread KernelData)
    (I : List Decision → State image → Prop) : Prop where
  safe : ∀ {q n acc x}, NState l.tid c outer sp t₀ n acc x → I q x →
    Safe l.initial x.machine l.tid l.ports
  sites : ∀ {q n acc x}, NState l.tid c outer sp t₀ n acc x → I q x →
    atPrefix l q = x.machine → SiteFacts l q
  observed : ∀ {q n acc x d y}, NState l.tid c outer sp t₀ n acc x → I q x →
    (∀ u, Running x l.tid u → u.step image ≠ .stuck) →
    (linuxUserVM image instrs.knows).step x d = .next y [] → Observed l x.machine d
  keep : ∀ {q n acc x d y k}, NState l.tid c outer sp t₀ n acc x → I q x →
    ¬ NAtEnd l.tid c outer sp t₀ acc x → atPrefix l q = x.machine →
    (linuxUserVM image instrs.knows).step x d = .next y [] →
    NState l.tid c outer sp t₀ k (replyAfter acc x.machine d) y → I (q ++ [d]) y
  finish : ∀ {q acc x}, NAtEnd l.tid c outer sp t₀ acc x → I q x →
    (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = x.machine →
    IndexedToCut l dest stop q x.machine (b + 1 + armedCount x.machine.external)

namespace NRun
variable {l : Launch} {dest : Cut} {stop : KernelState → Prop} {b : Nat} {c : Call}
  {outer : List (Frame KernelData)} {sp : BitVec 64} {t₀ : Thread KernelData}
  {I : List Decision → State image → Prop}

private theorem game (r : NRun l dest stop b c outer sp t₀ I) {cost q n acc x}
    (st : NState l.tid c outer sp t₀ n acc x) (inv : I q x)
    (ex : (Ladder.trace P l.initial q).ending = .exhausted) (at_ : atPrefix l q = x.machine)
    (eqn : cost = n + armedCount x.machine.external) : ToCut l stop x.machine (b + cost) := by
  induction cost using Nat.strongRecOn generalizing q n acc x with
  | ind cost ih =>
    have positive := st.positive
    by_cases fin : NAtEnd l.tid c outer sp t₀ acc x
    · exact (r.finish fin inv ex at_).game.weaken (by omega)
    rcases st.motion with fin' | ⟨advance, noStuck, next⟩
    · exact (fin fin').elim
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cost ≠ 0)
    show ToCut l stop x.machine ((b + k) + 1)
    apply ToCut.turn (r.safe st inv) advance (facts := by
      have reads := st.reads
      have calls := st.calls
      cases st with
      | user ag run => exact StateFacts.of_running ag run
      | pending _ _ call => exact StateFacts.of_pendingCall_reads call.pending reads calls)
    intro d passive
    rcases next d passive with rej | ⟨u, rfl, go⟩ | ⟨y, k', go, st', less⟩
    · exact .inl (.inl rej)
    · exact .inl (.inr ⟨u, rfl, (step_next go).1⟩)
    · have path := rowPrefixNext ex (at_.symm ▸ (step_next go).1)
      exact .inr ⟨_, (step_next go).1, r.observed st inv noStuck go,
        (ih _ (by omega) st' (r.keep st inv fin at_ go st') path.1 path.2 rfl).weaken (by omega)⟩

private theorem cover (r : NRun l dest stop b c outer sp t₀ I) {q n acc x}
    (st : NState l.tid c outer sp t₀ n acc x) (inv : I q x)
    (ex : (Ladder.trace P l.initial q).ending = .exhausted) (at_ : atPrefix l q = x.machine) :
    SitesFrom l dest q := by
  intro tail
  induction tail generalizing q n acc x with
  | nil => intro _; exact .inl (by simpa only [List.append_nil] using r.sites st inv at_)
  | cons d tail ih =>
    intro exhausted
    by_cases fin : NAtEnd l.tid c outer sp t₀ acc x
    · exact (r.finish fin inv ex at_).sites (d :: tail) exhausted
    rcases st.motion with fin' | ⟨_, _, next⟩
    · exact (fin fin').elim
    have rest : (Ladder.trace P l.initial ((q ++ [d]) ++ tail)).ending = .exhausted := by
      simpa only [List.append_assoc, List.singleton_append] using exhausted
    have covered : SiteFacts l ((q ++ [d]) ++ tail) ∨ ∃ front more, tail = front ++ more ∧
        SiteBoundary l dest ((q ++ [d]) ++ front) := by
      rcases next d (passive_of_exhausted P l.initial _ exhausted d (by simp)) with rej | ⟨u, rfl, go⟩ | ⟨y, k', go, st', _⟩
      · obtain ⟨_, _, accepted, _⟩ := prefixSuccessor exhausted
        rw [at_, rej] at accepted
        cases accepted
      · have path := rowPrefixNext ex (at_.symm ▸ (step_next go).1)
        exact ih st (r.keep st inv fin at_ go (by simpa only [replyAfter] using st)) path.1 (path.2.trans at_) rest
      · have path := rowPrefixNext ex (at_.symm ▸ (step_next go).1)
        exact ih st' (r.keep st inv fin at_ go st') path.1 path.2 rest
    rcases covered with facts | ⟨front, more, rfl, boundary⟩
    · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using facts)
    · exact .inr ⟨d :: front, more, rfl, by simpa only [List.append_assoc, List.singleton_append] using boundary⟩

/-- The call's indexed continuation from any reached state. -/
theorem toCut (r : NRun l dest stop b c outer sp t₀ I) {q n acc x}
    (st : NState l.tid c outer sp t₀ n acc x) (inv : I q x)
    (ex : (Ladder.trace P l.initial q).ending = .exhausted) (at_ : atPrefix l q = x.machine) :
    IndexedToCut l dest stop q x.machine (b + (n + armedCount x.machine.external)) :=
  ⟨r.game st inv ex at_ rfl, r.cover st inv ex at_⟩

end NRun

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

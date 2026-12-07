import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkOpenRead

/-! # N1 `open`: the handler run does not read the socket table

`Lifts S m`: `m` runs on a context whose kernel has the socket table `S` as on the original
context. The resources, the path check and the stack-growth check lift. `AgreeAt S c m n`: what
`m` returns on `c` with the table `S`, `n` returns on `c`, leaving the same answers; a stack
growth `m` asks for, `n` asks for too. A read-only `open` and its stack retries agree. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkOpen
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.FileTable

/-- `m` on the kernel with the socket table `S` runs as on the original kernel. -/
def Lifts (S : SocketTable) {α : Type} (m : SysM α) : Prop :=
  ∀ c, m.run (lift S c) = (m.run c).map (fun p => (p.1, lift S p.2))

namespace Lifts

variable {S : SocketTable} {α β : Type}

protected theorem pure (a : α) : Lifts S (pure a : SysM α) := fun _ => rfl

protected theorem throw (e : Stop) : Lifts S (throw e : SysM α) := fun _ => rfl

protected theorem bind {m : SysM α} {f : α → SysM β} (hm : Lifts S m) (hf : ∀ a, Lifts S (f a)) :
    Lifts S (m >>= f) := by
  intro c
  simp only [StateT.run_bind]
  rw [hm c]
  cases m.run c with
  | error e => rfl
  | ok p => exact hf p.1 p.2

protected theorem get_bind {f : Context → SysM α} (same : ∀ c, f (lift S c) = f c)
    (each : ∀ c, Lifts S (f c)) : Lifts S (get >>= f) := by
  intro c
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [same c]
  exact each c c

protected theorem modify {g : Context → Context} (h : ∀ c, g (lift S c) = lift S (g c)) :
    Lifts S (modify g) := by
  intro c
  show Except.ok ((), g (lift S c)) = Except.ok ((), lift S (g c))
  rw [h]

protected theorem readAnswer : Lifts S readAnswer := by
  intro c
  rcases c with ⟨k, answers, events, growths, cpu⟩
  cases answers <;> rfl

protected theorem readSucceedsOr (e : Errno) : Lifts S (readSucceedsOr e) := by
  unfold LinuxUser.Syscalls.readSucceedsOr
  refine Lifts.bind Lifts.readAnswer fun a => ?_
  split <;> first | exact Lifts.pure _ | exact Lifts.throw _

protected theorem liftRequire (x : Except MissingFact α) : Lifts S (liftRequire x) := by
  cases x <;> first | exact Lifts.pure _ | exact Lifts.throw _

protected theorem require (r : LinuxUser.Recorded α) (f : MissingFact) : Lifts S (r.require f) :=
  Lifts.liftRequire _

end Lifts

/-- Close `Lifts` goals of reads, throws, failed-growth updates and branches. -/
macro "lifts_auto" : tactic => `(tactic| repeat' first
  | with_reducible exact Lifts.pure _
  | with_reducible exact Lifts.throw _
  | with_reducible exact Lifts.readAnswer
  | with_reducible exact Lifts.readSucceedsOr _
  | with_reducible exact Lifts.liftRequire _
  | (with_reducible refine Lifts.get_bind ?_ fun _ => ?_
     intro _; rfl)
  | (with_reducible refine Lifts.modify ?_
     intro _; rfl)
  | (with_reducible refine Lifts.bind ?_ fun _ => ?_)
  | dsimp only
  | split)

section Reads

variable {S : SocketTable}

theorem lifts_currentTask : Lifts S getCurrentTask := by
  unfold getCurrentTask; lifts_auto

theorem lifts_process : Lifts S getProcess := by
  unfold getProcess; lifts_auto

theorem lifts_space : Lifts S getAddressSpace := by
  unfold getAddressSpace; lifts_auto

theorem lifts_fileTable : Lifts S getFileTable := by
  unfold getFileTable; lifts_auto

theorem lifts_fsContext : Lifts S getFsContext := by
  unfold getFsContext; lifts_auto

theorem lifts_resources : Lifts S Open.Resources.read := by
  unfold Open.Resources.read
  repeat' first
    | with_reducible exact lifts_currentTask
    | with_reducible exact lifts_process
    | with_reducible exact lifts_space
    | with_reducible exact lifts_fileTable
    | with_reducible exact lifts_fsContext
    | with_reducible exact Lifts.require _ _
    | with_reducible exact Lifts.pure _
    | (with_reducible refine Lifts.get_bind ?_ fun _ => ?_
       intro _; rfl)
    | (with_reducible refine Lifts.bind ?_ fun _ => ?_)

theorem lifts_stackGrowth (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    Lifts S ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor)
      task access address length) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  lifts_auto

theorem lifts_userAccess (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    Lifts S (checkUserAccessFor task access address length) := by
  unfold checkUserAccessFor
  repeat' first
    | with_reducible exact lifts_stackGrowth _ _ _ _
    | with_reducible exact Lifts.pure _
    | with_reducible exact Lifts.throw _
    | (with_reducible refine Lifts.get_bind ?_ fun _ => ?_
       intro _; rfl)
    | (with_reducible refine Lifts.bind ?_ fun _ => ?_)
    | dsimp only
    | split

theorem lifts_userString (address length : Nat) : Lifts S (checkUserString address length) := by
  unfold checkUserString
  repeat' first
    | with_reducible exact lifts_stackGrowth _ _ _ _
    | with_reducible exact lifts_userAccess _ _ _ _
    | with_reducible exact Lifts.pure _
    | with_reducible exact Lifts.throw _
    | (with_reducible refine Lifts.get_bind ?_ fun _ => ?_
       intro _; rfl)
    | (with_reducible refine Lifts.bind ?_ fun _ => ?_)
    | dsimp only
    | split

end Reads

/-- What `m` returns on `c` with the socket table `S`, `n` returns on `c`, leaving the same
answers; a stack growth `m` asks for, `n` asks for too. -/
def AgreeAt (S : SocketTable) (c : Context) {α : Type} (m n : SysM α) : Prop :=
  (∀ a c₁, m.run (lift S c) = .ok (a, c₁) → ∃ c₂, n.run c = .ok (a, c₂) ∧ c₁.answers = c₂.answers) ∧
    (∀ e, Grew e → m.run (lift S c) = .error e → n.run c = .error e)

namespace AgreeAt

variable {S : SocketTable} {α β γ : Type}

theorem lifts_bind {c : Context} {m : SysM α} {f g : α → SysM β} (hm : Lifts S m)
    (hf : ∀ a c', AgreeAt S c' (f a) (g a)) : AgreeAt S c (m >>= f) (m >>= g) := by
  unfold AgreeAt
  simp only [StateT.run_bind]
  rw [hm c]
  cases m.run c with
  | error e => exact ⟨fun _ _ h => (by cases h), fun _ _ h => h⟩
  | ok p => exact hf p.1 p.2

theorem twin_bind {c : Context} {R : α → β → Prop} {m : SysM α} {n : SysM β} {f : α → SysM γ}
    {g : β → SysM γ} (h : Twin S R m n) (hf : ∀ a b c', R a b → AgreeAt S c' (f a) (g b)) :
    AgreeAt S c (m >>= f) (n >>= g) := by
  obtain ⟨ok, grew⟩ := h c
  constructor
  · intro x c₁ ran
    simp only [StateT.run_bind] at ran ⊢
    cases hm : m.run (lift S c) with
    | error e => rw [hm] at ran; cases ran
    | ok p =>
      obtain ⟨a, mid⟩ := p
      rw [hm] at ran
      obtain ⟨b, c₂, hn, rfl, r⟩ := ok a mid hm
      rw [hn]
      exact (hf a b c₂ r).1 x c₁ ran
  · intro e g' ran
    simp only [StateT.run_bind] at ran ⊢
    cases hm : m.run (lift S c) with
    | error e' =>
      rw [hm] at ran
      cases ran
      rw [grew e g' hm]
      rfl
    | ok p =>
      obtain ⟨a, mid⟩ := p
      rw [hm] at ran
      obtain ⟨b, c₂, hn, rfl, r⟩ := ok a mid hm
      rw [hn]
      exact (hf a b c₂ r).2 e g' ran

theorem get_bind {c : Context} {f g : Context → SysM α} (h : AgreeAt S c (f (lift S c)) (g c)) :
    AgreeAt S c (get >>= f) (get >>= g) := h

theorem applyEffect {c : Context} {e₁ e₂ : LinuxUser.Syscalls.Effect} (h : e₁.value = e₂.value) :
    AgreeAt S c (applyEffect e₁) (applyEffect e₂) := by
  refine ⟨fun a c₁ ran => ?_, fun e _ ran => by cases ran⟩
  cases ran
  refine ⟨{c with kernel := e₂.kernel}, ?_, rfl⟩
  rw [h]
  rfl

end AgreeAt

variable {S : SocketTable}

/-- A read-only `open` agrees with itself across the socket table. -/
theorem execute_agree {q : Open.Request} (ro : q.flags = 0x8000) (c : Context) :
    AgreeAt S c q.execute q.execute := by
  unfold Open.Request.execute
  refine AgreeAt.get_bind ?_
  refine AgreeAt.lifts_bind lifts_resources fun rs c' => ?_
  have rest : ∀ c'', AgreeAt S c''
      (Open.Choice.read (withSockets c.kernel S) rs q >>= fun ch =>
        applyEffect (Open.effect (withSockets c.kernel S) rs q ch))
      (Open.Choice.read c.kernel rs q >>= fun ch => applyEffect (Open.effect c.kernel rs q ch)) :=
    fun c'' => AgreeAt.twin_bind (read ro) fun a b c₃ same => AgreeAt.applyEffect same
  dsimp only
  split
  · exact AgreeAt.lifts_bind (lifts_userString _ _) fun _ c'' => rest c''
  · exact rest c'

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkOpen

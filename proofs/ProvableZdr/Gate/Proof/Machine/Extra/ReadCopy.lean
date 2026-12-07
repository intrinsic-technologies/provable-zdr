import ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A read-side transfer can consume answers and record failed growths. Its
successful prefix keeps the kernel used by the next segment's access check. -/
structure ReadFrame (k : KernelData) (initial last : Context) : Prop where
  kernel : last.kernel = k
  activeGrowth : last.failedGrowths ≠ none
  length : last.answers.length ≤ initial.answers.length

structure ReadStop (k : KernelData) (initial : Context) (why : Stop) : Prop extends CopyStop k why where
  packet : ∀ sid start count left, why = .input (.grewStack sid start count left) → initial.answers ≠ []

def ReadStep {α : Type} (k : KernelData) (a : SysM α) : Prop :=
  ∀ c, c.kernel = k → c.failedGrowths ≠ none →
    match a.run c with
    | .ok (_,last) => ReadFrame k c last
    | .error why => ReadStop k c why

namespace ReadStep

theorem of_pure {α : Type} (k : KernelData) (x : α) : ReadStep k (Pure.pure x) :=
  fun _ kernel activeGrowth => ⟨kernel,activeGrowth,Nat.le_refl _⟩

theorem of_invalid {α : Type} (k : KernelData) : ReadStep k (throw (.input .invalid) : SysM α) :=
  fun _ _ _ => ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩, fun _ _ _ _ eq => by cases eq⟩

theorem of_bind {α β} {k : KernelData} {a : SysM α} {f : α → SysM β} (first : ReadStep k a)
    (rest : ∀ x, ReadStep k (f x)) : ReadStep k (a >>= f) := by
  intro c ker scope
  have h := first c ker scope
  rw [StateT.run_bind]
  cases step : a.run c with
  | error why => simpa only [step, Bind.bind, Except.bind] using h
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [step] at h
    have r := rest x mid h.kernel h.activeGrowth
    dsimp only [Bind.bind, Except.bind]
    cases tail : (f x).run mid with
    | error why =>
      rw [tail] at r
      refine ⟨r.toCopyStop, ?_⟩
      intro sid start count left eq
      have pos := List.length_pos_iff.mpr (r.packet _ _ _ _ eq)
      exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le pos h.length)
    | ok pair =>
      obtain ⟨y,last⟩ := pair
      rw [tail] at r
      exact ⟨r.kernel,r.activeGrowth,Nat.le_trans r.length h.length⟩

theorem successOr (k : KernelData) (e : Errno) : ReadStep k (readSucceedsOr e) := by
  intro c kernel scope
  cases answers : c.answers with
  | nil =>
    simp [readSucceedsOr, readAnswer, answers, get, getThe, MonadStateOf.get, StateT.get, bind,
      StateT.bind, pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run]
    exact ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
  | cons answer rest =>
    cases choice : answer.succeedsOr? e <;>
      simp [readSucceedsOr, readAnswer, answers, choice, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        pure, StateT.pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run,
        set, MonadStateOf.set, StateT.set]
    · exact ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
    · exact ⟨kernel,scope,by simp [answers]⟩

/-- Classify stack repair after the caller has already found the end of a string. -/
theorem stackGrowth {k : KernelData} (t : Task) (access : AddressSpace.Access) (address length : Nat) :
    ReadStep k ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor)
      t access address length) := by
  intro c kernel active
  subst k
  have keep : ReadFrame c.kernel c c := ⟨rfl,active,Nat.le_refl _⟩
  obtain ⟨failed,fs⟩ := Option.ne_none_iff_exists'.mp active
  simp [ProvableZdr.Gate.Contracts.Attempt.checkStackGrowthFor_def, fs,
    bind, StateT.bind, StateT.run, get, getThe, MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure]
  cases area : c.kernel.space? t.space with
  | none => exact keep
  | some sp =>
    by_cases full : sp.accessiblePrefix c.kernel.backing access address length = length
    · simp only [full, ite_true]
      exact keep
    · simp only [full, ite_false]
      cases result : StackGrowth.accessOutcome c.kernel t.space ((c.kernel.limits? t).getD {}) access address length <;>
        try exact keep
      rename_i start count perm kind
      by_cases seen : (t.space, start + count) ∈ failed
      · simp only [seen, ite_true]
        exact keep
      · simp only [seen, ite_false]
        cases dec : (readSucceedsOr Errno.EFAULT).run c with
        | error why =>
          have direct := ReadStep.successOr c.kernel Errno.EFAULT c rfl active
          rw [dec] at direct
          change (readSucceedsOr Errno.EFAULT) c = .error why at dec
          simpa [StateT.bind, dec, bind, Except.bind] using direct
        | ok p =>
          obtain ⟨chose,last⟩ := p
          have good := ReadStep.successOr c.kernel Errno.EFAULT c rfl active
          rw [dec] at good
          have nonempty : c.answers ≠ [] := by
            intro empty
            simp [readSucceedsOr, readAnswer, empty, get, getThe, MonadStateOf.get, StateT.get, bind,
              StateT.bind, pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw,
              StateT.lift, StateT.run] at dec
          change (readSucceedsOr Errno.EFAULT) c = .ok (chose,last) at dec
          simp only [StateT.bind, dec, bind, Except.bind]
          cases chose with
          | false =>
            exact ⟨good.kernel, by simp, good.length⟩
          | true =>
            refine ⟨⟨.input _, ?_⟩, fun _ _ _ _ _ => nonempty⟩
            rintro _ _ _ _ eq
            cases eq
            exact access_upper result

theorem access {k : KernelData} (access : AddressSpace.Access) (address length : Nat)
    (safe : ∀ t, k.currentTask? = some t → k.pastEndStop? t.space access address length = none) :
    ReadStep k (checkUserAccess access address length) := by
  intro c kernel active
  subst k
  cases row : c.kernel.currentTask? with
  | none =>
    have keep : ReadFrame c.kernel c c := ⟨rfl,active,Nat.le_refl _⟩
    simpa [checkUserAccess, row, bind, StateT.bind, StateT.run, get, getThe, MonadStateOf.get,
      StateT.get, pure, StateT.pure, Except.bind, Except.pure] using keep
  | some t =>
    simpa [checkUserAccess,checkUserAccessFor,row,safe t row,StateT.run_bind,StateT.run_get,pure_bind]
      using stackGrowth (k := c.kernel) t access address length c rfl active

end ReadStep
end ProvableZdr.Gate.Proof.Extra.KernelStop

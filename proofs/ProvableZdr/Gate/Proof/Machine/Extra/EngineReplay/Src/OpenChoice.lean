import LinuxUserProofs.Musl.Open.Proof
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # Decoding the answers of a read-only `open` on two kernels

`OpenSides` collects what `Open.Choice.read` consults when the path names an existing regular file
and the open neither writes nor creates. `OpenSides.read`: an answer list the first kernel accepts
is accepted by the second, with the same errno or the same descriptor. -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.FileTable LinuxUserProofs LinuxUserProofs.VM

expose_eqn LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.reservation as open_reservation_eq
expose_eqn LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup as open_decode_eq
expose_eqn LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure as open_truncation_eq

/-- The errno or the descriptor of an open. -/
inductive OpenOutcome where
  | failed (error : Errno)
  | opened (descriptor : Nat)

def openOutcome {k r q} : Open.Choice k r q → OpenOutcome
  | .failed error _ => .failed error
  | .openedExisting reservation .. => .opened reservation.descriptor
  | .created reservation .. => .opened reservation.descriptor

/-! ## Running two readers of the same answers -/

/-- What the first reader accepts, the second accepts, leaving the same answers. Neither changes
its kernel or its failed-growth list, and the two lists may differ. -/
def OpenTwin (j s : KernelData) {α β : Type} (R : α → β → Prop) (m : SysM α) (n : SysM β) : Prop :=
  ∀ answers g g' cpu a ctx, m.run ⟨j,answers,[],g,cpu⟩ = .ok (a,ctx) →
    ∃ b rest, ctx = ⟨j,rest,[],g,cpu⟩ ∧ n.run ⟨s,answers,[],g',cpu⟩ = .ok (b,⟨s,rest,[],g',cpu⟩) ∧ R a b

namespace OpenTwin

variable {j s : KernelData} {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop}

protected theorem pure {a : α} {b : β} (h : R a b) : OpenTwin j s R (pure a) (pure b) := by
  intro answers g g' cpu x ctx ran
  cases ran
  exact ⟨b, answers, rfl, rfl, h⟩

protected theorem throw (e : Stop) (n : SysM β) : OpenTwin j s R (throw e) n := by
  intro answers g g' cpu x ctx ran
  cases ran

protected theorem bind {m : SysM α} {n : SysM β} {f : α → SysM γ} {h : β → SysM δ} (first : OpenTwin j s R m n)
    (next : ∀ a b, R a b → OpenTwin j s Q (f a) (h b)) : OpenTwin j s Q (m >>= f) (n >>= h) := by
  intro answers g g' cpu x ctx ran
  simp only [StateT.run_bind] at ran ⊢
  cases got : m.run ⟨j,answers,[],g,cpu⟩ with
  | error e => rw [got] at ran; cases ran
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    rw [got] at ran
    obtain ⟨b, rest, rfl, other, related⟩ := first answers g g' cpu a mid got
    rw [other]
    exact next a b related rest g g' cpu x ctx ran

protected theorem readAnswer : OpenTwin j s Eq readAnswer readAnswer := by
  intro answers g g' cpu x ctx ran
  cases answers with
  | nil => cases ran
  | cons a rest =>
    cases ran
    exact ⟨_, rest, rfl, rfl, rfl⟩

/-- The next answer, left unread (`peekAnswer?`), is the same on both kernels. -/
protected theorem peek : OpenTwin j s Eq peekAnswer? peekAnswer? := by
  intro answers g g' cpu x ctx ran
  cases ran
  exact ⟨_, answers, rfl, rfl, rfl⟩

protected theorem tag : OpenTwin j s Eq Open.FailurePacketTag.read Open.FailurePacketTag.read := by
  unfold Open.FailurePacketTag.read
  refine OpenTwin.bind OpenTwin.readAnswer ?_
  rintro a _ rfl
  refine OpenTwin.bind OpenTwin.readAnswer ?_
  rintro b _ rfl
  refine OpenTwin.bind OpenTwin.readAnswer ?_
  rintro c _ rfl
  split <;> first | exact OpenTwin.pure rfl | exact OpenTwin.throw _ _

end OpenTwin

/-! ## The read-only open of an existing file -/

/-- What decides a read-only open of `file` on two kernels. -/
structure OpenSides (j s : KernelData) (rj rs : Open.Resources) (q : Open.Request) (file : FileId)
    (path : List UInt8) (mj ms : FileMetadata) : Prop where
  preparedJ : Open.prepare j rj q = .ready path
  preparedS : Open.prepare s rs q = .ready path
  lookupJ : Open.lookup j rj q path = .existing file mj
  lookupS : Open.lookup s rs q path = .existing file ms
  openedJ : Open.openTarget j q file mj = .ok (.file file,j)
  openedS : Open.openTarget s q file ms = .ok (.file file,s)
  startedS : Open.startsWalk s rs q path = true
  free : ∀ d, LowestFree rj.fileTable rj.descriptorLimit 0 d → LowestFree rs.fileTable rs.descriptorLimit 0 d
  full : NoFree rj.fileTable rj.descriptorLimit 0 → NoFree rs.fileTable rs.descriptorLimit 0
  noGrowth : ∀ error, ¬ DescriptorReservationFailureAllowed rj.fileTable rj.descriptorLimit rj.descriptorCeiling 0
    (.growthFailed error)
  readOnly : q.modifies = false
  keeps : ∀ device, q.truncates device = false
  ordinaryS : Open.afterLookupDeterministicError q ms (s.fileSystem.isDeviceNode file) (s.fileInUseForExec file) = none
  late : ∀ error, Open.existingAfterLookupErrorAllowed q mj (j.fileSystem.isDeviceNode file) (j.fileInUseForExec file)
      (Open.writersExcludeLeases j file) error j.hostFacts.nsmMinor = true →
    Open.existingAfterLookupErrorAllowed q ms (s.fileSystem.isDeviceNode file) (s.fileInUseForExec file)
      (Open.writersExcludeLeases s file) error s.hostFacts.nsmMinor = true

namespace OpenSides

variable {j s : KernelData} {rj rs : Open.Resources} {q : Open.Request} {file : FileId}
  {path : List UInt8} {mj ms : FileMetadata}

private theorem reservation_some {r : Open.Resources} {d : Nat}
    {x : DescriptorReservation r.fileTable r.descriptorLimit 0}
    (h : (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.reservation) r d = some x) :
    x.descriptor = d := by
  rw [open_reservation_eq] at h
  split at h
  · cases h; rfl
  · cases h

private theorem reservation_of {r : Open.Resources} {d : Nat} (h : LowestFree r.fileTable r.descriptorLimit 0 d) :
    (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.reservation) r d = some ⟨d,h⟩ := by
  rw [open_reservation_eq, dite_eq_left h]

/-- The same errno or descriptor. -/
abbrev Same (a : Open.Choice j rj q) (b : Open.Choice s rs q) : Prop := openOutcome a = openOutcome b

theorem decode (h : OpenSides j s rj rs q file path mj ms)
    (left : DescriptorReservation rj.fileTable rj.descriptorLimit 0)
    (right : DescriptorReservation rs.fileTable rs.descriptorLimit 0) (same : left.descriptor = right.descriptor)
    (failure : Option (Errno × Open.FailurePacketTag)) :
    OpenTwin j s Same
      ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup)
        j rj q left path h.preparedJ failure)
      ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup)
        s rs q right path h.preparedS failure) := by
  have jl := h.lookupJ
  have sl := h.lookupS
  have so := h.openedS
  rw [open_decode_eq, open_decode_eq]
  rcases failure with _ | ⟨error, tag⟩
  · simp only []
    repeat' first
      | exact OpenTwin.throw _ _
      | exact OpenTwin.pure (congrArg OpenOutcome.opened same)
      | (exfalso; rename_i bad; simp only [h.readOnly, Bool.false_and, Bool.false_eq_true] at bad; done)
      | (exfalso; rename_i bad; cases jl.symm.trans bad; done)
      | (exfalso; rename_i bad; cases sl.symm.trans bad; done)
      | (exfalso
         obtain ⟨rfl, rfl⟩ := Open.LookupResult.existing.inj (jl.symm.trans ‹Open.lookup j rj q path = _›)
         cases h.openedJ.symm.trans ‹Open.openTarget j q file mj = _›; done)
      | (exfalso
         obtain ⟨rfl, rfl⟩ := Open.LookupResult.existing.inj (sl.symm.trans ‹Open.lookup s rs q path = _›)
         cases h.openedS.symm.trans ‹Open.openTarget s q file ms = _›; done)
      | (exfalso
         obtain ⟨rfl, rfl⟩ := Open.LookupResult.existing.inj (sl.symm.trans ‹Open.lookup s rs q path = _›)
         rename_i bad
         cases h.ordinaryS.symm.trans bad; done)
      | split
  · cases tag <;> simp only []
    all_goals
      repeat' first
        | exact OpenTwin.throw _ _
        | exact OpenTwin.pure rfl
        | (exfalso; rename_i bad; simp only [h.readOnly, Bool.false_and, Bool.false_eq_true] at bad; done)
        | (exfalso; rename_i bad; exact bad h.startedS)
        | (exfalso; rename_i bad; cases jl.symm.trans bad; done)
        | (exfalso; rename_i bad; cases sl.symm.trans bad; done)
        | (exfalso
           obtain ⟨rfl, rfl⟩ := Open.LookupResult.existing.inj (jl.symm.trans ‹Open.lookup j rj q path = _›)
           cases h.openedJ.symm.trans ‹Open.openTarget j q file mj = _›; done)
        | (exfalso
           obtain ⟨rfl, rfl⟩ := Open.LookupResult.existing.inj (sl.symm.trans ‹Open.lookup s rs q path = _›)
           cases h.openedS.symm.trans ‹Open.openTarget s q file ms = _›; done)
        | (exfalso
           obtain ⟨rfl, rfl⟩ := Open.LookupResult.existing.inj (jl.symm.trans ‹Open.lookup j rj q path = _›)
           obtain ⟨rfl, rfl⟩ := Open.LookupResult.existing.inj (sl.symm.trans ‹Open.lookup s rs q path = _›)
           exact absurd (h.late _ ‹Open.existingAfterLookupErrorAllowed q mj _ _ _ _ _ = true›) ‹_›)
        | (rw [open_truncation_eq, dite_eq_right (by rw [h.keeps]; exact Bool.false_ne_true)]
           exact OpenTwin.throw _ _)
        | split

/-- `Open.Choice.read` once the path is copied. -/
private def readyBody (k : KernelData) (resources : Open.Resources) (request : Open.Request) (path : List UInt8)
    (copied : Open.prepare k resources request = .ready path) : SysM (Open.Choice k resources request) := do
  match ← readAnswer with
  | .error error =>
    match ← Open.FailurePacketTag.read with
    | .preparation =>
      if same : error = Errno.ENOMEM then
        return .failed error (.preparation error (by simp [copied, same]))
      else throw (.input .invalid)
    | .descriptor =>
      if error = Errno.EMFILE then
        if full : DescriptorReservationFailureAllowed resources.fileTable
            resources.descriptorLimit resources.descriptorCeiling 0 .descriptorTableFull then
          return .failed Errno.EMFILE
            (.descriptor path copied ⟨.descriptorTableFull, full⟩)
        else if refused : DescriptorReservationFailureAllowed resources.fileTable
            resources.descriptorLimit resources.descriptorCeiling 0 (.growthFailed .refused) then
          return .failed Errno.EMFILE
            (.descriptor path copied ⟨.growthFailed .refused, refused⟩)
        else throw (.input .invalid)
      else if same : error = Errno.ENOMEM then
        if allowed : DescriptorReservationFailureAllowed resources.fileTable
            resources.descriptorLimit resources.descriptorCeiling 0
            (.growthFailed .outOfMemory) then
          return .failed Errno.ENOMEM
            (.descriptor path copied ⟨.growthFailed .outOfMemory, allowed⟩)
        else throw (.input .invalid)
      else throw (.input .invalid)
    | _ => throw (.input .invalid)
  | .value descriptor =>
    let some reserved := (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.reservation)
      resources descriptor | throw (.input .invalid)
    match ← peekAnswer? with
    | none | some (.value _) =>
      (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup)
        k resources request reserved path copied none
    | some (.error error) =>
      let _ ← readAnswer
      let tag ← Open.FailurePacketTag.read
      match tag with
      | .openFile =>
        if same : error = Errno.ENFILE then
          return .failed Errno.ENFILE (.openFile reserved path copied .systemWideLimit)
        else if same : error = Errno.ENOMEM then
          return .failed Errno.ENOMEM (.openFile reserved path copied .outOfMemory)
        else throw (.input .invalid)
      | .lookup | .afterLookup | .creation | .truncationUnchanged |
          .truncationSizeChanged =>
        (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup)
          k resources request reserved path copied (some (error, tag))
      | .preparation | .descriptor => throw (.input .invalid)
    | _ => throw (.input .invalid)
  | _ => throw (.input .invalid)

private theorem read_ready {k : KernelData} {r : Open.Resources} {q : Open.Request} {path : List UInt8}
    (copied : Open.prepare k r q = .ready path) : Open.Choice.read k r q = readyBody k r q path copied := by
  unfold Open.Choice.read
  split <;> rename_i eq <;> first | (cases copied.symm.trans eq; done) | skip
  obtain rfl := Open.PreparationResult.ready.inj (copied.symm.trans eq)
  rfl

theorem read (h : OpenSides j s rj rs q file path mj ms) :
    OpenTwin j s Same (Open.Choice.read j rj q) (Open.Choice.read s rs q) := by
  rw [read_ready h.preparedJ, read_ready h.preparedS]
  unfold readyBody
  refine OpenTwin.bind OpenTwin.readAnswer ?_
  rintro answer _ rfl
  cases answer <;> dsimp only <;> first | exact OpenTwin.throw _ _ | skip
  · rename_i d
    cases got : (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.reservation) rj d with
    | none => exact OpenTwin.throw _ _
    | some left =>
      have eqd := reservation_some got
      have lowest : LowestFree rs.fileTable rs.descriptorLimit 0 d := h.free d (eqd ▸ left.lowest)
      rw [reservation_of lowest]
      dsimp only
      refine OpenTwin.bind OpenTwin.peek ?_
      rintro peeked _ rfl
      cases peeked with
      | none => exact h.decode left _ eqd none
      | some next =>
        cases next <;> dsimp only <;> first | exact OpenTwin.throw _ _ | exact h.decode left _ eqd none | skip
        refine OpenTwin.bind OpenTwin.readAnswer ?_
        rintro _ _ rfl
        refine OpenTwin.bind OpenTwin.tag ?_
        rintro tag _ rfl
        cases tag <;> dsimp only <;> first | exact OpenTwin.throw _ _ | exact h.decode left _ eqd _ | skip
        repeat' first
          | exact OpenTwin.throw _ _
          | exact OpenTwin.pure rfl
          | split
  · refine OpenTwin.bind OpenTwin.tag ?_
    rintro tag _ rfl
    cases tag <;> dsimp only <;> first | exact OpenTwin.throw _ _ | skip
    all_goals
      repeat' first
        | exact OpenTwin.throw _ _
        | exact OpenTwin.pure rfl
        | (exfalso; rename_i bad; exact bad (h.full ‹_›))
        | (exfalso; exact h.noGrowth _ ‹_›)
        | split

end OpenSides

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

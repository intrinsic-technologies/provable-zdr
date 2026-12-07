import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkSocketTable
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUserProofs.Musl.Open

/-! # N1 `open`: decoding the answers does not read the socket table

A network step changes only the socket table (`NetworkWrite.networkSockets`). `Twin S R m n`: what
`m` accepts on a context whose kernel has the socket table `S`, `n` accepts on the same context
with the original table, leaving the same context up to that table; a stack growth `m` asks for,
`n` asks for too. `Choice.read`'s answers for a read-only `open` (flags `0x8000`) decode to choices
with the same return value on both kernels. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkOpen
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.FileTable

expose_eqn LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.reservation as netOpen_reservation_eq
expose_eqn LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup as netOpen_decode_eq
expose_eqn LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure as netOpen_truncation_eq

/-- `k` with the socket table `S`. -/
abbrev withSockets (k : KernelData) (S : SocketTable) : KernelData := {k with sockets := S}

/-- The context `c` with the socket table `S`. -/
abbrev lift (S : SocketTable) (c : Context) : Context := {c with kernel := withSockets c.kernel S}

/-- A stop that asks for a stack growth. -/
def Grew (e : Stop) : Prop := ∃ sp st n r, e = .input (.grewStack sp st n r)

/-- `m` on the kernel with the socket table `S` against `n` on the original kernel. -/
def Twin (S : SocketTable) {α β : Type} (R : α → β → Prop) (m : SysM α) (n : SysM β) : Prop :=
  ∀ c, (∀ a c₁, m.run (lift S c) = .ok (a, c₁) → ∃ b c₂, n.run c = .ok (b, c₂) ∧ c₁ = lift S c₂ ∧ R a b) ∧
    (∀ e, Grew e → m.run (lift S c) = .error e → n.run c = .error e)

namespace Twin

variable {S : SocketTable} {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop}

protected theorem pure {a : α} {b : β} (h : R a b) : Twin S R (pure a) (pure b) := by
  intro c
  refine ⟨fun x c₁ ran => ?_, fun e _ ran => (by cases ran)⟩
  cases ran
  exact ⟨b, c, rfl, rfl, h⟩

protected theorem throw (e : Stop) (h : ¬ Grew e) (n : SysM β) : Twin S R (throw e : SysM α) n := by
  intro c
  refine ⟨fun x c₁ ran => (by cases ran), fun e' grew ran => ?_⟩
  cases ran
  exact absurd grew h

protected theorem throw_bind (e : Stop) (h : ¬ Grew e) (f : γ → SysM α) (n : SysM β) :
    Twin S R (throw e >>= f) n := by
  intro c
  refine ⟨fun x c₁ ran => (by cases ran), fun e' grew ran => ?_⟩
  cases ran
  exact absurd grew h

protected theorem bind {m : SysM α} {n : SysM β} {f : α → SysM γ} {g : β → SysM δ}
    (first : Twin S R m n) (next : ∀ a b, R a b → Twin S Q (f a) (g b)) :
    Twin S Q (m >>= f) (n >>= g) := by
  intro c
  obtain ⟨ok, err⟩ := first c
  refine ⟨fun x c₁ ran => ?_, fun e grew ran => ?_⟩
  · simp only [StateT.run_bind] at ran ⊢
    cases got : m.run (lift S c) with
    | error e => rw [got] at ran; cases ran
    | ok pair =>
      obtain ⟨a, mid⟩ := pair
      rw [got] at ran
      obtain ⟨b, c₂, other, rfl, related⟩ := ok a mid got
      rw [other]
      exact (next a b related c₂).1 x c₁ ran
  · simp only [StateT.run_bind] at ran ⊢
    cases got : m.run (lift S c) with
    | error e' =>
      rw [got] at ran
      cases ran
      rw [err _ grew got]
      rfl
    | ok pair =>
      obtain ⟨a, mid⟩ := pair
      rw [got] at ran
      obtain ⟨b, c₂, other, rfl, related⟩ := ok a mid got
      rw [other]
      exact (next a b related c₂).2 e grew ran

protected theorem readAnswer : Twin S Eq readAnswer readAnswer := by
  intro c
  rcases c with ⟨k, answers, ev, g, cpu⟩
  cases answers with
  | nil => exact ⟨fun _ _ ran => (by cases ran), fun _ _ ran => (by cases ran; rfl)⟩
  | cons a rest =>
    exact ⟨fun x c₁ ran => (by cases ran; exact ⟨a, ⟨k, rest, ev, g, cpu⟩, rfl, rfl, rfl⟩),
      fun _ _ ran => (by cases ran)⟩

protected theorem state : Twin S (fun a b : Context => a.answers = b.answers) get get := by
  intro c
  exact ⟨fun x c₁ ran => (by cases ran; exact ⟨c, c, rfl, rfl, rfl⟩), fun _ _ ran => (by cases ran)⟩

protected theorem tag : Twin S Eq Open.FailurePacketTag.read Open.FailurePacketTag.read := by
  unfold Open.FailurePacketTag.read
  refine Twin.bind Twin.readAnswer ?_
  rintro a _ rfl
  refine Twin.bind Twin.readAnswer ?_
  rintro b _ rfl
  refine Twin.bind Twin.readAnswer ?_
  rintro c _ rfl
  split <;> first | exact Twin.pure rfl | exact Twin.throw _ (by rintro ⟨_, _, _, _, h⟩; cases h) _

end Twin

/-! ## A read-only `open` -/

section ReadOnly

variable {q : Open.Request}

theorem ro_creates (ro : q.flags = 0x8000) : q.creates = false := by
  simp only [Open.Request.creates, ro]; decide

theorem ro_truncates (ro : q.flags = 0x8000) (d : Bool) : q.truncates d = false := by
  unfold Open.Request.truncates; rw [ro]; cases d <;> decide

theorem ro_after (ro : q.flags = 0x8000) (md : FileMetadata) (d e : Bool) :
    Open.afterLookupDeterministicError q md d e = none := by
  unfold Open.afterLookupDeterministicError Open.Request.writes Open.Request.truncates
  rw [ro]
  generalize md.appendOnly = a
  cases a <;> cases d <;> cases e <;> decide

theorem ro_lookup {k : KernelData} {r : Open.Resources} {path : List UInt8} (ro : q.flags = 0x8000)
    {p : FileId} {n : List UInt8} {md : FileMetadata} : Open.lookup k r q path ≠ .creatable p n md := by
  intro h
  have no := ro_creates ro
  unfold Open.lookup at h
  repeat' split at h
  all_goals first | (cases h; done) | simp_all

end ReadOnly

/-- Both choices return the same value. -/
abbrev SameValue (k : KernelData) (S : SocketTable) (r : Open.Resources) (q : Open.Request)
    (a : Open.Choice (withSockets k S) r q) (b : Open.Choice k r q) : Prop :=
  (Open.effect (withSockets k S) r q a).value = (Open.effect k r q b).value

macro "notGrew" : term => `((by rintro ⟨_, _, _, _, h⟩; cases h))

/-- Nothing truncates, so the truncation decoder rejects its packet. -/
theorem Twin.truncation {S : SocketTable} {α : Type} {K : KernelData} {r : Open.Resources}
    {q : Open.Request} {R : Open.Choice K r q → α → Prop}
    {reserved : DescriptorReservation r.fileTable r.descriptorLimit 0} {path : List UInt8}
    {copied : Open.prepare K r q = .ready path} {file : FileId} {md : FileMetadata}
    {target : Open.lookup K r q path = .existing file md} {error : Errno} {state : Open.TruncationFailureState}
    (keeps : ∀ d, q.truncates d = false) (n : SysM α) :
    Twin S R ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure)
      K r q reserved path copied file md target error state) n := by
  rw [netOpen_truncation_eq K r q reserved path copied file md target error state,
    dite_eq_right (by rw [keeps]; exact Bool.false_ne_true)]
  exact Twin.throw _ notGrew _

/-- Close twin goals: a throw on the left, equal returns, contradictory conditions, the truncation
decoder (nothing truncates), reads, and splits checked against the given equations. -/
syntax "twin_auto" term:max term:max term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| twin_auto $keeps $after $a $b $c $d) => `(tactic| repeat' (first
      | exact Twin.throw _ notGrew _
      | exact Twin.throw_bind _ notGrew _ _
      | exact Twin.pure rfl
      | exact Twin.pure trivial
      | contradiction
      | exact Twin.truncation $keeps _
      | (refine Twin.bind Twin.readAnswer ?_; rintro _ _ rfl)
      | (refine Twin.bind Twin.tag ?_; rintro _ _ rfl)
      | (refine Twin.bind (R := fun (_ : Unit) (_ : Unit) => True) ?_ fun _ _ _ => ?_)
      | (split
         all_goals try (rename_i bad; first
           | exact (bad _ $a).elim | exact (bad _ $b).elim | exact (bad _ $c).elim | exact (bad _ $d).elim
           | exact (bad _ _ $a).elim | exact (bad _ _ $b).elim | exact (bad _ _ $c).elim
           | exact (bad _ _ $d).elim
           | cases ($after _ _ _).symm.trans bad
           | cases ($a).symm.trans bad | cases ($b).symm.trans bad | cases ($c).symm.trans bad
           | cases ($d).symm.trans bad)
         all_goals try (rename_i prev bad; cases prev.symm.trans bad))))

theorem openTarget_net (k : KernelData) (S : SocketTable) (q : Open.Request) (file : FileId)
    (md : FileMetadata) :
    Open.openTarget (withSockets k S) q file md =
      (Open.openTarget k q file md).map (fun (t, k') => (t, withSockets k' S)) :=
  LinuxUserProofs.Musl.openTarget_mapKernel k (fun x => withSockets x S) rfl rfl q file md

section Decode

variable {S : SocketTable} {k : KernelData} {r : Open.Resources} {q : Open.Request} {path : List UInt8}

set_option maxHeartbeats 4000000 in
/-- `decode` for an existing file whose open succeeds on the original kernel. -/
theorem decode_existing_ok (ro : q.flags = 0x8000) (copied : Open.prepare k r q = .ready path)
    (reserved : DescriptorReservation r.fileTable r.descriptorLimit 0)
    (failure : Option (Errno × Open.FailurePacketTag)) {file : FileId} {md : FileMetadata}
    {t : OpenTarget} {k' : KernelData} (hl : Open.lookup k r q path = .existing file md)
    (ho : Open.openTarget k q file md = .ok (t, k')) :
    Twin S (SameValue k S r q)
      ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup)
        (withSockets k S) r q reserved path copied failure)
      ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup)
        k r q reserved path copied failure) := by
  have keeps := ro_truncates ro
  have after := ro_after ro
  have hlj : Open.lookup (withSockets k S) r q path = .existing file md := hl
  have hoj : Open.openTarget (withSockets k S) q file md = .ok (t, withSockets k' S) := by
    rw [openTarget_net, ho]; rfl
  rw [netOpen_decode_eq (withSockets k S) r q reserved path copied failure,
    netOpen_decode_eq k r q reserved path copied failure]
  rcases failure with _ | ⟨error, tag⟩
  · simp only []
    twin_auto keeps after hl hlj ho hoj
  · cases tag <;> simp only [] <;> twin_auto keeps after hl hlj ho hoj

set_option maxHeartbeats 4000000 in
theorem decode (ro : q.flags = 0x8000) (copied : Open.prepare k r q = .ready path)
    (reserved : DescriptorReservation r.fileTable r.descriptorLimit 0)
    (failure : Option (Errno × Open.FailurePacketTag)) :
    Twin S (SameValue k S r q)
      ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup)
        (withSockets k S) r q reserved path copied failure)
      ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup)
        k r q reserved path copied failure) := by
  have keeps := ro_truncates ro
  have after := ro_after ro
  cases hl : Open.lookup k r q path with
  | creatable p n md => exact absurd hl (ro_lookup ro)
  | failed e =>
    have hlj : Open.lookup (withSockets k S) r q path = .failed e := hl
    rw [netOpen_decode_eq (withSockets k S) r q reserved path copied failure,
      netOpen_decode_eq k r q reserved path copied failure]
    rcases failure with _ | ⟨error, tag⟩
    · simp only []
      twin_auto keeps after hl hlj hl hlj
    · cases tag <;> simp only [] <;> twin_auto keeps after hl hlj hl hlj
  | gap reason =>
    have hlj : Open.lookup (withSockets k S) r q path = .gap reason := hl
    rw [netOpen_decode_eq (withSockets k S) r q reserved path copied failure,
      netOpen_decode_eq k r q reserved path copied failure]
    rcases failure with _ | ⟨error, tag⟩
    · simp only []
      twin_auto keeps after hl hlj hl hlj
    · cases tag <;> simp only [] <;> twin_auto keeps after hl hlj hl hlj
  | existing file md =>
    have hlj : Open.lookup (withSockets k S) r q path = .existing file md := hl
    cases ho : Open.openTarget k q file md with
    | error reason =>
      have hoj : Open.openTarget (withSockets k S) q file md = .error reason := by
        rw [openTarget_net, ho]; rfl
      rw [netOpen_decode_eq (withSockets k S) r q reserved path copied failure,
        netOpen_decode_eq k r q reserved path copied failure]
      rcases failure with _ | ⟨error, tag⟩
      · simp only [after, Option.isNone_none, ↓reduceIte]
        twin_auto keeps after hl hlj ho hoj
      · cases tag <;> simp only [after, Option.isNone_none, ↓reduceIte] <;> twin_auto keeps after hl hlj ho hoj
    | ok pair =>
      obtain ⟨t, k'⟩ := pair
      exact decode_existing_ok ro copied reserved failure hl ho

end Decode

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkOpen

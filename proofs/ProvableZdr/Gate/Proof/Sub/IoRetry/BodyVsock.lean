import ProvableZdr.Gate.Proof.Sub.IoRetry.BodyPipe

/-! # Retried transfers: the VSOCK bodies

`Vsock.resumeTransfer` (send and receive, interrupted or not) from the started kernel of PID 1
ends in the post-state of its outcome. The socket of the transfer may lose its pending error and
moves between connected states; every valid VSOCK wait stays valid. The loops of `send` and
`receive` return early with a `stopped` value, a `.returns` (`Early`, `KeepsWith`). -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Extra.KernelStop (IoDescriptions)

namespace BodyWalk

/-! ## Socket table edits -/

theorem socket?_modify (t : SocketTable) (id other : SocketId) (f : Socket → Socket) :
    (t.modify id f).socket? other = if id = other then (t.socket? other).map f else t.socket? other := by
  by_cases same : id = other
  · subst other
    simp [SocketTable.modify, SocketTable.socket?]
  · have diff : compare id other ≠ .eq := by simpa using same
    simp [SocketTable.modify, SocketTable.socket?, Std.TreeMap.getElem?_modify, same, diff]

theorem lookup_wait {t : SocketTable} {files : OpenFileTable} {fd sock}
    (lookup : t.waitSocket? files fd = some sock) :
    ∃ file id, files.openFiles.get? fd = some file ∧
      (!file.hasFlag LinuxUser.Syscalls.Files.OpenFlags.O_PATH) = true ∧
      file.target = .socket id ∧ t.socket? id = some sock := by
  unfold SocketTable.waitSocket? at lookup
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at lookup
  obtain ⟨file, atFile, ok, path, rest⟩ := lookup
  have allowed : (!file.hasFlag LinuxUser.Syscalls.Files.OpenFlags.O_PATH) = true := by
    unfold guard at path; split at path <;> first | assumption | contradiction
  split at rest <;> try contradiction
  rename_i id kind
  exact ⟨file, id, atFile, allowed, kind, rest⟩

theorem waitSocket?_modify {t : SocketTable} {files : OpenFileTable} {fd sock} (id : SocketId)
    (f : Socket → Socket) (lookup : t.waitSocket? files fd = some sock) :
    (t.modify id f).waitSocket? files fd = some sock ∨ (t.modify id f).waitSocket? files fd = some (f sock) := by
  obtain ⟨file, sid, row, path, kind, got⟩ := lookup_wait lookup
  have atSid : (t.modify id f).socket? sid = if id = sid then some (f sock) else some sock := by
    rw [socket?_modify, got]; split <;> rfl
  by_cases same : id = sid
  · right
    subst same
    simp only [↓reduceIte] at atSid
    simp only [SocketTable.waitSocket?, row, Option.bind_eq_bind, Option.bind_some, path, kind]
    simp [guard, atSid]
  · left
    simp only [same, ↓reduceIte] at atSid
    simp only [SocketTable.waitSocket?, row, Option.bind_eq_bind, Option.bind_some, path, kind]
    simp [guard, atSid]

theorem waitSocket?_any_modify (t : SocketTable) (files : OpenFileTable) (id : SocketId) (f : Socket → Socket)
    (file : OpenFileId) (P : Socket → Bool) (keep : ∀ s, P s = true → P (f s) = true)
    (h : (t.waitSocket? files file).any P = true) : ((t.modify id f).waitSocket? files file).any P = true := by
  cases hit : t.waitSocket? files file with
  | none => simp [hit] at h
  | some s =>
    simp only [hit, Option.any_some] at h
    rcases waitSocket?_modify id f hit with e | e <;> rw [e] <;> simp [h, keep s h]

/-- PID 1's edit of one VSOCK socket. -/
theorem Edit.modifySocket {tid : Tid} {sp : AddressSpaceId} (isInit : tid = pid1) (k : KernelData) (id : SocketId)
    (f : Socket → Socket) (_only : OnlyVsockSockets k)
    (fail : ∀ s p e, (f s).vsockState? = some (.failed p e) → s.vsockState? = some (.failed p e))
    (states : ∀ s, (f s).vsockState? = s.vsockState? ∨ ∃ p q, (f s).vsockState? = some (.connected p q)) :
    Edit tid sp k (k.modifySocket id f) := by
  refine ⟨fun _ p h => ⟨p, h, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl,
    fun child => absurd isInit child, ⟨rfl, ?_, ?_, ?_⟩,
    ⟨fun _ b h => ⟨b, h, rfl, Or.inl rfl⟩, fun _ _ h n => (Option.some_ne_none _ (h.symm.trans n)).elim,
      fun _ h => h⟩⟩
  · intro sid
    change ((k.sockets.modify id f).socket? sid).isSome = (k.sockets.socket? sid).isSome
    rw [socket?_modify]
    split <;> simp
  · intro sid s' hit
    change (k.sockets.modify id f).socket? sid = some s' at hit
    rw [socket?_modify] at hit
    split at hit
    · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨s, hs, fail s⟩
    · exact ⟨s', hit, fun _ _ e => e⟩
  · intro w valid
    change (k.sockets.modify id f).socketWaitValid k.openFiles k.nextPidIdentity w = true
    have keepWith (test : Socket.VsockState → Bool) (conn : ∀ p q, test (.connected p q) = true) (s : Socket)
        (h : s.vsockState?.any test = true) : (f s).vsockState?.any test = true := by
      rcases states s with e | ⟨p, q, e⟩
      · rw [e]; exact h
      · rw [e]; simpa using conn p q
    cases w with
    | vsock v =>
      cases v with
      | connect file =>
        simp only [SocketTable.socketWaitValid] at valid ⊢
        exact waitSocket?_any_modify _ _ _ _ _ _ (keepWith _ (fun _ _ => rfl)) valid
      | send it | receive it =>
        simp only [SocketTable.socketWaitValid, Bool.and_eq_true] at valid ⊢
        exact ⟨valid.1, waitSocket?_any_modify _ _ _ _ _ _ (keepWith _ (fun _ _ => rfl)) valid.2⟩

/-! ## Values through a walk -/

/-- A kernel invariant that also bounds the value. -/
def KeepsWith (P : KernelData → Prop) {α : Type} (Q : α → Prop) (act : SysM α) : Prop :=
  ∀ {ctx v next}, P ctx.kernel → act.run ctx = .ok (v, next) → P next.kernel ∧ Q v

namespace KeepsWith
variable {P : KernelData → Prop} {α β : Type} {Q : β → Prop}

theorem ret {x : β} (q : Q x) : KeepsWith P Q (pure x) := by
  rintro _ _ _ h ⟨⟩; exact ⟨h, q⟩

theorem stop (e : Stop) : KeepsWith P Q (throw e : SysM β) := by
  rintro _ _ _ _ ⟨⟩

theorem seq {act : SysM α} {f : α → SysM β} (one : Files.WriteActions.KernelKeeps P act)
    (two : ∀ v, KeepsWith P Q (f v)) : KeepsWith P Q (act >>= f) := by
  intro ctx v next h ran
  obtain ⟨a, mid, r1, r2⟩ := run_bind_ok ran
  exact two a (one h r1) r2

theorem ite (c : Prop) [Decidable c] {yes no : SysM β} (l : c → KeepsWith P Q yes)
    (r : ¬c → KeepsWith P Q no) : KeepsWith P Q (if c then yes else no) := by
  split
  · exact l (by assumption)
  · exact r (by assumption)

end KeepsWith

/-- An early `return` of a loop, if any, is a `.returns`. -/
abbrev Early {σ : Type} (s : Option Outcome × σ) : Prop := ∀ o, s.1 = some o → ∃ v, o = Outcome.returns v

abbrev EarlyStep {σ : Type} : ForInStep (Option Outcome × σ) → Prop
  | .done s => Early s
  | .yield s => Early s

theorem loop_list {σ α : Type} {P : KernelData → Prop} (xs : List α)
    (f : α → Option Outcome × σ → SysM (ForInStep (Option Outcome × σ)))
    (each : ∀ x a, KeepsWith P EarlyStep (f x a)) :
    ∀ z : Option Outcome × σ, Early z → KeepsWith P Early (forIn xs z f) := by
  induction xs with
  | nil => intro z e; exact KeepsWith.ret e
  | cons x xs ih =>
    intro z e
    rw [List.forIn_cons]
    intro ctx v next h ran
    obtain ⟨step, mid, r1, r2⟩ := run_bind_ok ran
    obtain ⟨h1, q1⟩ := each x z h r1
    cases step with
    | done s => cases r2; exact ⟨h1, q1⟩
    | yield s => exact ih s q1 h1 r2

theorem loop_range {σ : Type} {P : KernelData → Prop} (r : Std.Legacy.Range)
    (f : Nat → Option Outcome × σ → SysM (ForInStep (Option Outcome × σ)))
    (each : ∀ x a, KeepsWith P EarlyStep (f x a)) :
    ∀ z : Option Outcome × σ, Early z → KeepsWith P Early (forIn r z f) := by
  intro z e
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop_list _ f each z e

section
variable {g : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
local notation "Run" => St g tid task (running tid entry)
local notation "RKeeps" => Files.WriteActions.KernelKeeps (St g tid task (running tid entry))

theorem Ends.retOf {o : Outcome} (h : ∃ v, o = .returns v) : Ends g tid task entry (running tid entry) (pure o) := by
  obtain ⟨v, rfl⟩ := h; exact Ends.ret v

theorem Ends.ofEarly {σ : Type} {act : SysM (Option Outcome × σ)} {k : Option Outcome × σ → SysM Outcome}
    (one : KeepsWith Run Early act)
    (none_ : ∀ s, Ends g tid task entry (running tid entry) (k (none, s)))
    (some_ : ∀ v s, Ends g tid task entry (running tid entry) (k (some (.returns v), s))) :
    Ends g tid task entry (running tid entry) (act >>= k) := by
  intro ctx out next h ran
  obtain ⟨s, mid, r1, r2⟩ := run_bind_ok ran
  obtain ⟨h1, e⟩ := one h r1
  obtain ⟨o, t⟩ := s
  cases o with
  | none => exact none_ t h1 r2
  | some o =>
    obtain ⟨v, rfl⟩ := e o rfl
    exact some_ v t h1 r2

theorem Ends.loop {σ α : Type} (xs : List α) (z : σ)
    (f : α → Option Outcome × σ → SysM (ForInStep (Option Outcome × σ))) {k : Option Outcome × σ → SysM Outcome}
    (each : ∀ x a, KeepsWith Run EarlyStep (f x a))
    (none_ : ∀ s, Ends g tid task entry (running tid entry) (k (none, s)))
    (some_ : ∀ v s, Ends g tid task entry (running tid entry) (k (some (.returns v), s))) :
    Ends g tid task entry (running tid entry) (forIn xs (none, z) f >>= k) :=
  Ends.ofEarly (loop_list xs f each _ (by intro _ h; cases h)) none_ some_

theorem Ends.loopRange {σ : Type} (r : Std.Legacy.Range) (z : σ)
    (f : Nat → Option Outcome × σ → SysM (ForInStep (Option Outcome × σ))) {k : Option Outcome × σ → SysM Outcome}
    (each : ∀ x a, KeepsWith Run EarlyStep (f x a))
    (none_ : ∀ s, Ends g tid task entry (running tid entry) (k (none, s)))
    (some_ : ∀ v s, Ends g tid task entry (running tid entry) (k (some (.returns v), s))) :
    Ends g tid task entry (running tid entry) (forIn r (none, z) f >>= k) :=
  Ends.ofEarly (loop_range r f each _ (by intro _ h; cases h)) none_ some_

/-! ## Socket steps -/

theorem keeps_held {ph : Phase} (file : OpenFileId) : Files.WriteActions.KernelKeeps (St g tid task ph)
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply keeps_read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold LinuxUser.Syscalls.Socket.heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

theorem keeps_emit {ph : Phase} (id : SocketId) (out : LinuxUser.Socket.NetworkOutput) :
    Files.WriteActions.KernelKeeps (St g tid task ph) (LinuxUser.Syscalls.Socket.Network.emit id out) := by
  rintro _ _ _ h ⟨⟩; exact h

theorem keeps_gather {ph : Phase} (buffers : List UserBuffer) (n : Nat) :
    Files.WriteActions.KernelKeeps (St g tid task ph) (LinuxUser.Syscalls.Socket.Message.gather buffers n) := by
  unfold LinuxUser.Syscalls.Socket.Message.gather
  repeat' first
    | with_reducible apply keeps_readBuffers
    | with_reducible exact keeps_read (Walk.Reads.succeeds _)
    | with_reducible exact keeps_peek _
    | with_reducible exact keeps_discardAnswer
    | with_reducible apply keeps_discard
    | (try dsimp only) <;> first
      | with_reducible apply Files.WriteActions.KernelKeeps.ret
      | with_reducible apply Files.WriteActions.KernelKeeps.stop
      | with_reducible apply Files.WriteActions.KernelKeeps.branch
      | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
      | split

/-- The receive copy (lean-x86): `scatterWithCount` of the reply's count. -/
theorem keeps_scatter (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    RKeeps (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) :=
  keeps_scatterCount _ _ _

theorem keeps_setConnected (isInit : tid = pid1) (id : SocketId) {p q} :
    RKeeps ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id
      (.connected p q)) := by
  intro c last v h ran
  have sk := Files.PreservesProtocols.setState id _ h.vsock ran
  cases ran
  exact h.step (Edit.modifySocket isInit c.kernel id _ h.vsock (fun _ _ _ e => by cases e)
    (fun _ => Or.inr ⟨p, q, rfl⟩)) rfl rfl ⟨h.ready.root, h.ready.init, h.ready.actions⟩ sk

end

end BodyWalk
end ProvableZdr.Gate.Proof.Sub.IoRetry

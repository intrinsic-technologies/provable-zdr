import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Transfers

/-! # The transfer calls on each kind of target

Regular files, AF_VSOCK sockets and driver files, then the four calls: the caller's descriptor is
never a tty, an eventfd or a timerfd (`Transfers.CallerTargets`), and every socket is AF_VSOCK
(`OnlyVsockSockets`). -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

variable {T : FileTableId}

/-! ## Regular files -/

namespace Kept

/-- A transfer's effect: a quiet change, then the description's offset. -/
theorem effectOffset {G : ProcessId} {k k' : KernelData} (same : Same k k') (v : BitVec 64)
    (id : OpenFileId) (of : OpenFile) (off : Nat) :
    Kept T G k (Effect.returning v (k'.setOpenFileOffset id of off)).kernel := by
  refine (Kept.of_same same).trans ?_
  refine Kept.of_same (Same.of_fields ?_ ?_ ?_) <;> (same_eq; done)

/-- A transfer's effect: a quiet change. -/
theorem effectPlain {G : ProcessId} {k k' : KernelData} (same : Same k k') (v : BitVec 64) :
    Kept T G k (Effect.returning v k').kernel := by
  refine (Kept.of_same same).trans ?_
  refine Kept.of_same (Same.of_fields ?_ ?_ ?_) <;> (same_eq; done)

end Kept

/-- `write`'s effect on a regular file (a copy of `Receive.safe_writeEffect`). -/
theorem writeEffect_quiet {k : KernelData} {table : FileTable}
    (context : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k context) :
    ProvableZdr.Gate.Proof.Quiet k (Write.effect k (.file context) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact Quiet.refl _
    | exact Quiet.removePrivileges ..
    | exact Quiet.offset_after (Quiet.written ..) context.openFilePresent _
    | exact Quiet.written ..
    | split

/-- `writev`'s effect on a regular file (a copy of `Receive.safe_writevEffect`). -/
theorem writevEffect_quiet {k : KernelData} {table : FileTable}
    (context : Writev.FileTarget.Context k table) (choice : Writev.FileTarget.Choice k context) :
    ProvableZdr.Gate.Proof.Quiet k (Writev.effect k (.file context) choice).kernel := by
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact Quiet.refl _
    | exact Quiet.removePrivileges ..
    | exact Quiet.offset_after (Quiet.written ..) context.openFilePresent _
    | exact Quiet.written ..
    | split

theorem reads_iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    ProvableZdr.Gate.Proof.Walk.Reads (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => simp only [checkIovecsAccess]; exact ProvableZdr.Gate.Proof.Walk.Reads.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => simp only [checkIovecsAccess]; exact ProvableZdr.Gate.Proof.Walk.Reads.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first
        | with_reducible apply ProvableZdr.Gate.Proof.Walk.Reads.access
        | with_reducible apply ih
        | reads_step

macro_rules
  | `(tactic| ctwalk_lemma) => `(tactic| with_reducible exact From.of_reads (reads_iovecsAccess _ _ _))
macro_rules
  | `(tactic| ctwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _ _); exact Kept.effectOffset (Same.copyToUser (by assumption)) _ _ _ _))
macro_rules
  | `(tactic| ctwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _ _); exact Kept.effectPlain (Same.copyToUser (by assumption)) _))
macro_rules
  | `(tactic| ctwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _ _); exact Kept.effectOffset (Same.of_quiet (Quiet.iovecs (by assumption))) _ _ _ _))
macro_rules
  | `(tactic| ctwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _ _); exact Kept.effectPlain (Same.of_quiet (Quiet.iovecs (by assumption))) _))
macro_rules
  | `(tactic| ctwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _ _); exact Kept.of_same (Same.of_quiet (writeEffect_quiet _ _))))
macro_rules
  | `(tactic| ctwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _ _); exact Kept.of_same (Same.of_quiet (writevEffect_quiet _ _))))

set_option maxHeartbeats 4000000 in
theorem readFile_walk {origin k : KernelData} {table : FileTable} (ap : Apart T .namespaceInit origin)
    (saved : Kept T .namespaceInit origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (buffer count : BitVec 64) :
    Walk.From (Kept T .namespaceInit) origin (Read.executeFile d space buffer count) := by
  unfold Read.executeFile
  repeat' ctwalk

set_option maxHeartbeats 4000000 in
theorem writeFile_walk {origin k : KernelData} {table : FileTable} (ap : Apart T .namespaceInit origin)
    (saved : Kept T .namespaceInit origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (buffer count : BitVec 64) :
    Walk.From (Kept T .namespaceInit) origin (Write.executeFile d space buffer count) := by
  unfold Write.executeFile
  repeat' ctwalk

set_option maxHeartbeats 4000000 in
theorem readvFile_walk {origin k : KernelData} {table : FileTable} (ap : Apart T .namespaceInit origin)
    (saved : Kept T .namespaceInit origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (vector : BitVec 64) (count : BitVec 32) :
    Walk.From (Kept T .namespaceInit) origin (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile
  repeat' ctwalk

theorem writevChoice_walk {origin k : KernelData} {table : FileTable}
    (ap : Apart T .namespaceInit origin) (context : Writev.FileTarget.Context k table) :
    Walk.From (Kept T .namespaceInit) origin (Writev.Choice.read k (.file context)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Walk.From (Kept T .namespaceInit) origin (α := Writev.FileTarget.Choice k context) _
  repeat' ctwalk

macro_rules
  | `(tactic| ctwalk_lemma) => `(tactic| with_reducible exact writevChoice_walk (by assumption) _)

set_option maxHeartbeats 4000000 in
theorem writevFile_walk {origin k : KernelData} {table : FileTable} (ap : Apart T .namespaceInit origin)
    (saved : Kept T .namespaceInit origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (vector : BitVec 64) (count : BitVec 32) :
    Walk.From (Kept T .namespaceInit) origin (Writev.executeFile d space vector count) := by
  unfold Writev.executeFile
  repeat' ctwalk


/-! ## Drivers and AF_VSOCK sockets -/

theorem From.driverRead {G : ProcessId} {origin : KernelData} {file : DriverFile}
    {method : TransferRequest → SysM (BitVec 64)} (found : file.read? = some method)
    (req : TransferRequest) : Walk.From (Kept T G) origin (method req) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact Walk.From.ret _

theorem From.driverWrite {G : ProcessId} {origin : KernelData} {file : DriverFile}
    {method : TransferRequest → SysM (BitVec 64)} (found : file.write? = some method)
    (req : TransferRequest) : Walk.From (Kept T G) origin (method req) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact Walk.From.ret _

theorem socketReceive_kept {origin : KernelData} (ap : Apart T .namespaceInit origin)
    (iter : SocketTransfer) (addressed : Bool) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (prior : Kept T .namespaceInit origin ctx.kernel)
    (ran : (Socket.Transfer.receive iter addressed).run ctx = .ok (out, last)) :
    Kept T .namespaceInit origin last.kernel := by
  unfold Socket.Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  refine (?_ : Walk.From (Kept T .namespaceInit) origin _) prior tail
  repeat' first
    | (with_reducible exact vsockReceive_walk ap _ _)
    | ctwalk

theorem socketSend_kept {origin : KernelData} (ap : Apart T .namespaceInit origin)
    (iter : SocketTransfer) (addressed : Bool) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (prior : Kept T .namespaceInit origin ctx.kernel)
    (ran : (Socket.Transfer.send iter addressed).run ctx = .ok (out, last)) :
    Kept T .namespaceInit origin last.kernel := by
  unfold Socket.Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  refine (?_ : Walk.From (Kept T .namespaceInit) origin _) prior tail
  repeat' first
    | (with_reducible exact vsockSend_walk ap _)
    | ctwalk

theorem socketVector_kept {origin : KernelData} (ap : Apart T .namespaceInit origin)
    (file : OpenFileId) (flags : BitVec 32) (address : BitVec 64) (count : BitVec 32) (write : Bool)
    {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (prior : Kept T .namespaceInit origin ctx.kernel)
    (ran : (Socket.Transfer.vector file flags address count write).run ctx = .ok (out, last)) :
    Kept T .namespaceInit origin last.kernel := by
  unfold Socket.Transfer.vector at ran
  obtain ⟨imported, mid, read, ran⟩ := run_bind_ok ran
  have same := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs _ _ read
  have sockets' : OnlyVsockSockets mid.kernel := by rw [same]; exact sockets
  have prior' : Kept T .namespaceInit origin mid.kernel := by rw [same]; exact prior
  cases imported with
  | failed _ => cases ran; exact prior'
  | empty => cases ran; exact prior'
  | imported iovecs =>
    dsimp only at ran
    try simp only [pure_bind] at ran
    split at ran
    · exact socketSend_kept ap _ _ sockets' prior' ran
    · exact socketReceive_kept ap _ _ sockets' prior' ran

/-! ## The calls -/

/-- A transfer body from a kernel of the child's call. -/
def AtTransfer (T : FileTableId) (body : SysM Outcome) : Prop :=
  ∀ {ctx last out}, Apart T .namespaceInit ctx.kernel → OnlyVsockSockets ctx.kernel →
    Transfers.CallerTargets ctx.kernel → body.run ctx = .ok (out, last) →
    Kept T .namespaceInit ctx.kernel last.kernel

theorem AtTransfer.retry {body : SysM Outcome} (h : AtTransfer T body) :
    AtTransfer T (growingStacks body) := by
  intro ctx next out ap socks targets ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ap socks targets ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact (Kept.grow _ _ _ _ _ _).trans
          (ih _ ((Kept.grow (T := T) (G := .namespaceInit) _ _ _ _ _ _) ap).apart
            (by unfold StackGrowth.grow; split <;> exact socks) (targets.grow _ _ _ _ _) _ ran)
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact h ap socks targets accepted
    · contradiction

theorem readBody (args : Read.Arguments) : AtTransfer T (Read.execute args) := by
  intro ctx last out ap socks targets ran
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Kept T .namespaceInit ctx.kernel mid.kernel := by rw [same]; exact .refl _
  have socks' : OnlyVsockSockets mid.kernel := by rw [same]; exact socks
  cases d with
  | none => cases ran; exact prior
  | some d =>
    dsimp only at ran
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := Transfers.checkedRead _ _ _ _ check
    cases checked with
    | error _ => cases ran; rw [same']; exact prior
    | ok acc =>
      dsimp only at ran
      unfold FileOperations.read at ran
      have prior1 : Kept T .namespaceInit ctx.kernel c1.kernel := by rw [same']; exact prior
      have socks1 : OnlyVsockSockets c1.kernel := by rw [same']; exact socks'
      split at ran <;> first
        | exact readFile_walk ap (.refl _) d space _ _ prior1 ran
        | exact (plain.1 _ (by assumption)).elim
        | exact (plain.2.1 _ (by assumption)).elim
        | exact (plain.2.2 _ (by assumption)).elim
        | exact pipeRead_walk ap _ _ _ _ _ prior1 ran
        | (cases ran; done)
        | skip
      · refine (?_ : Walk.From (Kept T .namespaceInit) ctx.kernel _) prior1 ran
        repeat' first
          | (with_reducible refine From.driverRead (by assumption) _)
          | ctwalk
      · split at ran
        · cases ran; exact prior1
        · exact socketReceive_kept ap _ _ socks1 prior1 ran

theorem writeBody (args : Write.Arguments) : AtTransfer T (Write.execute args) := by
  intro ctx last out ap socks targets ran
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Kept T .namespaceInit ctx.kernel mid.kernel := by rw [same]; exact .refl _
  have socks' : OnlyVsockSockets mid.kernel := by rw [same]; exact socks
  cases d with
  | none => cases ran; exact prior
  | some d =>
    dsimp only at ran
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := Transfers.checkedWrite _ _ _ _ check
    cases checked with
    | error _ => cases ran; rw [same']; exact prior
    | ok acc =>
      dsimp only at ran
      unfold FileOperations.write at ran
      have prior1 : Kept T .namespaceInit ctx.kernel c1.kernel := by rw [same']; exact prior
      have socks1 : OnlyVsockSockets c1.kernel := by rw [same']; exact socks'
      split at ran <;> first
        | exact writeFile_walk ap (.refl _) d space _ _ prior1 ran
        | exact (plain.1 _ (by assumption)).elim
        | exact (plain.2.1 _ (by assumption)).elim
        | exact pipeWrite_walk ap _ _ _ _ _ prior1 ran
        | exact socketSend_kept ap _ _ socks1 prior1 ran
        | (cases ran; done)
        | skip
      · refine (?_ : Walk.From (Kept T .namespaceInit) ctx.kernel _) prior1 ran
        repeat' first
          | (with_reducible refine From.driverWrite (by assumption) _)
          | ctwalk

theorem readvBody (args : Readv.Arguments) : AtTransfer T (Readv.execute args) := by
  intro ctx last out ap socks targets ran
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Kept T .namespaceInit ctx.kernel mid.kernel := by rw [same]; exact .refl _
  have socks' : OnlyVsockSockets mid.kernel := by rw [same]; exact socks
  cases d with
  | none => cases ran; exact prior
  | some d =>
    dsimp only at ran
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := Transfers.checkedReadVector _ _ check
    cases checked with
    | error _ => cases ran; rw [same']; exact prior
    | ok _ =>
      dsimp only at ran
      unfold FileOperations.readv at ran
      have prior1 : Kept T .namespaceInit ctx.kernel c1.kernel := by rw [same']; exact prior
      have socks1 : OnlyVsockSockets c1.kernel := by rw [same']; exact socks'
      split at ran <;> first
        | exact Walk.From.map _ (readvFile_walk ap (.refl _) d space _ _) prior1 ran
        | exact pipeVector_walk ap _ _ _ _ _ _ prior1 ran
        | exact socketVector_kept ap _ _ _ _ _ socks1 prior1 ran
        | (cases ran; done)
        | skip
      · refine (?_ : Walk.From (Kept T .namespaceInit) ctx.kernel _) prior1 ran
        repeat' first
          | (with_reducible refine From.driverRead (by assumption) _)
          | ctwalk

theorem writevBody (args : Writev.Arguments) : AtTransfer T (Writev.execute args) := by
  intro ctx last out ap socks targets ran
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Kept T .namespaceInit ctx.kernel mid.kernel := by rw [same]; exact .refl _
  have socks' : OnlyVsockSockets mid.kernel := by rw [same]; exact socks
  cases d with
  | none => cases ran; exact prior
  | some d =>
    dsimp only at ran
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := Transfers.checkedWriteVector _ _ check
    cases checked with
    | error _ => cases ran; rw [same']; exact prior
    | ok acc =>
      dsimp only at ran
      unfold FileOperations.writev at ran
      have prior1 : Kept T .namespaceInit ctx.kernel c1.kernel := by rw [same']; exact prior
      have socks1 : OnlyVsockSockets c1.kernel := by rw [same']; exact socks'
      split at ran <;> first
        | exact Walk.From.map _ (writevFile_walk ap (.refl _) d space _ _) prior1 ran
        | exact (plain.1 _ (by assumption)).elim
        | exact pipeVector_walk ap _ _ _ _ _ _ prior1 ran
        | exact socketVector_kept ap _ _ _ _ _ socks1 prior1 ran
        | (cases ran; done)
        | skip
      · refine (?_ : Walk.From (Kept T .namespaceInit) ctx.kernel _) prior1 ran
        repeat' first
          | (with_reducible refine From.driverWrite (by assumption) _)
          | ctwalk

section Calls
variable {k : KernelData} {raw : RawArguments}

/-- `read` (0). -/
theorem kept_read {answers cpu r} (ap : Apart T .namespaceInit k)
    (targets : Transfers.CallerTargets k) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 0 raw answers cpu = .ok r) : Kept T .namespaceInit k r.kernel :=
  dispatch_at (handler := fun raw => growingStacks (Files.Read.execute (Files.Read.Arguments.decode raw)))
    rfl (fun b => AtTransfer.retry (readBody _) ap sockets targets b) ran

/-- `write` (1). -/
theorem kept_write {answers cpu r} (ap : Apart T .namespaceInit k)
    (targets : Transfers.CallerTargets k) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) : Kept T .namespaceInit k r.kernel :=
  dispatch_at (handler := fun raw => growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw)))
    rfl (fun b => AtTransfer.retry (writeBody _) ap sockets targets b) ran

/-- `readv` (19). -/
theorem kept_readv {answers cpu r} (ap : Apart T .namespaceInit k)
    (targets : Transfers.CallerTargets k) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 19 raw answers cpu = .ok r) : Kept T .namespaceInit k r.kernel :=
  dispatch_at (handler := fun raw => growingStacks (Files.Readv.execute (Files.Readv.Arguments.decode raw)))
    rfl (fun b => AtTransfer.retry (readvBody _) ap sockets targets b) ran

/-- `writev` (20). -/
theorem kept_writev {answers cpu r} (ap : Apart T .namespaceInit k)
    (targets : Transfers.CallerTargets k) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 20 raw answers cpu = .ok r) : Kept T .namespaceInit k r.kernel :=
  dispatch_at (handler := fun raw => growingStacks (Files.Writev.execute (Files.Writev.Arguments.decode raw)))
    rfl (fun b => AtTransfer.retry (writevBody _) ap sockets targets b) ran

end Calls

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable

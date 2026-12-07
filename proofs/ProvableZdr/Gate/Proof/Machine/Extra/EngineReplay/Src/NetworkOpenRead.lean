import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkOpenChoice

/-! # N1 `open`: `Open.Choice.read` does not read the socket table

`read`: for a read-only `open`, what `Open.Choice.read` accepts on a kernel with another socket
table it accepts on the original kernel, with the same return value. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkOpen
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.FileTable

/-- `Open.Choice.read` once the path is copied. -/
def readyBody (k : KernelData) (resources : Open.Resources) (request : Open.Request) (path : List UInt8)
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

theorem read_ready {k : KernelData} {r : Open.Resources} {q : Open.Request} {path : List UInt8}
    (copied : Open.prepare k r q = .ready path) : Open.Choice.read k r q = readyBody k r q path copied := by
  unfold Open.Choice.read
  split <;> rename_i eq <;> first | (cases copied.symm.trans eq; done) | skip
  obtain rfl := Open.PreparationResult.ready.inj (copied.symm.trans eq)
  rfl

/-- `Open.Choice.read` after a fixed preparation failure. -/
def fixedBody (k : KernelData) (resources : Open.Resources) (request : Open.Request) (expected : Errno)
    (copied : Open.prepare k resources request = .fixedFailure expected) :
    SysM (Open.Choice k resources request) := do
  match ← readAnswer with
  | .error error =>
    match ← Open.FailurePacketTag.read with
    | .preparation =>
      if same : error = expected then
        return .failed expected (.preparation expected (by simp [copied]))
      else throw (.input .invalid)
    | _ => throw (.input .invalid)
  | _ => throw (.input .invalid)

/-- `Open.Choice.read` after a path preparation failure. -/
def pathBody (k : KernelData) (resources : Open.Resources) (request : Open.Request) (expected : Errno)
    (copied : Open.prepare k resources request = .pathFailure expected) :
    SysM (Open.Choice k resources request) := do
  match ← readAnswer with
  | .error error =>
    match ← Open.FailurePacketTag.read with
    | .preparation =>
      if same : error = expected then
        return .failed expected (.preparation expected (by simp [copied]))
      else if allocation : error = Errno.ENOMEM then
        return .failed error (.preparation error (by simp [copied, allocation]))
      else throw (.input .invalid)
    | _ => throw (.input .invalid)
  | _ => throw (.input .invalid)

theorem read_fixed {k : KernelData} {r : Open.Resources} {q : Open.Request} {e : Errno}
    (copied : Open.prepare k r q = .fixedFailure e) : Open.Choice.read k r q = fixedBody k r q e copied := by
  unfold Open.Choice.read
  split <;> rename_i eq <;> first | (cases copied.symm.trans eq; done) | skip
  obtain rfl := Open.PreparationResult.fixedFailure.inj (copied.symm.trans eq)
  rfl

theorem read_path {k : KernelData} {r : Open.Resources} {q : Open.Request} {e : Errno}
    (copied : Open.prepare k r q = .pathFailure e) : Open.Choice.read k r q = pathBody k r q e copied := by
  unfold Open.Choice.read
  split <;> rename_i eq <;> first | (cases copied.symm.trans eq; done) | skip
  obtain rfl := Open.PreparationResult.pathFailure.inj (copied.symm.trans eq)
  rfl

theorem read_gap {k : KernelData} {r : Open.Resources} {q : Open.Request} {reason : String}
    (copied : Open.prepare k r q = .gap reason) : Open.Choice.read k r q = throw (.gap reason) := by
  unfold Open.Choice.read
  split <;> rename_i eq <;> first | (cases copied.symm.trans eq; done) | skip
  obtain rfl := Open.PreparationResult.gap.inj (copied.symm.trans eq)
  rfl

variable {S : SocketTable} {k : KernelData} {r : Open.Resources} {q : Open.Request}

/-- lean-x86's `open` peeks at the answer after the descriptor (`peekAnswer?`), which the socket
table does not affect. -/
private theorem peekTwin : Twin S Eq peekAnswer? peekAnswer? := by
  unfold peekAnswer?
  refine Twin.bind Twin.state ?_
  intro a b same
  exact Twin.pure (by rw [same])

set_option maxHeartbeats 1000000 in
theorem read (ro : q.flags = 0x8000) :
    Twin S (SameValue k S r q) (Open.Choice.read (withSockets k S) r q) (Open.Choice.read k r q) := by
  have keeps := ro_truncates ro
  have after := ro_after ro
  cases hp : Open.prepare k r q with
  | ready path =>
    have hpj : Open.prepare (withSockets k S) r q = .ready path := hp
    rw [read_ready hpj, read_ready hp]
    unfold readyBody
    refine Twin.bind Twin.readAnswer ?_
    rintro answer _ rfl
    cases answer <;> dsimp only <;> first | exact Twin.throw _ notGrew _ | skip
    · rename_i d
      cases (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.Choice.reservation) r d with
      | none => exact Twin.throw _ notGrew _
      | some reserved =>
        dsimp only
        refine Twin.bind peekTwin ?_
        rintro next _ rfl
        cases next with
        | none => exact decode ro hp reserved none
        | some next =>
          cases next <;> dsimp only <;> first | exact Twin.throw _ notGrew _ | exact decode ro hp reserved none | skip
          refine Twin.bind Twin.readAnswer ?_
          rintro _ _ rfl
          refine Twin.bind Twin.tag ?_
          rintro tag _ rfl
          cases tag <;> dsimp only <;> first | exact Twin.throw _ notGrew _ | exact decode ro hp reserved _ | skip
          repeat' first
            | exact Twin.throw _ notGrew _
            | exact Twin.pure rfl
            | split
    · refine Twin.bind Twin.tag ?_
      rintro tag _ rfl
      cases tag <;> dsimp only <;> first | exact Twin.throw _ notGrew _ | skip
      all_goals
        repeat' first
          | exact Twin.throw _ notGrew _
          | exact Twin.pure rfl
          | contradiction
          | split
  | gap reason =>
    have hpj : Open.prepare (withSockets k S) r q = .gap reason := hp
    rw [read_gap hpj]
    exact Twin.throw _ notGrew _
  | fixedFailure e =>
    have hpj : Open.prepare (withSockets k S) r q = .fixedFailure e := hp
    rw [read_fixed hpj, read_fixed hp]
    unfold fixedBody
    refine Twin.bind Twin.readAnswer ?_
    rintro answer _ rfl
    cases answer <;> dsimp only <;> first | exact Twin.throw _ notGrew _ | skip
    refine Twin.bind Twin.tag ?_
    rintro tag _ rfl
    cases tag <;> dsimp only <;> first | exact Twin.throw _ notGrew _ | skip
    repeat' first
      | exact Twin.throw _ notGrew _
      | exact Twin.pure rfl
      | contradiction
      | split
  | pathFailure e =>
    have hpj : Open.prepare (withSockets k S) r q = .pathFailure e := hp
    rw [read_path hpj, read_path hp]
    unfold pathBody
    refine Twin.bind Twin.readAnswer ?_
    rintro answer _ rfl
    cases answer <;> dsimp only <;> first | exact Twin.throw _ notGrew _ | skip
    refine Twin.bind Twin.tag ?_
    rintro tag _ rfl
    cases tag <;> dsimp only <;> first | exact Twin.throw _ notGrew _ | skip
    repeat' first
      | exact Twin.throw _ notGrew _
      | exact Twin.pure rfl
      | contradiction
      | split

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkOpen

import ProvableZdr.Gate.Contracts.Wire.ReadyCredit

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket.Message LinuxUserProofs

/-- The allocation and copy errors accepted before any READY byte is sent.
The pinned packet allocation answers only ENOMEM (`readErrorAnswer? [.ENOMEM]`). -/
inductive ReadyFailure where
  | noMemory | copyFault | copyFaultAt

/-- `copyFaultAt` names the faulting segment (0) explicitly, as the pinned gather allows. -/
def ReadyFailure.answers : ReadyFailure → List Answer
  | .noMemory => [.error .ENOMEM]
  | .copyFault => [.value 0,.error .EFAULT]
  | .copyFaultAt => [.value 0,.error .EFAULT,.value 0]

def ReadyFailure.errno : ReadyFailure → Errno
  | .noMemory | .copyFault | .copyFaultAt => .ENOMEM

/-- `readBuffers` over one mapped buffer: the whole read, a fault at its only segment, or a
refused fault segment past it. -/
theorem mapped_buffers_run {k : KernelData} {sp addr n length} (answers : List Answer) (cpu : CpuInfo)
    (selected : k.currentSpace? = some sp) (positive : 0 < n) (room : n ≤ length)
    (range : AddressSpace.isUserRange addr n = true)
    (full : sp.accessiblePrefix k.backing .read addr n = n) (seg : Option Nat) :
    (Files.readBuffers [⟨addr,length⟩] n seg).run ⟨k,answers,[],some [],cpu⟩ =
      match seg with
      | none => .ok (some ((List.range n).map fun i => sp.readByte k.backing (addr + i)),⟨k,answers,[],some [],cpu⟩)
      | some 0 => .ok (none,⟨k,answers,[],some [],cpu⟩)
      | some _ => .error (.input .invalid) := by
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  let bytes := (List.range n).map fun i => sp.readByte k.backing (addr + i)
  have read : sp.readBytes k.backing addr n = some bytes := by
    simp [AddressSpace.readBytes,full,guard,bind,Option.bind,pure,bytes]
  have active : getAddressSpace.run ctx = .ok (sp,ctx) := by
    simp [getAddressSpace,StateT.run_bind,ctx,selected]; rfl
  have access := VM.checkUserAccess_run k sp .read addr n answers
    (growths := some []) (cpu := cpu) selected full
  change (checkUserAccess .read addr n).run ctx = .ok ((),ctx) at access
  have nonempty : length ≠ 0 := by omega
  change (Files.readBuffers _ n seg).run ctx = _
  rcases seg with _ | _ | s <;>
    simp [Files.readBuffers,List.forIn_cons,StateT.run_bind,ok_bind,Nat.ne_of_gt positive,
      nonempty,Nat.min_eq_left room,access,active,range,show ctx.kernel.backing = k.backing from rfl,read] <;> rfl

/-- The pinned gather checks for `.error EFAULT` first. It then takes an optional `.value`
segment, which must be 0 for a single buffer. -/
theorem mapped_gather_fault {k : KernelData} {sp addr n length} (rest : List Answer) (cpu : CpuInfo)
    (selected : k.currentSpace? = some sp) (positive : 0 < n) (room : n ≤ length)
    (range : AddressSpace.isUserRange addr n = true)
    (full : sp.accessiblePrefix k.backing .read addr n = n) :
    (gather [⟨addr,length⟩] n).run ⟨k,.error .EFAULT :: rest,[],some [],cpu⟩ =
      match rest with
      | .value 0 :: tail => .ok (none,⟨k,tail,[],some [],cpu⟩)
      | .value _ :: _ => .error (.input .invalid)
      | _ => .ok (none,⟨k,rest,[],some [],cpu⟩) := by
  have buffers (xs : List Answer) := mapped_buffers_run (k := k) (addr := addr) (length := length) (n := n) xs cpu selected positive room range full
  have peek (xs : List Answer) : (peekAnswers 1).run ⟨k,xs,[],some [],cpu⟩ = .ok (xs.take 1,⟨k,xs,[],some [],cpu⟩) := rfl
  have drop (a : Answer) (xs : List Answer) : (discard readAnswer).run ⟨k,a :: xs,[],some [],cpu⟩ = .ok ((),⟨k,xs,[],some [],cpu⟩) := rfl
  have disc {α : Type} (x : SysM α) (c : Context) : (discard x).run c = (fun p => ((),p.2)) <$> x.run c := rfl
  have mapOk {α β : Type} (f : α → β) (v : α) : (f <$> (Except.ok v : Except Stop α)) = .ok (f v) := rfl
  have mapErr {α β : Type} (f : α → β) (e : Stop) : (f <$> (Except.error e : Except Stop α)) = .error e := rfl
  rcases rest with _ | ⟨a,tail⟩
  · simp [gather,StateT.run_bind,StateT.run_map,peek,drop,disc,buffers,mapOk,ok_bind,Nat.ne_of_gt positive]
  · cases a with
    | value v =>
      rcases v with _ | v
      · simp [gather,StateT.run_bind,StateT.run_map,peek,drop,disc,buffers,mapOk,ok_bind,Nat.ne_of_gt positive]
      · simp [gather,StateT.run_bind,StateT.run_map,peek,drop,disc,buffers,mapOk,mapErr,ok_bind,Nat.ne_of_gt positive]
    | _ => simp [gather,StateT.run_bind,StateT.run_map,peek,drop,disc,buffers,mapOk,ok_bind,Nat.ne_of_gt positive]

/-- A mapped gather with `.ok` copies the whole slice. -/
theorem mapped_gather_success {k : KernelData} {sp addr n length} (rest : List Answer) (cpu : CpuInfo)
    (selected : k.currentSpace? = some sp) (positive : 0 < n) (room : n ≤ length)
    (range : AddressSpace.isUserRange addr n = true)
    (full : sp.accessiblePrefix k.backing .read addr n = n) :
    (gather [⟨addr,length⟩] n).run ⟨k,.ok :: rest,[],some [],cpu⟩ =
      .ok (some ((List.range n).map fun i => sp.readByte k.backing (addr + i)),⟨k,rest,[],some [],cpu⟩) := by
  have buffers (xs : List Answer) := mapped_buffers_run (k := k) (addr := addr) (length := length) (n := n) xs cpu selected positive room range full
  have peek (xs : List Answer) : (peekAnswers 1).run ⟨k,xs,[],some [],cpu⟩ = .ok (xs.take 1,⟨k,xs,[],some [],cpu⟩) := rfl
  simp [gather,StateT.run_bind,peek,buffers,ok_bind,Nat.ne_of_gt positive,readSucceedsOr,readAnswer] <;> rfl

/-- Any other answer list refuses the mapped gather. -/
theorem mapped_gather_other {k : KernelData} {sp addr n length} (answers : List Answer) (cpu : CpuInfo)
    (selected : k.currentSpace? = some sp) (positive : 0 < n) (room : n ≤ length)
    (range : AddressSpace.isUserRange addr n = true)
    (full : sp.accessiblePrefix k.backing .read addr n = n)
    (notOk : ∀ rest, answers ≠ .ok :: rest) (notFault : ∀ rest, answers ≠ .error .EFAULT :: rest) :
    ∃ err, (err = ReplyError.missing ∨ err = .invalid) ∧
      (gather [⟨addr,length⟩] n).run ⟨k,answers,[],some [],cpu⟩ = .error (.input err) := by
  have buffers (xs : List Answer) := mapped_buffers_run (k := k) (addr := addr) (length := length) (n := n) xs cpu selected positive room range full
  have peek (xs : List Answer) : (peekAnswers 1).run ⟨k,xs,[],some [],cpu⟩ = .ok (xs.take 1,⟨k,xs,[],some [],cpu⟩) := rfl
  rcases answers with _ | ⟨a,rest⟩
  · exact ⟨.missing,.inl rfl,by simp [gather,StateT.run_bind,peek,buffers,ok_bind,Nat.ne_of_gt positive]; rfl⟩
  · cases a with
    | ok => exact (notOk rest rfl).elim
    | error e =>
      have different : e.val ≠ Errno.EFAULT.val := fun eq => notFault rest (by rw [Subtype.ext eq])
      refine ⟨.invalid,.inr rfl,?_⟩
      simp [gather,StateT.run_bind,peek,buffers,ok_bind,Nat.ne_of_gt positive,different,readSucceedsOr,readAnswer,
        Answer.succeedsOr?]
      rfl
    | _ =>
      refine ⟨.invalid,.inr rfl,?_⟩
      simp [gather,StateT.run_bind,peek,buffers,ok_bind,Nat.ne_of_gt positive,readSucceedsOr,readAnswer,Answer.succeedsOr?]
      rfl

end ProvableZdr.Gate.Contracts.Wire

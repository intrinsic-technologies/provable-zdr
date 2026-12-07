import ProvableZdr.Gate.Contracts.Wire.ReadyTransfer
import ProvableZdr.Gate.Contracts.Wire.Vsock
import LinuxUserProofs.VM.DescriptorAccess
import LinuxUserProofs.VM.KvmRelease

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

/-- The iterator constructed by write(2) from a scalar user buffer. -/
abbrev writeIterator (args : RawArguments) (entry : DescriptorEntry) (file : OpenFile) :=
  Syscalls.Socket.Stream.scalar entry.openFileId (Syscalls.Socket.Message.effectiveFlags file 0)
    args.arg2 (min args.arg3.toNat maxRwCount)

/-- Resolve the writable socket in the current file table, check the user range,
and pass exactly the scalar iterator to the transport. -/
theorem write_socket_run {k : KernelData} {args : RawArguments} {table entry file sp id}
    (tableFound : k.currentFileTable? = some table)
    (descriptor : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (opened : k.openFiles.openFiles.get? entry.openFileId = some file)
    (target : file.target = .socket id) (writable : file.writable?.isSome = true)
    (space : k.currentSpace? = some sp)
    (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    (answers : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (Write.execute (Write.Arguments.decode args)).run ⟨k,answers,[],growths,cpu⟩ =
      (Syscalls.Socket.Transfer.send (writeIterator args entry file)).run ⟨k,answers,[],growths,cpu⟩ := by
  simp only [Write.execute,Write.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
    StateT.run_get,pure_bind,tableFound,space,StateT.run_pure,
    VM.descriptorContext_run k table _ entry file _ descriptor opened]
  cases hw : file.writable? with
  | none => simp [hw] at writable
  | some w =>
    simp only [checkWrite,hw,transferSupport,target,OpenTarget.properties,range,dite_true,pure_bind]
    unfold FileOperations.write
    split <;> rename_i same <;> rw [target] at same <;> cases same
    rfl

/-- Lift the transport's outcome and its event list through the stack-growth
and driver-release wrappers of syscall 1. -/
theorem execute_write_transfer {k : KernelData} {args : RawArguments} {table entry file sp id}
    (tableFound : k.currentFileTable? = some table)
    (descriptor : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (opened : k.openFiles.openFiles.get? entry.openFileId = some file)
    (target : file.target = .socket id) (writable : file.writable?.isSome = true)
    (space : k.currentSpace? = some sp)
    (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    {answers : List Answer} {cpu : CpuInfo} {outcome : Outcome} {final : KernelData} {events : List Event}
    (run : (Syscalls.Socket.Transfer.send (writeIterator args entry file)).run ⟨k,answers,[],some [],cpu⟩ =
      .ok (outcome,⟨final,[],events,some [],cpu⟩))
    (release : ∀ v, outcome = .returns v → final.allKvmReferenced = true ∧ final.currentTask?.isSome = true) :
    Syscalls.execute k 1 args answers cpu = .ok ⟨outcome,final,events⟩ := by
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  let body := Write.execute (Write.Arguments.decode args)
  have inner : body.run {ctx with failedGrowths := some []} = .ok (outcome,⟨final,[],events,some [],cpu⟩) :=
    (write_socket_run tableFound descriptor opened target writable space range _ _ _).trans
      run
  have grew := VM.growingStacks_run_ok body ctx _ _ inner
  have wrapped : (withDriverReleaseOnReturn (growingStacks body)).run ctx =
      .ok (outcome,⟨final,[],events,none,cpu⟩) := by
    cases outcome with
    | returns v =>
      obtain ⟨refs,task⟩ := release v rfl
      exact VM.withDriverReleaseOnReturn_run_returns _ _ _ _ grew refs task
    | _ =>
      simp only [withDriverReleaseOnReturn,StateT.run_bind,grew,ok_bind]
      rfl
  change runOutcome k _ (withDriverReleaseOnReturn (growingStacks body)) cpu = _
  unfold runOutcome
  change (StateT.run _ ctx >>= _) = _
  rw [wrapped]
  rfl

theorem execute_write_socket {k : KernelData} {args : RawArguments} {table entry file sp id sock st}
    (tableFound : k.currentFileTable? = some table)
    (descriptor : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (opened : k.openFiles.openFiles.get? entry.openFileId = some file)
    (target : file.target = .socket id) (writable : file.writable?.isSome = true)
    (space : k.currentSpace? = some sp)
    (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    (found : k.socket? id = some sock) (protocol : sock.protocolState = .vsock st)
    {answers : List Answer} {cpu : CpuInfo} {outcome : Outcome} {final : KernelData} {events : List Event}
    (run : (Syscalls.Socket.Vsock.send (writeIterator args entry file)).run ⟨k,answers,[],some [],cpu⟩ =
      .ok (outcome,⟨final,[],events,some [],cpu⟩))
    (release : ∀ v, outcome = .returns v → final.allKvmReferenced = true ∧ final.currentTask?.isSome = true) :
    Syscalls.execute k 1 args answers cpu = .ok ⟨outcome,final,events⟩ := by
  have flags : (writeIterator args entry file).flags &&&
      ~~~(Syscalls.Socket.Message.MSG_DONTWAIT ||| Syscalls.Socket.Message.MSG_NOSIGNAL) = 0 := by
    change Syscalls.Socket.Message.effectiveFlags file 0 &&& _ = 0
    unfold Syscalls.Socket.Message.effectiveFlags
    split <;> decide
  exact execute_write_transfer tableFound descriptor opened target writable space range
    (transfer_of_vsock opened target found protocol flags run) release

end ProvableZdr.Gate.Contracts.Wire

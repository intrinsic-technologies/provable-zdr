import ProvableZdr.Gate.Contracts.Wire.WritePolicyPacket

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs
open LinuxUser.Syscalls.Socket.Message

/-- The raw scalar write runs exactly the VSOCK handler on its answers,
including on input refusals. -/
theorem scalar_vsock_run {k : KernelData} {raw : RawArguments} {answers cpu table desc file sp id sock st}
    (tab : k.currentFileTable? = some table) (lookup : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some desc)
    (opened : k.openFiles.openFiles.get? desc.openFileId = some file) (target : file.target = .socket id)
    (writable : file.writable?.isSome = true) (found : k.socket? id = some sock) (protocol : sock.protocolState = .vsock st)
    (space : k.currentSpace? = some sp) (range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true) :
    (Write.execute (Write.Arguments.decode raw)).run ⟨k,answers,[],some [],cpu⟩ =
      (Socket.Vsock.send (writeIterator raw desc file)).run ⟨k,answers,[],some [],cpu⟩ := by
  rw [write_socket_run tab lookup opened target writable space range]
  apply transfer_of_vsock opened target found protocol _ rfl
  change effectiveFlags file 0 &&& _ = 0
  unfold effectiveFlags
  split <;> decide

/-- An accepted scalar write exhausts its packet on both the return and the
suspend paths. The handler may already have emitted bytes before suspending. -/
theorem write_packet_exhausted {k final : KernelData} {raw : RawArguments} {answers rest cpu out events r}
    (body : (Write.execute (Write.Arguments.decode raw)).run ⟨k,answers,[],some [],cpu⟩ =
      .ok (out,⟨final,rest,events,some [],cpu⟩))
    (release : ∀ v, out = .returns v → final.allKvmReferenced = true ∧ final.currentTask?.isSome = true)
    (run : Syscalls.execute k 1 raw answers cpu = .ok r) : rest = [] := by
  let handler := Write.execute (Write.Arguments.decode raw)
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  have grew := VM.growingStacks_run_ok handler ctx _ _ body
  have wrapped : (withDriverReleaseOnReturn (growingStacks handler)).run ctx =
      .ok (out,⟨final,rest,events,none,cpu⟩) := by
    cases out with
    | returns v =>
      obtain ⟨refs,task⟩ := release v rfl
      exact VM.withDriverReleaseOnReturn_run_returns _ _ _ _ grew refs task
    | _ =>
      simp only [withDriverReleaseOnReturn,StateT.run_bind,grew,ok_bind]
      rfl
  change runOutcome k answers (withDriverReleaseOnReturn (growingStacks handler)) cpu = .ok r at run
  unfold runOutcome at run
  change (StateT.run _ ctx >>= _) = _ at run
  rw [wrapped] at run
  cases rest with
  | nil => rfl
  | cons _ _ => cases run

/-- A live stream with zero credit consumes no answer. This holds both when
the caller blocks and when a nonblocking write returns EAGAIN. -/
theorem zero_credit_packet {k : KernelData} {raw : RawArguments} {answers cpu r table desc file sp id sock peer q task entry}
    (tab : k.currentFileTable? = some table) (lookup : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some desc)
    (opened : k.openFiles.openFiles.get? desc.openFileId = some file) (target : file.target = .socket id)
    (writable : file.writable?.isSome = true) (found : k.socket? id = some sock)
    (protocol : sock.protocolState = .vsock (.connected peer q))
    (space : k.currentSpace? = some sp) (range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
    (current : k.current = some pid1) (selected : k.currentTask? = some task)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false) (noKvm : VM.NoKvm k)
    (openWrite : sock.shutdown.write = false) (openPeer : q.peerReadShut = false)
    (port : peer.port ≠ 4294967295#32)
    (nonempty : (writeIterator raw desc file).remaining ≠ 0) (zero : q.sendSpace = 0)
    (run : Syscalls.execute k 1 raw answers cpu = .ok r) : FirstWritePacket answers sock q := by
  have present : k.currentTask?.isSome = true := by simp [selected]
  let it := writeIterator raw desc file
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  have conn : Connected ctx it id sock peer q := ⟨⟨file,opened,target⟩,found,protocol⟩
  have wait := (scalar_vsock_run (answers := answers) (cpu := cpu) tab lookup opened target writable found protocol space range).trans
    (send_no_credit_on_stream conn openWrite openPeer port nonempty zero)
  have exhausted : answers = [] := by
    by_cases blocking : it.flags &&& MSG_DONTWAIT = 0
    · have park := block_on_credit (ctx := ctx) it current selected phase quiet blocking
      exact write_packet_exhausted (wait.trans park) (by intro v eq; cases eq) run
    · have retry : (waitForCredit it).run ctx = .ok (.returns Errno.EAGAIN.result,ctx) := by
        simp only [waitForCredit,bne_iff_ne.mpr blocking,ite_true,show it.completed = 0 from rfl,beq_self_eq_true]
        rfl
      exact write_packet_exhausted (wait.trans retry) (fun _ _ => ⟨noKvm.allKvmReferenced,present⟩) run
  exact ⟨openWrite,openPeer,.inl (by simp [exhausted,zero])⟩

end ProvableZdr.Gate.Contracts.Wire

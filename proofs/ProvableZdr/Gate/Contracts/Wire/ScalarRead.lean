import ProvableZdr.Gate.Contracts.Wire.ReceiveEvents
import LinuxUserProofs.VM.Read

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Socket LinuxUser.Syscalls LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Socket.Message
open LinuxUser.Syscalls.Files

/-- The selected file description and connected stream used by a scalar read. -/
def ConnectedReadFd (k : KernelData) (fd : Nat) : Prop :=
  ∃ table entry opened id sock peer q, k.currentFileTable? = some table ∧
    table.descriptors.get? fd = some entry ∧ k.openFiles.openFiles.get? entry.openFileId = some opened ∧
    opened.target = .socket id ∧ k.socket? id = some sock ∧ sock.protocolState = .vsock (.connected peer q)

private theorem transfer_result {ctx it id sock peer q out last} (connected : Connected ctx it id sock peer q)
    (run : (Transfer.receive it).run ctx = .ok (out,last)) :
    last.events = ctx.events ∧ CheckedReceive it ctx.kernel last.kernel out := by
  obtain ⟨file,fd,target⟩ := connected.file
  have held : (heldSocket it.file).run ctx = .ok ((id,sock),ctx) := by
    simp only [heldSocket,StateT.run_bind,StateT.run_get,pure_bind,fd,target,OpenTarget.testSocket,
      connected.socket,StateT.run_pure]
    rfl
  unfold Transfer.receive at run
  rw [StateT.run_bind,held,ok_bind] at run
  dsimp only at run
  split at run
  · cases run
  · exact ⟨receive_events _ _ run,receive_checked connected false run⟩

/-- The suspended scalar read retains the caller's buffer and the effective
length of the syscall's sole buffer. -/
def ScalarReadWait (args : Read.Arguments) (wait : Wait) : Prop :=
  ∃ file flags, wait = .socket (.vsock (.receive
    (Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount))))

/-- A blocked scalar read can only come from the successful range check. -/
structure CheckedReadWait (args : Read.Arguments) (wait : Wait) : Prop where
  scalar : ScalarReadWait args wait
  range : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit

/-- In a positive scalar read the requested buffer is a user range and every
reported byte remains readable in the caller's space. -/
def ScalarReadback (args : Read.Arguments) (k u : KernelData) (out : Outcome) : Prop :=
  ∀ v, out = .returns v → 0 < v.toInt → Attempt.SameTables k u ∧
    args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit ∧
    ∀ t, k.currentTask? = some t → ReadablePrefix u t.space args.buffer.toNat v.toInt.toNat

private theorem no_data {args k u v} (zero : v.toInt.toNat = 0) :
    ScalarReadback args k u (.returns v) := by
  rintro _ ⟨⟩ positive
  omega

/-- The scalar read checks access and the buffer range before the socket receives.
An accepted call is silent and either blocks or returns at most its requested count. -/
theorem scalar_read_checked {ctx last : Context} {args : Read.Arguments} {out}
    (socket : ConnectedReadFd ctx.kernel args.descriptor.toNat)
    (run : (Read.execute args).run ctx = .ok (out,last)) :
    last.events = ctx.events ∧ (out = .blocked ∨ ∃ v, out = .returns v ∧ v.toInt.toNat ≤ args.count.toNat) ∧
      ReadTaskEffect (CheckedReadWait args) ctx.kernel last.kernel out ∧ ScalarReadback args ctx.kernel last.kernel out := by
  obtain ⟨table,entry,opened,id,sock,peer,q,tableAt,fd,file,target,found,connected⟩ := socket
  let d : DescriptorContext ctx.kernel table := ⟨args.descriptor.toNat,entry,opened,fd,file⟩
  have lookup := LinuxUserProofs.VM.descriptorContext_run ctx.kernel table args.descriptor.toNat entry opened ctx fd file
  have tab : getFileTable.run ctx = .ok (table,ctx) := by simp [getFileTable,StateT.run_bind,tableAt]; rfl
  simp only [Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tab,ok_bind] at run
  cases spaceAt : ctx.kernel.currentSpace? with
  | none =>
    have noSpace : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,spaceAt]; rfl
    rw [noSpace] at run; contradiction
  | some space =>
    have spaceRead : getAddressSpace.run ctx = .ok (space,ctx) := by simp [getAddressSpace,StateT.run_bind,spaceAt]; rfl
    rw [spaceRead,ok_bind] at run
    change (descriptorContext? ctx.kernel table args.descriptor.toNat).run ctx = .ok (some d,ctx) at lookup
    simp only [lookup,ok_bind] at run
    change d.openFile.target = .socket id at target
    by_cases readable : d.openFile.Readable
    · by_cases range : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true
      · have checked : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
            .ok (.ok ⟨⟨readable⟩,range⟩,ctx) := by
          simp [checkRead,OpenFile.readable?,readable,transferSupport,target,range]; rfl
        simp only [StateT.run_bind,checked,ok_bind,FileOperations.read] at run
        split at run <;> simp_all only [reduceCtorEq]
        split at run
        · cases run; exact ⟨rfl,.inr ⟨_,rfl,Nat.zero_le _⟩,.returned rfl,no_data rfl⟩
        · let it := Stream.scalar entry.openFileId (Message.effectiveFlags opened 0) args.buffer
              (min args.count.toNat maxRwCount)
          have stream : Connected ctx it id sock peer q := ⟨⟨opened,file,by assumption⟩,found,connected⟩
          obtain ⟨events,⟨result,effect⟩,back⟩ := transfer_result stream run
          have userRange : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit := by
            simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] at range
            omega
          have pages : ScalarReadback args ctx.kernel last.kernel out := by
            intro v returned _
            obtain ⟨tables,readable⟩ := back v returned
            refine ⟨tables,userRange,?_⟩
            intro t selected
            apply readable args.buffer.toNat t
            refine ⟨selected,by rfl,?_,fun i hi => nomatch hi⟩
            change args.buffer.toNat + 0 + min args.count.toNat maxRwCount ≤ _
            omega
          refine ⟨events,?_,effect.transport (.refl _) rfl (fun w eq => ⟨⟨_,_,eq⟩,userRange⟩),pages⟩
          rcases result with blocked | ⟨v,rfl,bound⟩
          · exact .inl blocked
          · exact .inr ⟨_,rfl,Nat.le_trans bound (by simpa [it,Stream.scalar] using Nat.min_le_left args.count.toNat maxRwCount)⟩
      · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
            .ok (.error Errno.EFAULT.result,ctx) := by
          simp [checkRead,OpenFile.readable?,readable,transferSupport,target,range]; rfl
        simp only [StateT.run_bind,bad,ok_bind] at run
        cases run; exact ⟨rfl,.inr ⟨_,rfl,Nat.zero_le _⟩,.returned rfl,no_data rfl⟩
    · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
          .ok (.error Errno.EBADF.result,ctx) := by simp [checkRead,OpenFile.readable?,readable]; rfl
      simp only [StateT.run_bind,bad,ok_bind] at run
      cases run; exact ⟨rfl,.inr ⟨_,rfl,Nat.zero_le _⟩,.returned rfl,no_data rfl⟩

end ProvableZdr.Gate.Contracts.Wire

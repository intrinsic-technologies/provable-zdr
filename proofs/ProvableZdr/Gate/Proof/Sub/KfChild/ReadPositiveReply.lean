import ProvableZdr.Gate.Contracts.Launch.IssuedStatus
import ProvableZdr.Gate.Contracts.Launch.MarkerReadHandler
import ProvableZdr.Gate.Contracts.Sink.Read
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1

/-! A PID-1 `read` of positive count on a nonempty pipe returns a nonzero value on its first
reply: every access failure is an errno, and the pipe read returns `EFAULT` or the consumed
length, which is positive and below `maxRwCount`. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- The value a read returns after consuming from a nonempty pipe is not zero. -/
theorem pipe_value_ne_zero (q : LinuxUser.Pipe) (n copied : Nat) (bound : n ≤ Files.maxRwCount) :
    (if q.consumedLength n copied == 0 then Errno.EFAULT.result
      else BitVec.ofNat 64 (q.consumedLength n copied)) ≠ 0 := by
  have limit := Contracts.Sink.consumedLength_bounds q n copied
  split
  · decide
  · rename_i nz
    have pos : q.consumedLength n copied ≠ 0 := by simpa using nz
    intro zero
    have eq := congrArg BitVec.toNat zero
    have small : q.consumedLength n copied < 2^64 := by
      change n ≤ 0x7ffff000 at bound
      omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at eq
    exact pos eq

/-- The first reply to PID 1's `read` of positive count on a nonempty pipe returns a nonzero
value, through stack-growth retries and every access check. -/
theorem reply_read_value {s : KernelState} {raw : RawArguments} {answers cpu r file id q}
    (selected : s.external.current = some pid1)
    (opened : LinuxUserPrelude.descriptorFile? s pid1 (raw.arg1.setWidth 32).toNat = some file)
    (pipe : file.target = .pipe id) (found : s.external.pipe? id = some q)
    (nonempty : q.isEmpty = false) (positive : raw.arg3 ≠ 0)
    (ran : Syscalls.execute s.external 0 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ v ≠ 0 := by
  obtain ⟨ctx,final,tables,files,pipes,body⟩ := MarkerHistory.read_dispatch ran
  simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at opened
  obtain ⟨t,foundT,table,tableAt,entry,fd,opened⟩ := opened
  let a := Files.Read.Arguments.decode raw
  let d : Files.DescriptorContext ctx.kernel table := ⟨_,entry,file,fd,files ▸ opened⟩
  have ftab : ctx.kernel.currentFileTable? = some table := by
    rw [tables]; simpa [KernelData.currentFileTable?,KernelData.currentTask?,selected,foundT] using tableAt
  have tb : getFileTable.run ctx = .ok (table,ctx) := by
    simp [getFileTable,StateT.run_bind,ftab]; rfl
  cases mp : ctx.kernel.currentSpace? with
  | none =>
    have missing : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace,StateT.run_bind,mp]; rfl
    simp only [Files.Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tb,ok_bind,missing] at body
    contradiction
  | some sp =>
    have space : getAddressSpace.run ctx = .ok (sp,ctx) := by
      simp [getAddressSpace,StateT.run_bind,mp]; rfl
    have look : (Files.descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d,ctx) :=
      LinuxUserProofs.VM.descriptorContext_run _ _ _ entry file ctx fd (files ▸ opened)
    have base := body
    change (Files.Read.execute a).run ctx = _ at base
    simp only [Files.Read.execute,StateT.run_bind,StateT.run_get,pure_bind,tb,ok_bind,space] at base
    change (((Files.descriptorContext? ctx.kernel table d.descriptor).run ctx).bind _) = _ at base
    rw [look] at base
    have denied {v : BitVec 64}
        (access : (Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx = .ok (.error v,ctx)) :
        r.outcome = .returns v := by
      change ((Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx >>= _) = _ at base
      rw [access] at base
      exact (congrArg Prod.fst (Except.ok.inj base)).symm
    by_cases readable : file.Readable
    · by_cases range : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true
      · have handler := status_read_handler ctx d a rfl ftab mp pipe readable range
        change (Files.Read.execute a).run ctx = _ at body
        rw [handler] at body
        have live : ctx.kernel.pipe? id = some q := by simpa [KernelData.pipe?,pipes] using found
        have count : raw.arg3.toNat ≠ 0 := fun zero => positive (BitVec.eq_of_toNat_eq (by rw [zero]; rfl))
        have pos : min a.count.toNat Files.maxRwCount ≠ 0 := by
          change min raw.arg3.toNat 0x7ffff000 ≠ 0
          omega
        obtain ⟨copied,_,_,value,_⟩ := Contracts.Sink.read_nonempty live nonempty _ _ _ _ pos body
        exact ⟨_,value,pipe_value_ne_zero q _ copied (Nat.min_le_right _ _)⟩
      · have access : (Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx =
            .ok (.error Errno.EFAULT.result,ctx) := by
          simp [Files.checkRead,d,OpenFile.readable?,readable,Files.transferSupport,pipe,range]; rfl
        exact ⟨_,denied access,by decide⟩
    · have access : (Files.checkRead "read" d a.buffer.toNat a.count.toNat).run ctx =
          .ok (.error Errno.EBADF.result,ctx) := by
        simp [Files.checkRead,d,OpenFile.readable?,readable]; rfl
      exact ⟨_,denied access,by decide⟩

/-- A reply edge of PID 1's `read` of positive count on a nonempty pipe does not observe `0`. -/
theorem reply_result_ne_zero {h w} {s u : KernelState} {answers es} {c : Call} {file : OpenFile}
    {id : PipeId} {q : LinuxUser.Pipe} (inv : Invariant installed h s w) (mi : MachineInv s)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1) (number : c.nr = 0)
    (positive : c.args.arg3 ≠ 0) (opened : (Edge.mk s (.reply answers) u es).callFile c = some file)
    (pipe : file.target = .pipe id) (found : s.external.pipe? id = some q) (nonempty : q.isEmpty = false)
    {ref : KernelData.PendingSyscall s.external pid1} {r : Syscalls.Result}
    (source : s.external.pendingSyscall? pid1 = some ref)
    (nr : c.nr = (Engine.syscallNumber ref.entry.context).toNat)
    (args : c.args = Engine.syscallArguments ref.entry.context)
    (handler : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context) c.args answers
      (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s pid1 r = .next u es) :
    c.result ≠ some 0 := by
  have zero : Engine.syscallNumber ref.entry.context = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [← nr, number]
    rfl
  have ran : Syscalls.execute s.external 0 c.args answers (Engine.cpuInfo P) = .ok r := zero ▸ handler
  obtain ⟨v,out,nz⟩ := reply_read_value ref.selected (by simpa [Edge.callFile,parent] using opened)
    pipe found nonempty positive ran
  have saved : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok r := args ▸ handler
  obtain ⟨rows,_⟩ := Fields.Pid1.replyHandler_transfer inv mi ref source (by rw [zero]; decide) saved
  have quiet : ∀ t, r.kernel.task? c.tid = some t → t.signalPending = false :=
    fun t hit => rows.quiet.not_pending (parent ▸ hit)
  have value := (Cleanup.completed_reply_observation seen out quiet (parent ▸ completed)).1
  rw [value]
  intro same
  apply nz
  apply BitVec.toInt_inj.mp
  simpa using Option.some.inj same

end ProvableZdr.Gate.Proof.Sub.KfChild

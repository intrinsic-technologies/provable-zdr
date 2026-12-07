import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadQuiet
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ScalarCopy
import ProvableZdr.Gate.Contracts.Wire.ReadReturnMemory
import ProvableZdr.Gate.Contracts.Launch.StatusHandler
import ProvableZdr.Gate.LinuxLemmas.PipeRead

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs
open Contracts Contracts.Wire
open Contracts.Attempt (run_bind_ok)

/-- A positive count reported after the pipe handler is a readable prefix of its scalar buffer. -/
def PipeReadback (addr : BitVec 64) (count : Nat) (k u : KernelData) (v : BitVec 64) : Prop :=
  v.toInt.toNat ≤ count ∧ ∀ task, k.currentTask? = some task →
    ReadablePrefix u task.space addr.toNat v.toInt.toNat

theorem reported_prefix {ctx sc final : Context} {addr : BitVec 64} {len copied : Nat}
    {q : LinuxUser.Pipe} {v : BitVec 64} (small : len < 2^63)
    (range : addr.toNat + len ≤ AddressSpace.userAddressLimit)
    (result : v = (if q.consumedLength len copied == 0 then Errno.EFAULT.result
      else BitVec.ofNat 64 (q.consumedLength len copied)))
    (positive : 0 < v.toInt)
    (scatter : (Sink.scatterRead [⟨addr.toNat,len⟩] (q.peek len)).run ctx = .ok (copied,sc))
    (spaces : final.kernel.spaces = sc.kernel.spaces) :
    PipeReadback addr len ctx.kernel final.kernel v := by
  have used := Sink.consumedLength_bounds q len copied
  have nonzero : q.consumedLength len copied ≠ 0 := by
    intro zero
    simp [zero] at result
    rw [result] at positive
    exact (by decide : ¬ 0 < Errno.EFAULT.result.toInt) positive
  simp only [beq_iff_eq, nonzero, ite_false] at result
  have below : q.consumedLength len copied < 2^64 := by omega
  have nat : v.toNat = q.consumedLength len copied := by
    simp [result,Nat.mod_eq_of_lt below]
  have repr : 2*v.toNat < 2^64 := by rw [nat]; omega
  have returned : v.toInt.toNat = q.consumedLength len copied := by
    rw [BitVec.toInt_eq_toNat_of_lt repr, Int.toNat_natCast, nat]
  rw [PipeReadback,returned]
  refine ⟨by omega,?_⟩
  intro t current
  have fits : (q.peek len).length ≤ len := by simp [Pipe.peek, Nat.min_le_left]
  rcases scalar_copy_count fits range scatter with ⟨_,zero,_⟩ | ⟨limit,copy⟩
  · omega
  obtain ⟨who,found,pages⟩ := copyToUser_readable copy
  cases Option.some.inj (found.symm.trans current)
  intro i hi
  have iCopied : i < ((q.peek len).take copied).length := by rw [List.length_take]; omega
  obtain ⟨space,mapped,read⟩ := pages i iCopied
  exact ⟨space,by simpa only [KernelData.space?,spaces] using mapped,read⟩


set_option quotPrecheck false in
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
set_option quotPrecheck false in
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass

private theorem bind_ok {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- A positive pipe pass keeps the caller's task table and its copied range, including
both epoll wakeups after consumption. The same pass runs on issue and on retry. -/
theorem pass_readback {ctx last : Context} {v : BitVec 64} (positive : 0 < v.toInt)
    {file opened id len first} {addr : BitVec 64} (small : len < 2^63)
    (range : addr.toNat + len ≤ AddressSpace.userAddressLimit)
    (run : (Pass file opened id [⟨addr.toNat,len⟩] len first).run ctx = .ok (.returns v,last)) :
    PipeReadback addr len ctx.kernel last.kernel v ∧ last.kernel.tasks = ctx.kernel.tasks ∧
      (VM.NoKvm ctx.kernel → VM.NoKvm last.kernel) := by
  rw [LinuxLemmas.PipeRead.readPass_eq] at run
  change ((PipeOf id >>= _).run ctx) = _ at run
  rw [StateT.run_bind] at run
  cases found : ctx.kernel.pipe? id with
  | none =>
    rw [(privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_absent) ctx found] at run
    contradiction
  | some q =>
    rw [(privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) ctx found,bind_ok] at run
    cases empty : q.isEmpty with
    | true =>
      simp only [empty,ite_true,StateT.run_bind,StateT.run_get,pure_bind] at run
      split at run
      · cases run; contradiction
      · split at run
        · contradiction
        · obtain ⟨_,_,_,_,_,_,out,_⟩ := Contracts.Attempt.block_run_frame run
          contradiction
    | false =>
      simp only [empty,Bool.false_eq_true,ite_false,StateT.run_bind] at run
      cases sc : (Sink.scatterRead [⟨addr.toNat,len⟩] (q.peek len)).run ctx with
      | error err => rw [sc] at run; contradiction
      | ok pair =>
        obtain ⟨copied, after⟩ := pair
        rw [sc,bind_ok] at run
        let used := q.consumedLength len copied
        let newPipe := q.consume used
        let saved := {after with kernel.pipes := after.kernel.pipes.insert id newPipe}
        let woke := {saved with kernel := saved.kernel.notifyPipeWriters id (Poll.writableMask.setWidth 32)}
        let vout := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
        have tables : after.kernel.tasks = ctx.kernel.tasks ∧ (VM.NoKvm ctx.kernel → VM.NoKvm after.kernel) := by
          have fits : (q.peek len).length ≤ len := by simp [Pipe.peek, Nat.min_le_left]
          rcases scalar_copy_count fits range sc with ⟨_,_,eq⟩ | ⟨_,copy⟩
          · rw [eq]; exact ⟨rfl,fun safe => safe⟩
          · have kept := (Contracts.Attempt.copyToUser_frame copy).1
            exact ⟨kept.tasks, fun safe => ⟨fun i f h => safe.files i f (kept.openFiles ▸ h), kept.kvm ▸ safe.vms⟩⟩
        have done_ {final : Context} (value : Outcome.returns vout = .returns v)
            (spaces : final.kernel.spaces = after.kernel.spaces)
            (tasks : final.kernel.tasks = after.kernel.tasks)
            (safe : VM.NoKvm after.kernel → VM.NoKvm final.kernel) :
            PipeReadback addr len ctx.kernel final.kernel v ∧ final.kernel.tasks = ctx.kernel.tasks ∧
              (VM.NoKvm ctx.kernel → VM.NoKvm final.kernel) :=
          ⟨reported_prefix small range (Outcome.returns.inj value).symm positive sc spaces,
            tasks.trans tables.1,safe ∘ tables.2⟩
        change ((if q.isFull && decide (newPipe.buffers.length < q.buffers.length)
          then _ else _ : SysM Syscalls.Outcome).run saved) = _ at run
        split at run
        all_goals
          change ((if !first && !newPipe.isEmpty then _ else _ : SysM Syscalls.Outcome).run _) = _ at run
          split at run
          all_goals
            obtain ⟨value,rfl⟩ := Prod.mk.inj (Except.ok.inj run)
            refine done_ value ?_ ?_ ?_ <;> try rfl
            intro safe
            have stored : VM.NoKvm saved.kernel := ⟨safe.files,safe.vms⟩
            have wokeSafe : VM.NoKvm woke.kernel := VM.noKvm_mapEpolls (k := saved.kernel) stored _
            first
            | exact stored
            | exact wokeSafe
            | exact VM.noKvm_mapEpolls (k := saved.kernel) stored _
            | exact VM.noKvm_mapEpolls (k := woke.kernel) wokeSafe _


/-- The scalar read either takes the same pass as a blocked retry, or returns zero or an error
before touching its buffer. -/
theorem issued_pipe_readback {ctx last : Context} {v : BitVec 64} {file opened id} {addr count : BitVec 64}
    (positive : 0 < v.toInt) (range : addr.toNat + count.toNat ≤ AddressSpace.userAddressLimit)
    (run : (Pipe.read file opened id addr count).run ctx = .ok (.returns v,last)) :
    PipeReadback addr count.toNat ctx.kernel last.kernel v ∧ last.kernel.tasks = ctx.kernel.tasks ∧
      (VM.NoKvm ctx.kernel → VM.NoKvm last.kernel) := by
  let len := min count.toNat maxRwCount
  have length : len ≤ count.toNat := Nat.min_le_left _ _
  have small : len < 2^63 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
  change (if len == 0 then pure (Syscalls.Outcome.returns 0) else (PipeOf id >>= _)).run ctx = _ at run
  split at run
  · cases run; contradiction
  · rw [StateT.run_bind] at run
    cases found : ctx.kernel.pipe? id with
    | none =>
      rw [(privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_absent) ctx found] at run
      contradiction
    | some p =>
      rw [(privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) ctx found,bind_ok] at run
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
      split at run
      · cases run; exact (by decide : ¬ 0 < Errno.EAGAIN.result.toInt) positive |>.elim
      · obtain ⟨⟨bound,read⟩,tasks,safe⟩ :=
          pass_readback (file := file) (opened := opened) (id := id) (addr := addr) (first := true)
            positive small (by omega) run
        exact ⟨⟨Nat.le_trans bound length,read⟩,tasks,safe⟩

/-- The descriptor lookup, permission test and user-range check precede the actual pipe copy. -/
theorem read_body_positive {ctx last : Context} {v : BitVec 64} (args : Read.Arguments)
    (pipe : Nsm.PipeFd args.descriptor.toNat ctx.kernel) (positive : 0 < v.toInt)
    (ran : (Read.execute args).run ctx = .ok (.returns v,last)) :
    args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit ∧
      PipeReadback args.buffer args.count.toNat ctx.kernel last.kernel v ∧ last.kernel.tasks = ctx.kernel.tasks ∧
      (VM.NoKvm ctx.kernel → VM.NoKvm last.kernel) := by
  unfold Read.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,c1,tableRun,tail⟩ := run_bind_ok tail
  obtain ⟨rfl,tableAt⟩ := Transfers.run_getFileTable tableRun
  obtain ⟨space,c2,spaceRun,tail⟩ := run_bind_ok tail
  obtain ⟨choice,c3,fdRun,tail⟩ := run_bind_ok tail
  have kernel := (Walk.Reads.descriptor _ _ _ fdRun).trans (Walk.Reads.space spaceRun)
  cases choice with
  | none => cases tail; exact (by decide : ¬ 0 < Errno.EBADF.result.toInt) positive |>.elim
  | some d =>
    have fd := Transfers.run_descriptorContext fdRun
    obtain ⟨p,target⟩ := pipe table d.entry d.openFile tableAt (fd ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at tail
    obtain ⟨check,mid,checked,tail⟩ := run_bind_ok tail
    have same := (Transfers.checkedRead _ _ _ _ checked).trans kernel
    cases check with
    | error err =>
      cases tail
      by_cases readable : d.openFile.Readable
      · by_cases fits : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true
        · have good : (checkRead "read" d args.buffer.toNat args.count.toNat).run c3 =
              .ok (.ok ⟨⟨readable⟩,fits⟩,c3) := by
              simp [checkRead,OpenFile.readable?,readable,transferSupport,target,fits]; rfl
          rw [good] at checked
          cases checked
        · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run c3 =
              .ok (.error Errno.EFAULT.result,c3) := by
              simp [checkRead,OpenFile.readable?,readable,transferSupport,target,fits]; rfl
          rw [bad] at checked
          cases checked
          exact (by decide : ¬ 0 < Errno.EFAULT.result.toInt) positive |>.elim
      · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run c3 =
            .ok (.error Errno.EBADF.result,c3) := by simp [checkRead,OpenFile.readable?,readable]; rfl
        rw [bad] at checked
        cases checked
        exact (by decide : ¬ 0 < Errno.EBADF.result.toInt) positive |>.elim
    | ok access =>
      have range := access.2
      simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] at range
      have fits : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit := by omega
      refine ⟨fits,?_⟩
      change (FileOperations.read d space args.buffer args.count access).run mid = .ok (.returns v,last) at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | (rename_i alternative; rw [target] at alternative; contradiction)
        | (simpa only [same] using issued_pipe_readback positive fits tail)
        | contradiction

end ProvableZdr.Gate.Proof.Sub.HandlerWalks

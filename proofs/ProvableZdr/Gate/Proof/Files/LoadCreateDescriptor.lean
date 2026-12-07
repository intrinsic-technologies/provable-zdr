import ProvableZdr.Gate.Proof.Files.CreateDispatch
import ProvableZdr.Gate.Proof.Files.WeightsBirth
import ProvableZdr.Gate.Proof.Files.WeightsResultHistory
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel

/-! # Return value and descriptor of the LOAD creating open -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open scoped LinuxUserProofs.VM.FileTableOrder

/-! ### The dispatch -/

/-- Copy of the private `resources_limit` (`ReceiveWeightsOpenRun.lean`). -/
private theorem resources_limit {ctx last : Context} {rs : Open.Resources}
    (ok : Open.Resources.read.run ctx = .ok (rs,last)) : rs.descriptorLimit ≤ 2^64 := by
  unfold Open.Resources.read getCurrentTask getProcess getAddressSpace getFileTable getFsContext at ok
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ok
  cases task : ctx.kernel.currentTask? with
  | none => rw [task] at ok; contradiction
  | some t =>
    rw [task] at ok
    cases proc : ctx.kernel.currentProcess? with
    | none => simp only [StateT.run_pure,pure_bind,proc] at ok; contradiction
    | some pr =>
      simp only [StateT.run_pure,pure_bind,proc,Recorded.require,liftRequire] at ok
      cases limit : (Open.nofileLimit pr).requireExcept .openNofile with
      | error err => rw [limit] at ok; contradiction
      | ok lim =>
        have small : lim ≤ 2^64 := by
          unfold Open.nofileLimit at limit
          generalize raw : pr.limits.limit RLIMIT_NOFILE = fact at limit
          obtain ⟨opt⟩ := fact
          cases opt with
          | none => contradiction
          | some actual =>
            change Except.ok (ε := MissingFact) actual.soft.toNat = .ok lim at limit
            cases limit
            exact Nat.le_of_lt actual.soft.isLt
        rw [limit] at ok
        cases space : ctx.kernel.currentSpace? <;>
          simp only [StateT.run_pure,pure_bind,space] at ok <;> try contradiction
        cases table : ctx.kernel.currentFileTable? <;>
          simp only [StateT.run_pure,pure_bind,table] at ok <;> try contradiction
        cases fs : ctx.kernel.currentFsContext? <;>
          simp only [StateT.run_pure,pure_bind,fs] at ok <;> try contradiction
        cases ok
        exact small

/-- Copy of `Files.create_dispatch_tables`, keeping the descriptor limit. -/
private theorem create_dispatch_limit {h s} (layout : Control.ImageLayout h s) {t sp}
    (noKvm : VM.NoKvm s.external)
    (active : s.external.currentTask? = some t) (space : t.space = ⟨0⟩)
    (vm : s.external.space? ⟨0⟩ = some sp) {raw : RawArguments}
    (ptr : raw.arg1 = 0x4070ef) (flags : raw.arg2 = 0x800c1) (mode : raw.arg3 = 0o444)
    {answers cpu result} (done : Syscalls.execute s.external 2 raw answers cpu = .ok result) :
    ∃ (rs : Open.Resources) (choice : Open.Choice s.external rs Files.createRequest),
      rs.fileTableId = t.fileTable ∧ s.external.currentFileTable? = some rs.fileTable ∧
      rs.descriptorLimit ≤ 2^64 ∧
      result.kernel = (Open.effect s.external rs Files.createRequest choice).kernel ∧
      result.outcome = .returns (Open.effect s.external rs Files.createRequest choice).value := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨value,last,fd,post,ran,out,sweep,endState⟩ := Files.dispatch_return which done
  have req : (Open.Arguments.decode raw).toRequest = Files.createRequest := by
    simp only [Open.Arguments.decode,ptr,flags,mode]; rfl
  change (growingStacks (Open.Arguments.decode raw).toRequest.execute).run _ = _ at ran
  rw [req] at ran
  obtain ⟨after,body,same⟩ := Files.body_at_first_attempt _
    ((privconst% ProvableZdr.Gate.Proof.Files.CreateDispatch ProvableZdr.Gate.Proof.Files.request_no_growth)
      layout rfl active space vm) ran
  obtain ⟨rs,choice,⟨before,resource⟩,effect,valueEq⟩ := Files.open_run_effect body
  have limit := resources_limit resource
  obtain ⟨_,caller,found,_,tableId,_,table,_⟩ := Files.open_resources_of_ok resource
  change s.external.currentTask? = some caller at found
  cases Option.some.inj (active.symm.trans found)
  have noDriver : VM.NoKvm last.kernel := by
    rw [← same,effect]
    exact Files.create_choice_no_kvm noKvm rs choice
  have preserved : (Driver.releaseUnheld fd).run last = .ok ((),last) :=
    VM.releaseUnheld_run_of_allKvmReferenced fd last noDriver.allKvmReferenced
  rw [preserved] at sweep
  cases sweep
  exact ⟨rs,choice,tableId,table,limit,endState.trans (same.symm.trans effect),
    out.trans (congrArg Outcome.returns valueEq)⟩

/-! ### The created descriptor -/

/-- Copy of the private `installed_lookup` (`ReceiveWeightsOpenFd.lean`). -/
private theorem installed_lookup (s : KernelState) (k : KernelData) (id : FileTableId) (fd : Nat)
    (file : OpenFile) (clo : Bool) {t : Task} {ft : FileTable}
    (pid : k.task? pid1 = some t) (tid : t.fileTable = id) (ftab : k.fileTables.get? id = some ft) :
    descriptorFile? {s with external := k.installOpenFile id fd file clo} pid1 fd = some file := by
  have proc : (k.installOpenFile id fd file clo).task? pid1 = some t := pid
  have tbl : (k.installOpenFile id fd file clo).fileTable? id = some (ft.insert fd ⟨k.freshOpenFile,clo⟩) := by
    change (k.fileTables.modify id _).get? id = _
    simp [show k.fileTables[id]? = some ft from ftab]
  unfold descriptorFile?
  simp only [proc,bind,Option.bind,tid,tbl]
  change ((ft.descriptors.insert fd _).get? fd).bind
      (fun desc => (k.openFiles.openFiles.insert k.freshOpenFile file).get? desc.openFileId) = some file
  simp [Std.TreeMap.getElem?_insert]

/-- The open file the creating open installs. -/
def createdOpen (file : FileId) : OpenFile :=
  { target := .file file, offset := 0, status := Open.openStatus Files.createRequest.flags }

theorem createdOpen_writable (file : FileId) : (createdOpen file).Writable := by
  unfold OpenFile.Writable OpenFile.hasFlag createdOpen
  dsimp only
  decide

/-- A creating open with a nonnegative result installed the fresh file at that descriptor,
and moved the inode cursor past the fresh identity. -/
private theorem created_effect {s : KernelState} {rs : Open.Resources} {task : Task}
    (choice : Open.Choice s.external rs Files.createRequest)
    (pid : s.external.task? pid1 = some task) (tid : task.fileTable = rs.fileTableId)
    (table : s.external.fileTables.get? rs.fileTableId = some rs.fileTable)
    (limit : rs.descriptorLimit ≤ 2^64)
    (nonneg : 0 ≤ (Open.effect s.external rs Files.createRequest choice).value.toInt) :
    descriptorFile? {s with external := (Open.effect s.external rs Files.createRequest choice).kernel}
        pid1 (Open.effect s.external rs Files.createRequest choice).value.toNat =
      some (createdOpen s.external.freshFile) ∧
    (Open.effect s.external rs Files.createRequest choice).kernel.fileSystem.nextFile =
      s.external.freshFile + 1 := by
  cases choice with
  | openedExisting reserve path copied file md target after opened kernel opening =>
    let req := (Open.Arguments.mk 0x4070ef 0x800c1 0o444).toRequest
    change Open.lookup _ _ req path = _ at target
    unfold Open.lookup at target
    simp only [show req.pathOnly = false by decide +kernel,show req.creates = true by decide +kernel,
      show req.exclusive = true by decide +kernel,Bool.false_eq_true,Bool.and_self,↓reduceIte] at target
    repeat first | contradiction | split at target
  | created reservation path copied parent name dir target inode fresh =>
    have bound := reservation.lowest
    change (_ && _ && _ && _) = true at bound
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
    have fits : reservation.descriptor < 2^64 := Nat.lt_of_lt_of_le bound.1.1.2 limit
    refine ⟨?_, rfl⟩
    change descriptorFile? _ pid1 (BitVec.ofNat 64 reservation.descriptor).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    exact installed_lookup s _ rs.fileTableId reservation.descriptor _ _ pid tid table
  | failed err failure =>
    change 0 ≤ err.result.toInt at nonneg
    rw [BitVec.toInt_eq_toNat_cond, LinuxUserProofs.VM.Syscalls.Errno.result_toNat] at nonneg
    have := err.property
    split at nonneg <;> omega

/-- PID 1's descriptor table through the user return of a quiet, unregistered caller. -/
private theorem complete_descriptor {s u : KernelState} {r : Result} {value : BitVec 64} {es}
    (out : r.outcome = .returns value)
    (live : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseq = none)
    (done : Engine.completeSyscall P s pid1 r = .next u es) (fd : Nat) :
    descriptorFile? u pid1 fd = descriptorFile? {s with external := r.kernel} pid1 fd := by
  obtain ⟨caller,present,finished⟩ := Files.quiet_user_return out (fun t h => (live t h).1) done
  let ret := Engine.resumeSyscall {s with external := r.kernel} caller
    (Engine.returnFromSyscall caller.entry value)
  have current : ret.external.task? pid1 = some {caller.task with phase := Task.Phase.user} := present
  change Rseq.onUserReturn pid1 (.next ret r.events) = .next u es at finished
  have old : r.kernel.task? pid1 = some caller.task := Option.get_mem caller.present
  have retExt : ret.external = r.kernel.setTask pid1 {caller.task with phase := Task.Phase.user} := rfl
  rcases Files.unregistered_user_return current (live _ old).2 finished with kept | cleared
  · unfold descriptorFile?
    simp only [kept, retExt, task?_setTask, ite_true, old]
    try rfl
  · unfold descriptorFile?
    simp only [cleared, retExt, task?_modifyTask, task?_setTask, ite_true, Option.map_some, old]
    try rfl

/-! ### The created file -/

/-- A nonnegative return installs the descriptor in RAX and creates an unmapped fresh inode. -/
theorem createDescriptor_nonneg {h s w answers u es c} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (c1 : c.args.arg1 = 0x4070ef) (c2 : c.args.arg2 = 0x800c1) (c3 : c.args.arg3 = 0o444)
    (value : c.result = some (u.regValue .rax).toInt) (nonneg : 0 ≤ (u.regValue .rax).toInt) :
    descriptorFile? u pid1 (u.regValue .rax).toNat = some (createdOpen s.external.freshFile) ∧
    u.external.fileSystem.nextFile = s.external.freshFile + 1 ∧
    VM.NoFileMappings u.external s.external.freshFile := by
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_,_,_,sp,_,vm,_⟩ := layout.source
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  have current : s.external.current = some pid1 :=
    (Files.actor_of_call call).trans (congrArg some pid)
  have active : s.external.currentTask? = some t := by
    simp [KernelData.currentTask?,current,task]
  obtain ⟨r,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call pid
  rw [nr] at dispatch
  obtain ⟨tasks,_,_⟩ := Files.open_dispatch_tables dispatch
  obtain ⟨rs,choice,tableId,current_table,limit,kernel,out⟩ :=
    create_dispatch_limit layout inv.endpoint.noKvm active (layout.taskSpace t task) vm c1 c2 c3
      dispatch
  have live : ∀ a, r.kernel.task? pid1 = some a → a.signalPending = false ∧ a.rseq = none := by
    intro a found
    have before : s.external.task? pid1 = some a := by
      simpa only [KernelData.task?,tasks] using found
    exact ⟨inv.endpoint.pid1Quiet.not_pending before, (Receive.pid1_rseq_none mi before).1⟩
  -- the returned value
  have result := Files.quiet_reply_result call pid out (fun a found => (live a found).1) complete
  rw [value] at result
  have raxEq : u.regValue .rax = (Open.effect s.external rs Files.createRequest choice).value :=
    BitVec.toInt_inj.mp (Option.some.inj result)
  -- the descriptor
  have table : s.external.fileTables.get? rs.fileTableId = some rs.fileTable := by
    simpa [KernelData.currentFileTable?,active,KernelData.fileTable?,tableId] using current_table
  obtain ⟨installed, moved⟩ := created_effect (s := s) choice task tableId.symm table limit
    (by rw [← raxEq]; exact nonneg)
  have fdU : descriptorFile? u pid1 (u.regValue .rax).toNat = some (createdOpen s.external.freshFile) := by
    rw [complete_descriptor out live complete, kernel, raxEq]
    exact installed
  have frame := Files.quiet_complete_frame out (fun a found => (live a found).1) complete
  refine ⟨fdU, by rw [frame.filesystem, kernel, moved], ?_⟩
  obtain ⟨_, _, uSpaces⟩ := Files.quiet_return_vm_tables out live complete
  unfold VM.NoFileMappings
  rw [uSpaces, kernel, (Files.create_choice_pages s.external rs choice).1]
  exact Files.fresh_file_unmapped s.external

/-- A descriptor outside PID 1's measured slots can only be an error return. -/
theorem createResult_negative {h s w answers u es c} (inv : Invariant installed h s w)
    (mi : MachineInv s) (after : MachineInv u)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (c1 : c.args.arg1 = 0x4070ef) (c2 : c.args.arg2 = 0x800c1) (c3 : c.args.arg3 = 0o444)
    (value : c.result = some (u.regValue .rax).toInt) (large : 0x7fffffff < (u.regValue .rax).toNat) :
    (u.regValue .rax).toInt < 0 := by
  apply Classical.byContradiction
  intro nonneg
  have nonneg : 0 ≤ (u.regValue .rax).toInt := by omega
  have got := (createDescriptor_nonneg inv mi step call pid nr c1 c2 c3 value nonneg).1
  have high : 8 ≤ (u.regValue .rax).toNat := Nat.le_trans (by decide : 8 ≤ 0x7fffffff) (Nat.le_of_lt large)
  rw [after.fds.1.2.2.2.2.2.2.2.2 (u.regValue .rax).toNat high] at got
  cases got

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt

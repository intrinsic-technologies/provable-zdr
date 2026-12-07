import ProvableZdr.Gate.Proof.Files.SocketCreate
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs
import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.ChildSocket
import LinuxUserProofs.VM.Reply
import LinuxUserProofs.VM.OpenFresh

/-! # Boot ledger: the kernel walk of PID 1's `socket` (41)

`socket_body_post`: the socket handler keeps the task table, the selected task and the NSM log,
and a non-negative result is a descriptor of the caller's table naming a fresh socket. -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open scoped LinuxUserProofs.VM.FileTableOrder
theorem errno_big (e : Errno) : ¬ e.result.toNat < 2^63 := by
  rw [LinuxUserProofs.VM.Syscalls.Errno.result_toNat]
  have := e.property
  omega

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

open Walk Transfers

/-- What the socket handler leaves. -/
structure SocketPost (k u : KernelData) (v : BitVec 64) : Prop where
  tasks : u.tasks = k.tasks
  current : u.current = k.current
  nsm : u.drivers.nsmRequests = k.drivers.nsmRequests
  fd : v.toNat < 2^63 → k.current = some pid1 → ∀ s : KernelState,
    ∃ id status, descriptorFile? {s with external := u} pid1 v.toNat =
      some { target := .socket id, offset := 0, status := status } ∧ FreshSocket u id

theorem socket_body_post {c last : Context} {v : BitVec 64} (args : Socket.Create.Arguments)
    (initial : ∀ {ctx last sock}, (Socket.Create.sockCreate args).run ctx = .ok (.ok sock,last) →
      sock.protocolState = .vsock .unconnected)
    (ran : (Socket.Create.execute args).run c = .ok (v, last)) : SocketPost c.kernel last.kernel v := by
  unfold Socket.Create.execute at ran
  split at ran
  · cases ran
    exact ⟨rfl, rfl, rfl, fun big => (errno_big _ big).elim⟩
  · obtain ⟨created,c1,made,rest⟩ := run_bind_ok ran
    have first := Installs.Reads.sockCreate args made
    cases created with
    | error e =>
      cases rest
      exact ⟨congrArg KernelData.tasks first, congrArg KernelData.current first,
        congrArg (fun k : KernelData => k.drivers.nsmRequests) first, fun big => (errno_big _ big).elim⟩
    | ok sock =>
      dsimp only at rest
      obtain ⟨tab,c2,table,afterTable⟩ := run_bind_ok rest
      obtain ⟨rfl,tabled⟩ := run_getFileTable table
      obtain ⟨limit,c3,limits,afterLimit⟩ := run_bind_ok afterTable
      have eq3 := (Reads.limit _ limits).trans first
      obtain ⟨ctx,c4,get,afterGet⟩ := run_bind_ok afterLimit
      cases get
      obtain ⟨choice,c5,choose,afterChoice⟩ := run_bind_ok afterGet
      have eq5 := (Reads.reservation _ _ _ _ choose).trans eq3
      cases choice with
      | failed failure =>
        cases afterChoice
        exact ⟨congrArg KernelData.tasks eq5, congrArg KernelData.current eq5,
          congrArg (fun k : KernelData => k.drivers.nsmRequests) eq5, fun big => (errno_big _ big).elim⟩
      | reserved res =>
        obtain ⟨t,c6,atT,afterTask⟩ := run_bind_ok afterChoice
        obtain ⟨eqT,caller⟩ := run_getCurrentTask atT
        subst c6
        obtain ⟨_,c7,checked,afterCheck⟩ := run_bind_ok afterTask
        have fileCheck : c7.kernel = c5.kernel :=
          Walk.Reads.discard Installs.Reads.fileAllocError checked
        have tail := run_get_bind afterCheck
        simp only [SocketTable.allocate] at tail
        try dsimp only at tail
        obtain ⟨_,c8,placed,done_⟩ := run_bind_ok tail
        cases done_
        cases placed
        have protocol := initial made
        rw [fileCheck]
        try dsimp only
        refine ⟨(congrArg KernelData.tasks eq5 : c5.kernel.tasks = c.kernel.tasks),
          (congrArg KernelData.current eq5 : c5.kernel.current = c.kernel.current),
          (congrArg (fun k : KernelData => k.drivers.nsmRequests) eq5 :
            c5.kernel.drivers.nsmRequests = c.kernel.drivers.nsmRequests), fun _ cur s => ?_⟩
        have selected : c5.kernel.current = some pid1 := eq5 ▸ cur
        have row : c5.kernel.task? pid1 = some t := by
          simpa [KernelData.currentTask?,selected] using caller
        have origTable : c5.kernel.fileTable? t.fileTable = some tab := by
          have tabAt : c5.kernel.currentFileTable? = some tab := eq5 ▸ first ▸ tabled
          simpa [KernelData.currentFileTable?,caller] using tabAt
        have bound := res.lowest
        change (_ && _ && _ && _) = true at bound
        simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
        have fits : res.descriptor < 2^64 := Nat.lt_of_lt_of_le bound.1.1.2 (by
          have := (limit.soft).isLt
          omega)
        refine ⟨c5.kernel.sockets.nextSocket, args.status, ?_,
          { sock with inodeOwner := some (t.credentials.fsuid, t.credentials.fsgid) }, ?_, protocol⟩
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
          exact installed_lookup s _ t.fileTable res.descriptor _ _ (t := t) (ft := tab) row rfl origTable
        · change (c5.kernel.sockets.sockets.insert c5.kernel.sockets.nextSocket _)[c5.kernel.sockets.nextSocket]? = some _
          simp

end ProvableZdr.Gate.Proof.Boot.K2c

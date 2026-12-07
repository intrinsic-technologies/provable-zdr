import ProvableZdr.Gate.Proof.Sub.ChildSetup.PeerChannels
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentAllocateChannels
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra ChildTrack Procs
open Files.WriteActions (KernelKeeps)

/-- Socket creation and pipe2 both allocate fresh descriptions in the caller's
table. Retaining capacity may edit the caller's table on a failed allocation. -/
private structure State (k u : KernelData) (owner : FileTableId) : Prop where
  tasks : u.tasks = k.tasks
  current : u.current = k.current
  cwd : u.fsContexts = k.fsContexts
  tables : ∀ id, id ≠ owner → u.fileTable? id = k.fileTable? id
  files : ∀ id file, k.openFiles.openFiles.get? id = some file → u.openFiles.openFiles.get? id = some file
  free : VM.NoKvm u

private theorem same {k m u owner} (h : State k m owner) (tasks : u.tasks = m.tasks := by rfl)
    (current : u.current = m.current := by rfl) (cwd : u.fsContexts = m.fsContexts := by rfl)
    (tables : u.fileTables = m.fileTables := by rfl) (files : u.openFiles = m.openFiles := by rfl)
    (vms : u.drivers.kvm.vms = m.drivers.kvm.vms := by rfl) : State k u owner :=
  ⟨tasks.trans h.tasks,current.trans h.current,cwd.trans h.cwd,fun id ne => by
    simpa only [KernelData.fileTable?,tables] using h.tables id ne,
    fun id f hit => files ▸ h.files id f hit,⟨by simpa only [files] using h.free.files,by simpa only [vms] using h.free.vms⟩⟩

private theorem modify {k m owner} (h : State k m owner) (f : FileTable → FileTable) :
    State k (m.modifyFileTable owner f) owner :=
  ⟨h.tasks,h.current,h.cwd,fun id ne => by simpa only [fileTable?_modifyFileTable,ite_eq_right ne] using h.tables id ne,
    h.files,⟨h.free.files,h.free.vms⟩⟩

private theorem memory {base k u owner} (h : State base k owner) (frame : MemoryFrame k u) : State base u owner := by
  cases frame; exact same h

private theorem install {k m owner} (h : State k m owner) (fd file flag) (plain : ∀ obj, file.target ≠ .driver (.kvm obj)) :
    State k (m.installOpenFile owner fd file flag) owner := by
  refine ⟨h.tasks,h.current,h.cwd,?_,?_,⟨?_,h.free.vms⟩⟩
  · intro id ne
    change (m.modifyFileTable owner _).fileTable? id = _
    simpa only [fileTable?_modifyFileTable,ite_eq_right ne] using h.tables id ne
  · intro id old hit
    have atMid := h.files id old hit
    have ne : id ≠ m.freshOpenFile := by
      rintro rfl
      rw [VM.freshOpenFile_get?] at atMid
      contradiction
    simpa only [openFiles_installOpenFile,ite_eq_right ne] using atMid
  · intro id opened hit
    rw [openFiles_installOpenFile] at hit
    split at hit
    · cases hit; exact plain
    · exact h.free.files _ _ hit

theorem allocation {s : KernelState} {answers cpu r tid t} (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external pid1) (found : r.kernel.task? tid = some t)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [41,293])
    (run : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context) answers cpu = .ok r) :
    ∃ before, s.external.task? tid = some before ∧ PeerChannels s.external r.kernel before t := by
  let S k := State s.external k call.task.fileTable
  have start : S s.external := ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ hit => hit,mi.pid1.noKvm⟩
  have actor {k t} (h : S k) (current : k.currentTask? = some t) : t.fileTable = call.task.fileTable := by
    have source : k.task? pid1 = some call.task := by
      simpa only [KernelData.task?,h.tasks] using (pendingSyscall_lookup call).2.1
    have eq := h.current.trans call.selected
    obtain rfl : call.task = t := by simpa only [KernelData.currentTask?,eq,Option.bind_some,source,Option.some.injEq] using current
    rfl
  suffices h : S r.kernel by
    have was : s.external.task? tid = some t := by simpa only [KernelData.task?,h.tasks] using found
    exact ⟨t,was,h.tables _ (mi.childFds.own _ _ _ other was (pendingSyscall_lookup call).2.1),
      by simp only [KernelData.fsContext?,h.cwd],fun _ _ _ _ _ _ _ hit _ => h.files _ _ hit⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n|n
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) n] at run
    apply Walk.returning_noKvm start (fun h : S _ => h.free) (f := fun a => Socket.Create.execute (.decode a)) rfl _ run
    apply Installs.socket_preserves_at S
    · intro k caller fd h current
      rw [actor h current]
      exact modify h _
    · intro k caller fd sockets id status flag h current
      rw [actor h current]
      exact install (same (u := {k with sockets}) h) _ _ _ (fun _ => by nofun)
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at run
    apply Walk.returning_noKvm start (fun h : S _ => h.free)
      (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl _ run
    intro c last v h body
    apply Installs.retry_fields (P := S) (Q := S) _ _ h body
    · intro k id a n perm kind held
      unfold StackGrowth.grow
      split <;> exact same held
    · apply pipe_body_preserves (owns := fun id => id = call.task.fileTable) _ _ actor
      · intro ptr bytes full c last v h written
        exact memory h (MemoryFrame.write written)
      · rintro _ rfl _ _ _ _ c last val held op
        cases op
        exact install held _ _ _ (fun _ => by nofun)
      · intro id c last v held op
        cases op
        exact same held

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentAllocateChannels

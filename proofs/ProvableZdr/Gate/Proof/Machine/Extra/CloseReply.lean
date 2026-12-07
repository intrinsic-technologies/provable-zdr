import ProvableZdr.Gate.Proof.Machine.ChildInstall
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseTables
import ProvableZdr.Gate.Proof.Machine.Extra.ReturnStep
import ProvableZdr.Gate.Proof.Machine.Extra.Network
import ProvableZdr.Gate.Proof.Files.SocketClose
import ProvableZdr.Gate.Proof.Files.Dispatch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk

private theorem released_resources {h s k} (stop : KernelStop h s) (tables : ReleaseTables s.external)
    (release : DepartedFiles s.external k) : KernelStop h (withReturnFiles s k) := by
  let u := withReturnFiles s k
  change KernelStop h u
  refine ⟨stop.debug,stop.issue,release.tables.files,⟨?_,?_⟩,?_,?_,stop.signals,stop.exitWork,
    release.tables.ownership,release.tables.bound⟩
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ member
    have row : s.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have old := List.all_eq_true.mp stop.sockets.1 (id,t) member
    cases held : t.heldWait with
    | none => simp [held]
    | some w =>
      cases w <;> simp only [held] at old ⊢ <;> try rfl
      case socket sw =>
        obtain ⟨v,rfl⟩ := wait_vsock tables.protocols old
        exact vsock_valid_of_endpoints (k := s.external) (u := u.external) v
          (fun _ ref => release.waitSocket tables row held ref) old
  · intro sid sock seen
    exact stop.sockets.2 _ _ (release.sockets sid sock seen)
  · intro id t w row held key ref
    obtain ⟨f,seen,flags⟩ := stop.held id t w row held key ref
    exact ⟨f,(release.files id t w key row held ref).trans seen,flags⟩
  · intro id t e w row parked scope
    obtain ⟨args,-,child,parent⟩ := stop.blocked id t e w row parked scope
    -- lean-x86: `resetError` is `True` (a reset moves the socket to `.failed`).
    exact ⟨waitArgs_of_space (s := s) rfl rfl args,trivial,child,parent⟩

private theorem install_frame {h s k} (seed : KernelStop h (withReturnFiles s k))
    (frame : ReturnFrame (withReturnFiles s k).external k) (current : k.current = s.external.current) :
    KernelStop h {s with external := k} := by
  let a := withReturnFiles s k
  let u := {s with external := k}
  change KernelStop h u
  obtain ⟨tasks,groups,spaces,disk,_,_,_,ident,_⟩ := frame
  have row (id) : u.external.task? id = a.external.task? id := by
    change k.tasks.get? id = _; rw [tasks]; rfl
  have group (id) : u.external.process? id = a.external.process? id := by
    change k.processes.get? id = _; rw [groups]; rfl
  have mapping (id) : u.external.space? id = a.external.space? id := by
    change k.spaces.get? id = _; rw [spaces]; rfl
  have exe (id) : childExecutable u id = childExecutable a id := by
    simp only [childExecutable,row,mapping]
  refine ⟨?_,fun id t e found phase => seed.issue id t e ((row id).symm.trans found) phase,
    seed.files,⟨?_,seed.sockets.2⟩,?_,?_,?_,?_,seed.ownership⟩
  · intro id r found
    apply seed.debug id r
    change taskResume? a id = some r
    have cur : u.external.current = a.external.current := current
    simpa only [taskResume?,row,cur,show Machine.ThreadContext.capture u = Machine.ThreadContext.capture a from rfl] using found
  · change k.tasks.toList.all _ = true
    rw [tasks]
    change (withReturnFiles s k).external.tasks.toList.all _ = true
    have same : u.external.nextPidIdentity = (withReturnFiles s k).external.nextPidIdentity := ident
    have sockets : u.external.sockets = (withReturnFiles s k).external.sockets := rfl
    have files : u.external.openFiles = (withReturnFiles s k).external.openFiles := rfl
    simp only [same,sockets,files]
    exact seed.sockets.1
  · intro id t wait found held
    exact seed.held id t wait ((row id).symm.trans found) held
  · intro id t e wait found phase scope
    obtain ⟨args,reset,child,parent⟩ := seed.blocked id t e wait ((row id).symm.trans found) phase (exe id ▸ scope)
    exact ⟨waitArgs_of_space (s := a) (mapping t.space) disk args,reset,child,parent⟩
  · intro id t p found proc i queued
    exact seed.signals id t p ((row id).symm.trans found) ((group _).symm.trans proc) i queued
  · intro id t found
    exact seed.exitWork id t ((row id).symm.trans found)

private def ReturnResources (h : List Edge) (s : KernelState) (k : KernelData) : Prop :=
  ReturnFrame (withReturnFiles s k).external k ∧ KernelStop h (withReturnFiles s k) ∧ VM.NoKvm k

private theorem checked_resources {h s k fd events} (stop : KernelStop h s) (tables : ReleaseTables s.external)
    (released : s.external.releaseOpenFileCheckedE fd = .ok (k,events)) :
    ReturnResources h s k ∧ k.current = s.external.current := by
  obtain ⟨next,more,done_,after,frame,counter,host,held⟩ := release_open_frame tables fd
  obtain ⟨eq,_⟩ := Prod.mk.inj (Except.ok.inj (released.symm.trans done_))
  subst next
  have release : DepartedFiles s.external k := ⟨after,frame.tasks,
    fun _ _ _ _ row parked ref => held _ (held_by_wait row parked ref),Files.release_open_survivors tables.protocols released⟩
  exact ⟨⟨⟨frame.tasks,frame.processes,frame.spaces,frame.fileSystem,rfl,rfl,rfl,counter,
    congrArg (·.nestedPidNamespace) host⟩,released_resources stop tables release,after.noKvm⟩,frame.current⟩

/-- A single checked release preserves the stop record at the actual resulting
kernel, including task selection and the saved entry history. -/
theorem release_checked_stop {h s k fd events} (stop : KernelStop h s) (tables : ReleaseTables s.external)
    (released : s.external.releaseOpenFileCheckedE fd = .ok (k,events)) : KernelStop h {s with external := k} := by
  obtain ⟨⟨frame,seed,_⟩,current⟩ := checked_resources stop tables released
  exact install_frame seed frame current

private theorem changed_fd_table {h s} (stop : KernelStop h s) (mi : MachineInv s) (rows)
    {k fd events} (released : ({s.external with fileTables := rows} : KernelData).releaseOpenFileCheckedE fd = .ok (k,events)) :
    ReturnResources h s k := by
  let base := {s.external with fileTables := rows}
  have tables : ReleaseTables base := ⟨stop.files,stop.ownership.1,stop.ownership.2,mi.sockets,
    mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
  obtain ⟨⟨frame,seed,clean⟩,_⟩ := checked_resources (s := {s with external := base}) (stop_of_file_tables stop rows) tables released
  exact ⟨frame,stop_of_file_tables seed s.external.fileTables,clean⟩

private theorem resources_after_fd_table {h s} (stop : KernelStop h s) (mi : MachineInv s) (rows) :
    ReturnResources h s {s.external with fileTables := rows} :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,stop,mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩

/-- Closing a descriptor leaves every held open description live. Final release
of an unheld pipe or VSOCK also preserves the socket state of every other wait. -/
theorem close_reply_step {h s u tid answers es r} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 3 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have which : catalog.lookup 3 = some (Handler.returning fun a => Syscalls.Files.Close.execute (.decode a)) := rfl
  have kept : ReturnResources h s r.kernel := by
    apply Walk.dispatch_noKvm (fun {v} (held : ReturnResources h s v) => held.2.2) which _ ran
    intro last out body
    obtain ⟨value,inner,_⟩ := Walk.returning_run body
    rcases Files.close_run_selected _ inner with unchanged | ⟨owner,file,events,_,released⟩
    · rw [unchanged]
      exact resources_after_fd_table stop mi _
    · exact changed_fd_table stop mi _ released
  obtain ⟨v,_,_,_,_,out,_⟩ := Files.dispatch_return which ran
  exact return_files_step stop mi noStart call out .refl kept.1 kept.2.1 finish

/-- Dup2 can replace an open descriptor and release its former description.
Both paths leave the held references and saved arguments of other tasks valid. -/
theorem dup2_reply_step {h s u tid answers es r} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 33 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have which : catalog.lookup 33 = some (Handler.returning fun a => Syscalls.Files.Dup2.execute (.decode a)) := rfl
  have kept : ReturnResources h s r.kernel := by
    apply Walk.dispatch_noKvm (fun {v} (held : ReturnResources h s v) => held.2.2) which _ ran
    intro last out body
    obtain ⟨value,inner,_⟩ := Walk.returning_run body
    rcases Installs.dup2_run _ inner with unchanged | ⟨table,owner,d,_,_,_,inserted | ⟨file,events,released⟩⟩
    · rw [unchanged]
      exact resources_after_fd_table stop mi _
    · rw [inserted]
      exact resources_after_fd_table stop mi _
    · exact changed_fd_table stop mi _ released
  obtain ⟨v,_,_,_,_,out,_⟩ := Files.dispatch_return which ran
  exact return_files_step stop mi noStart call out .refl kept.1 kept.2.1 finish

end ProvableZdr.Gate.Proof.Extra.KernelStop

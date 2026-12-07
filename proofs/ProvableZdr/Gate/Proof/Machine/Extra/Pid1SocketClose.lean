import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketOrdinary
import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseResources
import ProvableZdr.Gate.Proof.Files.SocketClose

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files KernelFrame

/-- The only gate site closing init's last descriptor for a socket is the
heartbeat caller at 0x4005cb, before the first positive fork return. Only the
history implication is needed by the kernel reference scan. -/
def LastSocketCloseBeforeFork : Prop :=
  ∀ {h s w}, Invariant installed h s w → ∀ call : KernelData.PendingSyscall s.external pid1,
    Engine.syscallNumber call.entry.context = 3 →
    let fd := ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
    ∀ id file sid, descriptorId s pid1 fd = some id →
      s.external.openFiles.openFiles.get? id = some file → file.target = .socket sid →
      (∀ n, descriptorId s pid1 n = some id → n = fd) →
      ∀ e ∈ h, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 57 →
        ∀ n, c.result = some n → n ≤ 0

/-- After erasing the descriptor of the heartbeat socket, the reference scan
has no other holder. This is needed only when a PID-1 close names a socket. -/
def SoleAtClose (s : KernelState) (call : KernelData.PendingSyscall s.external pid1) : Prop :=
  let fd := ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
  ∀ id file sid, slot s.external fd = some id → s.external.openFiles.openFiles.get? id = some file →
    file.target = .socket sid → (∀ n, slot s.external n = some id → n = fd) →
    (s.external.modifyFileTable call.task.fileTable (·.erase fd)).openFileHeld id = false

private theorem dropped {k u : KernelData} {id f sid ev} (prior : usableFiles k) (mi : VM.NoKvm k)
    (only : OnlyVsockSockets k) (hit : k.openFiles.openFiles.get? id = some f)
    (tag : f.target = .socket sid) (last : k.openFileHeld id = false)
    (done_ : k.releaseOpenFileCheckedE id = .ok (u,ev)) : u.openFiles.openFiles.get? id = none := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok done_
  rw [KernelData.releaseOpenFile_eq, if_neg (by simp [last])]
  simp only [hit, Option.map_some, tag, OpenTarget.testSocket]
  have erased := ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReleaseResources
    ProvableZdr.Gate.Proof.Extra.KernelStop.resource_rows) prior mi id).1 id
  simpa only [ite_true] using erased

/-- If the selected descriptor resolves, the checked release acts on precisely
that open description. -/
private theorem close_at_slot {c last : Context} {args : Close.Arguments} {v t tbl e f}
    (current : c.kernel.currentTask? = some t) (table : c.kernel.currentFileTable? = some tbl)
    (atFd : tbl.descriptors.get? args.descriptor.toNat = some e)
    (file : c.kernel.openFiles.openFiles.get? e.openFileId = some f)
    (body : (Close.execute args).run c = .ok (v,last)) :
    ∃ es, (c.kernel.modifyFileTable t.fileTable (·.erase args.descriptor.toNat)).releaseOpenFileCheckedE e.openFileId =
      .ok (last.kernel,es) := by
  let d : DescriptorContext c.kernel tbl := ⟨_,e,f,atFd,file⟩
  simp only [Close.execute_eq,Close.executeE,getFileTable,StateT.run_bind,StateT.run_get,pure_bind,table,StateT.run_pure,
    VM.descriptorContext_run _ _ _ _ _ _ atFd file,getCurrentTask,current] at body
  split at body
  · cases body
  · rw [StateT.run_bind] at body
    cases read : Close.Choice.read.run c with
    | error stop => rw [read] at body; cases body
    | ok pair =>
      obtain ⟨choice,mid⟩ := pair
      cases choice
      rw [read] at body
      cases release : Close.effectE c.kernel t d .complete with
      | error err =>
        simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, StateT.bind,
          StateT.run, Except.bind, d, release] at body
      | ok result =>
        obtain ⟨effect,es⟩ := result
        obtain ⟨next,rfl,drop⟩ := (privconst% ProvableZdr.Gate.Proof.Files.SocketClose
          ProvableZdr.Gate.Proof.Files.close_effect_release) release
        simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, StateT.bind,
          StateT.run, Except.bind, d] at release body
        simp [release, applyEffect, setKernel, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, bind, StateT.bind, pure, StateT.pure, Except.pure,
          Except.bind] at body
        obtain ⟨_,rfl⟩ := body
        exact ⟨es,drop⟩

/-- A close by the child leaves init's slot untouched. At init's own socket
close, the checked release removes the open description when the scan is empty. -/
theorem close {s : KernelState} {tid answers r} (prior : Holds s.external)
    (mi : MachineInv s) (files : usableFiles s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (sole : ∀ eq : tid = pid1, SoleAtClose s (eq ▸ call))
    (ran : Syscalls.execute s.external 3 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  let fd := (raw.arg1.setWidth 32).toNat
  obtain ⟨_,last,space,post,body,_,sweep,eq⟩ := Files.dispatch_return
    (body := fun a => Close.execute (.decode a)) rfl ran
  apply quiet (u := r.kernel) (k := last.kernel) _ (eq ▸ Resume.Quiets.driver space sweep)
  rcases Files.close_run_selected (.decode raw) body with same | ⟨owner,f,es,sel,release⟩
  · exact same ▸ prior
  obtain ⟨cur,actor,_⟩ := pendingSyscall_lookup call
  change s.external.currentTask? = some owner at sel
  have actor' : s.external.currentTask? = some call.task := by
    simp only [KernelData.currentTask?,cur,Option.bind_some,actor]
  cases Option.some.inj (sel.symm.trans actor')
  let closed := s.external.modifyFileTable call.task.fileTable (·.erase fd)
  change closed.releaseOpenFileCheckedE f = .ok (last.kernel,es) at release
  have net : OnlyVsockSockets closed := mi.sockets
  have free : VM.NoKvm closed := ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
  have kept := (ForkHistory.Pid1FdsEq.releaseOpenFileChecked free net release).1
  intro id file sid hit tag
  obtain ⟨old,was,sourceTag⟩ := socketBack_of_files (Quiet.releaseChecked net release).files _ _ _ hit tag
  change s.external.openFiles.openFiles.get? id = some old at was
  obtain ⟨n,atFd⟩ := prior _ _ _ was sourceTag
  have orig := atFd
  simp only [slot,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at atFd
  obtain ⟨t,init,tab,ht,e,he,rfl⟩ := atFd
  by_cases other : t.fileTable ≠ call.task.fileTable ∨ n ≠ fd
  · obtain ⟨now,atTab,atE,_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorClose
      ProvableZdr.Gate.Proof.KernelFrame.erase_entry) other ⟨tab,ht,he,Option.isSome_iff_exists.mpr ⟨old,was⟩⟩
    exact ⟨n,slot_forth kept _ _ (by
      have h : closed.task? pid1 = some t := init
      change closed.fileTable? t.fileTable = some now at atTab
      simp only [slot,h,atTab,atE,Option.bind_eq_bind,Option.bind_some,Option.pure_def])⟩
  · have parent : tid = pid1 := by
      apply Classical.byContradiction
      intro child
      exact other (.inl (Ne.symm (mi.childFds.own tid call.task t child actor init)))
    subst tid
    obtain rfl := Option.some.inj (init.symm.trans actor)
    have en : n = fd := Classical.not_not.mp (fun ne => other (.inr ne))
    subst n
    have atTable : s.external.currentFileTable? = some tab := by
      simpa only [KernelData.currentFileTable?,actor',Option.bind_some] using ht
    obtain ⟨events,selected⟩ := close_at_slot (args := Close.Arguments.decode raw) actor' atTable he was body
    change closed.releaseOpenFileCheckedE e.openFileId = .ok (last.kernel,events) at selected
    by_cases unique : ∀ n, slot s.external n = some e.openFileId → n = fd
    · have gone := dropped (k := closed) files free net was sourceTag
        (sole rfl _ _ _ orig was sourceTag unique) selected
      exact absurd (gone.symm.trans hit) (by simp)
    · obtain ⟨n,hn⟩ := Classical.not_forall.mp unique
      have present : slot s.external n = some e.openFileId := Classical.byContradiction
        (fun absent => hn (fun h => (absent h).elim))
      have ne : n ≠ fd := fun eq => hn (fun _ => eq)
      simp only [slot,actor,ht,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at present
      obtain ⟨entry,other,rfl'⟩ := present
      obtain ⟨now,tabled,other',_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorClose
        ProvableZdr.Gate.Proof.KernelFrame.erase_entry) (.inr ne) ⟨tab,ht,other,
          Option.isSome_iff_exists.mpr ⟨old,rfl' ▸ was⟩⟩
      refine ⟨n,slot_forth kept _ _ ?_⟩
      change closed.fileTable? call.task.fileTable = some now at tabled
      have actorClosed : closed.task? pid1 = some call.task := actor
      simp only [slot,actorClosed,tabled,other',Option.bind_eq_bind,Option.bind_some,Option.pure_def,rfl']

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles

import ProvableZdr.Gate.Proof.Machine.Extra.BlockPause
import ProvableZdr.Gate.Proof.Machine.Extra.IoReply

/-! A wait installed after stack growth by a handler that also changed descriptions, sockets or
pipes (`formed_after_growth` with the handler's tables `k` carried by `seed`). -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

theorem formed_after_growth_files {h s u d es tid wait grown k} (stop : KernelStop h s)
    (seed : KernelStop h (withReturnFiles s k)) (call : KernelData.PendingSyscall s.external tid)
    (updated : Task) (raw : updated.phase = .blocked call.entry wait)
    (retained : retainedFile k wait)
    (valid : ∀ sw, wait = .socket sw → k.sockets.socketWaitValid k.openFiles k.nextPidIdentity sw = true)
    (reset : resetError k wait)
    (args : waitArgs u tid updated call.entry wait)
    (childArgs : tid ≠ pid1 → childWait call.entry wait)
    (parentArgs : tid = pid1 → ParentWaitArgs call.entry wait)
    (robust : updated.robustHead = call.task.robustHead) (owner : updated.process = call.task.process)
    (pending : updated.pendingSignals = call.task.pendingSignals)
    (growth : KernelFrame.Grows s.external grown)
    (kernel : u.external =
      {grown with tasks := u.external.tasks, current := none, time := u.external.time, openFiles := k.openFiles,
                  sockets := k.sockets, pipes := k.pipes})
    (ident : k.nextPidIdentity = s.external.nextPidIdentity)
    (here : u.external.task? tid = some updated)
    (other : ∀ id, id ≠ tid → u.external.task? id = s.external.task? id) :
    KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨_,old,phase⟩ := pendingSyscall_lookup call
  have grownFields := CopyGrowth.kernel_after_growth growth
  have storage {α : Type} {f : KernelData → α}
      (same : ∀ (tasks : Std.TreeMap Tid Task compare) (time : TimeState)
        (spaces : Std.TreeMap AddressSpaceId AddressSpace compare) (backing : BackingStore),
        f {s.external with tasks,current := none,time,spaces,backing,openFiles := k.openFiles,
                           sockets := k.sockets,pipes := k.pipes} = f s.external) :
      f u.external = f s.external := by
    calc f u.external = f {grown with tasks := u.external.tasks,current := none,time := u.external.time,
                                      openFiles := k.openFiles,sockets := k.sockets,pipes := k.pipes} :=
            congrArg f kernel
         _ = _ := by
           rw [grownFields]
           exact same _ _ _ _
  have files : u.external.openFiles = k.openFiles := by rw [kernel]
  have sockets : u.external.sockets = k.sockets := by rw [kernel]
  have pipes : u.external.pipes = k.pipes := by rw [kernel]
  have ids : u.external.nextPidIdentity = k.nextPidIdentity :=
    (storage (f := KernelData.nextPidIdentity) (fun _ _ _ _ => rfl)).trans ident.symm
  have groups := storage (f := KernelData.processes) (fun _ _ _ _ => rfl)
  have spaces : u.external.spaces = grown.spaces := by rw [kernel]
  have fs := storage (f := KernelData.fileSystem) (fun _ _ _ _ => rfl)
  have scope {id t} (prev : s.external.task? id = some t) (next : u.external.task? id = some t) :
      childExecutable u id = childExecutable s id := by
    simpa only [childExecutable,prev,next,Option.bind_some,KernelData.space?,spaces] using growth.quiet.exe t.space
  have seedFiles : usableFiles k := seed.files
  have seedErrors : socketErrors k := seed.sockets.2
  have seedOwn : SocketOwnership k ∧ SocketIdsBelowNext k := seed.ownership
  have seedHeld : ∀ id t hw, s.external.task? id = some t → t.heldWait = some hw → retainedFile k hw :=
    fun id t hw row held => seed.held id t hw row held
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · apply debug_of_saved
    · intro id t row
      by_cases eq : id = tid
      · subst id; cases Option.some.inj (here.symm.trans row)
        have good := saved_of_stop stop _ _ old
        rw [phase] at good
        rw [raw]; exact good
      · exact saved_of_stop stop _ _ ((other _ eq).symm.trans row)
    · intro _ _ _ _ on; rw [kernel] at on; cases on
  · intro id t e row saved
    have prior : ∃ p, s.external.task? id = some p ∧ entryOf p.phase = some e := by
      by_cases eq : id = tid
      · subst id; cases Option.some.inj (here.symm.trans row); rw [raw] at saved; exact ⟨_,old,phase ▸ saved⟩
      · exact ⟨t,(other _ eq).symm.trans row,saved⟩
    obtain ⟨p,was,before⟩ := prior
    exact issued_next (stop.issue _ _ _ was before) _ ⟨_,was,before⟩ ⟨_,row,saved⟩
  · simpa only [usableFiles,KernelData.pipe?,KernelData.socket?,files,pipes,sockets] using seedFiles
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ mem
    have row : u.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row)
      cases wait with
      | socket sw => simpa [Task.heldWait,raw,files,sockets,ids] using valid sw rfl
      | _ => simp [Task.heldWait,raw]
    · have was := (other _ eq).symm.trans row
      have old := List.all_eq_true.mp seed.sockets.1 (id,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
      cases held : t.heldWait with
      | none => simp [held]
      | some hw =>
        cases hw <;> simp only [held] at old ⊢ <;> try rfl
        case socket sw =>
          rw [sockets,files,ids,ident]
          exact old
  · simpa only [socketErrors,KernelData.socket?,sockets] using seedErrors
  · intro id t hw row held
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row); simp [Task.heldWait,raw] at held; subst hw
      simpa only [retainedFile,files] using retained
    · simpa only [retainedFile,files] using seedHeld _ _ _ ((other _ eq).symm.trans row) held
  · intro id t e hw row blocked side
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row); cases raw.symm.trans blocked
      exact ⟨args,by simpa only [resetError,files,sockets] using reset,childArgs,parentArgs⟩
    · have was := (other _ eq).symm.trans row
      have sideS := scope was row ▸ side
      obtain ⟨oldArgs,_,child⟩ := stop.blocked _ _ _ _ was blocked sideS
      have oldReset : resetError k hw := (seed.blocked _ _ _ _ was blocked sideS).2.1
      exact ⟨waitArgs_of_space (s := {s with external := grown}) (by simp only [KernelData.space?,spaces])
        (by rw [fs]; exact (congrArg KernelData.fileSystem grownFields).symm)
        (CopyGrowth.waitArgs_after_growth growth oldArgs),
        by simpa only [resetError,files,sockets] using oldReset,child⟩
  · intro id t p row group i queued
    have was : s.external.process? t.process = some p := by simpa only [KernelData.process?,groups] using group
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row)
      exact stop.signals _ _ _ old (owner ▸ was) _ (pending ▸ queued)
    · exact stop.signals _ _ _ ((other _ eq).symm.trans row) was i queued
  · intro id t row
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row)
      exact ⟨robust.trans (stop.exitWork _ _ old).1,fun w eq => by simp [Task.exitWork,raw] at eq⟩
    · exact stop.exitWork _ _ ((other _ eq).symm.trans row)
  · simpa only [SocketOwnership, SocketIdsBelowNext, KernelData.socket?, files,sockets] using seedOwn

end ProvableZdr.Gate.Proof.Extra.KernelStop

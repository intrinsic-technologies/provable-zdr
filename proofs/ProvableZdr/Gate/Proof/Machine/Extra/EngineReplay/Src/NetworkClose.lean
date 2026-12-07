import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkSite

/-! N1, `close` (3): fd 3 or 4 names the model or tokenizer description, or a dangling entry. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

/-- The engine's stdin resolves to an open pipe end. -/
theorem engineStdin {h s tid t entry} (src : SourceFacts h s) (engine : EngineAt s tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .syscall entry) :
    ∃ fid f p, s.external.openFiles.openFiles.get? fid = some f ∧ f.target = .pipe p := by
  obtain ⟨f,stdin⟩ := src.extra.engineOccupied tid t engine.1 row (by simp [phase]) engine.2 0 (by simp)
  obtain ⟨_,_,_,_,_,_,opened⟩ := descriptorFile?_some stdin
  rcases src.machine.childFds.engine tid 0 f engine.1 engine.2 stdin with stdio | ⟨bad,_⟩
  · obtain ⟨p,target⟩ := stdio.pipe
    exact ⟨_,f,p,opened,target⟩
  · exact absurd bad (by decide)

/-- The engine's `close` argument is fd 3 or 4. -/
theorem closeFd {entry : SyscallEntry} (rule : ChildEngineEntry entry)
    (nr : (Engine.syscallNumber entry.context).toNat = 3) :
    ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 3 ∨
      ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 4 := by
  have args := rule.args
  rw [nr] at args
  change Llama2c.fdIn (Engine.syscallArguments entry.context).arg1 [3,4] = true at args
  simp only [Llama2c.fdIn,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at args
  rcases args with eq | eq <;> rw [eq] <;> decide

theorem networkClose : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 3 := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule nr seek occupied step
    answers next events reply
  have site := networkSite src engine selected row phase quiet step
  have callNr : Engine.syscallNumber entry.context = Close.number := BitVec.eq_of_toNat_eq nr
  have number : entry.context.get .rax &&& 0xffffffff = Close.number := (maskedSyscallNumber entry).trans callNr
  have fds := closeFd rule nr
  have slot := occupied .close callNr
  generalize hfd : ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = fd at fds slot
  cases tbl : s.external.fileTable? t.fileTable with
  | none => simp [descriptorId,row,tbl] at slot
  | some table =>
    cases atFd : table.descriptors.get? fd with
    | none =>
      rw [Std.TreeMap.get?_eq_getElem?] at atFd
      simp [descriptorId,row,tbl,atFd] at slot
    | some de =>
      have files : s.external.currentFileTable? = some table := by
        simp [KernelData.currentFileTable?,KernelData.currentTask?,selected,row,tbl]
      have notRead : FileDescriptorCall.close = .read ∨ FileDescriptorCall.close = .readv → False := by
        rintro (bad | bad) <;> cases bad
      cases opened : s.external.openFiles.openFiles.get? de.openFileId with
      | none =>
        have emptyS : NoContext s.external table fd := fun other found => by
          rw [atFd] at found; cases found; exact opened
        have emptyU : NoContext u.external table fd := fun other found => by
          rw [atFd] at found; cases found; exact site.absent opened
        exact no_descriptor_reply site.before site.after .close number
          ⟨⟨table,site.files.trans files,by rw [hfd]; exact emptyU⟩,fun bad => (notRead bad).elim⟩
          ⟨⟨table,files,by rw [hfd]; exact emptyS⟩,fun bad => (notRead bad).elim⟩ reply
      | some f =>
        have resolved : descriptorFile? s tid fd = some f := by
          simp only [descriptorFile?,row,tbl,atFd,opened,Option.bind_eq_bind,Option.bind_some]
        obtain ⟨inode,target⟩ : ∃ inode, f.target = .file inode := by
          rcases src.machine.childFds.engine tid fd f engine.1 engine.2 resolved with
            (⟨zero,_⟩ | ⟨one | two,_⟩) | ⟨_,target | target,_⟩
          · rcases fds with rfl | rfl <;> exact absurd zero (by decide)
          · rcases fds with rfl | rfl <;> exact absurd one (by decide)
          · rcases fds with rfl | rfl <;> exact absurd two (by decide)
          · exact ⟨7,target⟩
          · exact ⟨5,target⟩
        obtain ⟨sfid,sf,p,sOpened,sPipe⟩ := engineStdin src engine row phase
        have notEpoll : ∀ st, f.target ≠ .epoll st := fun st => by rw [target]; nofun
        have stdinNotEpoll : ∀ st, sf.target ≠ .epoll st := fun st => by rw [sPipe]; nofun
        let atS : CloseFileSite s.external (Engine.syscallArguments entry.context) p :=
          ⟨table,de,f,inode,files,by rw [hfd]; exact atFd,opened,target,⟨sfid,sf,sOpened,sPipe⟩⟩
        let atU : CloseFileSite u.external (Engine.syscallArguments entry.context) p :=
          ⟨table,de,f,inode,site.files.trans files,by rw [hfd]; exact atFd,site.kept opened notEpoll,target,
            ⟨sfid,sf,site.kept sOpened stdinNotEpoll,sPipe⟩⟩
        obtain ⟨_,_,_,old,_⟩ := pair_regular_close site.after site.before number atU atS
          (bytes_of_socket_view site.view p) reply
        exact ⟨_,_,old⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

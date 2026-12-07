import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkWritevRun
import ProvableZdr.Gate.Proof.MachineProcsTrap

/-! N1 `writev` (20) for the network premise: an engine `writev` reply accepted after a network
step is accepted before it. The engine writes to fd 1 or 2, which is free, dangling, or the
write end of its output pipe (`ChildStdio`). A network step changes only the socket table
(`NetworkWrite.networkSockets`), and the handler reads no socket (`execute_writev`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkWritev
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM NetworkReadNet NetworkWritevRun

/-- The engine's `writev` argument is fd 1 or 2. -/
theorem writevFd {entry : SyscallEntry} (rule : ChildEngineEntry entry)
    (nr : (Engine.syscallNumber entry.context).toNat = 20) :
    ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 1 ∨
      ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 2 := by
  have args := rule.args
  rw [nr] at args
  change (Llama2c.fdIn (Engine.syscallArguments entry.context).arg1 [1,2] &&
    decide ((Engine.syscallArguments entry.context).arg3.toNat ≤ 2)) = true at args
  simp only [Llama2c.fdIn,List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq] at args
  rcases args.1 with eq | eq <;> rw [eq] <;> decide

/-- The source has no epoll description (as `NetworkRead.sourcePlain`). -/
theorem plainSource {h s} (src : SourceFacts h s) : Plain s.external := fun id f found st eq => by
  have usable := src.extra.stop.files id f found
  rw [eq] at usable
  exact usable

/-- PID 1, the engine's process and default dispositions at the source. -/
theorem sourcePeer {h s tid t} (src : SourceFacts h s) (engine : EngineAt s tid)
    (selected : s.external.current = some tid) (row : s.external.task? tid = some t) : Peer s.external := by
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨t1,found,root,_,_⟩ := src.machine.pid1.pid1Process.task
  refine ⟨⟨t1,found,root⟩,fun tid' t' cur row' => ?_,
    Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions⟩
  obtain rfl : tid' = tid := Option.some.inj (cur.symm.trans selected)
  obtain rfl : t' = t := Option.some.inj (row'.symm.trans row)
  refine ⟨?_,Procs.row_process facts.tasks row⟩
  rw [facts.leaders _ _ row]
  intro eq
  apply engine.1
  cases tid'
  cases eq
  rfl

theorem frame : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 20 := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule nr seek occupied step
    answers next events reply
  have site := networkSite src engine selected row phase quiet step
  have callNr : Engine.syscallNumber entry.context = Writev.number := BitVec.eq_of_toNat_eq nr
  have number : entry.context.get .rax &&& 0xffffffff = Writev.number := (maskedSyscallNumber entry).trans callNr
  have ext : u.external = {s.external with sockets := u.external.sockets} :=
    congrArg (fun x => x.external) (NetworkWrite.networkSockets src step)
  have fds := writevFd rule nr
  have pipes : ∀ table de f, s.external.currentFileTable? = some table →
      table.descriptors.get? ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = some de →
      s.external.openFiles.openFiles.get? de.openFileId = some f → ∃ p, f.target = .pipe p := by
    intro table de f files slot opened
    have tab : s.external.fileTable? t.fileTable = some table := by
      simpa [KernelData.currentFileTable?,KernelData.currentTask?,selected,row] using files
    have resolved : descriptorFile? s tid ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat =
        some f := by
      simp only [descriptorFile?,row,tab,slot,opened,Option.bind_eq_bind,Option.bind_some]
    rcases src.machine.childFds.engine tid _ f engine.1 engine.2 resolved with
      (⟨zero,_⟩ | ⟨_,_,p,target⟩) | ⟨three,_⟩
    · rcases fds with eq | eq <;> rw [eq] at zero <;> exact absurd zero (by decide)
    · exact ⟨p,target⟩
    · rcases fds with eq | eq <;> rw [eq] at three <;> exact absurd three (by decide)
  obtain ⟨lifted,done⟩ := execute_writev (S := u.external.sockets) s.external (plainSource src)
    src.machine.pid1.noKvm (sourcePeer src engine selected row) _ pipes answers (Engine.cpuInfo P)
  rw [← ext] at lifted
  exact writev_reply src site.before site.after number ext lifted done reply

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkWritev

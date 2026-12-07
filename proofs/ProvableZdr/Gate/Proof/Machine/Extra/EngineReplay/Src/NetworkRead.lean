import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkReadvFile

/-! N1, `read` (0) and `readv` (19). A network step changes only the socket table
(`NetworkWrite.networkSockets`), and no read path touches sockets. The engine's descriptor is its
stdin pipe end, the model or tokenizer description, or a dangling entry. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM NetworkReadNet

/-- The source has no epoll description. -/
theorem sourcePlain {h s} (src : SourceFacts h s) : Plain s.external := fun id f found st eq => by
  have usable := src.extra.stop.files id f found
  rw [eq] at usable
  exact usable


/-- Which handler a read-family descriptor resolves to. -/
private theorem readReply {h s u tid t e answers next events} {n : BitVec 64}
    (src : SourceFacts h s) (site : NetworkSite s u tid t e)
    (ext : u.external = {s.external with sockets := u.external.sockets})
    (number : e.context.get .rax &&& 0xffffffff = n)
    (handler : ∀ S, Syscalls.execute {s.external with sockets := S} n (Engine.syscallArguments e.context) answers
        (Engine.cpuInfo P) =
      (Syscalls.execute s.external n (Engine.syscallArguments e.context) answers (Engine.cpuInfo P)).map
        (liftResult S) ∧
      ∀ r, Syscalls.execute s.external n (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) = .ok r →
        Finish s.external r.outcome r.kernel)
    (reply : Engine.step P u (.reply answers) = .next next events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  have key := handler u.external.sockets
  have lifted := key.1
  rw [← ext] at lifted
  exact done_reply src site.before site.after number lifted key.2 reply

/-- The shared case split of `read` and `readv`: the descriptor is missing, dangling, a pipe end or
a regular file. -/
private theorem readFamily {h s u tid t e id event log answers next events} (call : FileDescriptorCall)
    (src : SourceFacts h s) (engine : EngineAt s tid)
    (selected : s.external.current = some tid) (row : s.external.task? tid = some t)
    (phase : t.phase = .syscall e) (quiet : t.signalPending = false)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (slot : (descriptorId s tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat).isSome = true)
    (step : Engine.step P s (.network id event) = .next u log)
    (pipe : ∀ {table de f p}, s.external.currentFileTable? = some table →
      table.descriptors.get? ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some de →
      s.external.openFiles.openFiles.get? de.openFileId = some f → f.target = .pipe p → ∀ S,
      Syscalls.execute {s.external with sockets := S} call.number (Engine.syscallArguments e.context) answers
          (Engine.cpuInfo P) =
        (Syscalls.execute s.external call.number (Engine.syscallArguments e.context) answers (Engine.cpuInfo P)).map
          (liftResult S) ∧
      ∀ r, Syscalls.execute s.external call.number (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
        .ok r → Finish s.external r.outcome r.kernel)
    (file : ∀ {table de f inode}, s.external.currentFileTable? = some table →
      table.descriptors.get? ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some de →
      s.external.openFiles.openFiles.get? de.openFileId = some f → f.target = .file inode → ∀ S,
      Syscalls.execute {s.external with sockets := S} call.number (Engine.syscallArguments e.context) answers
          (Engine.cpuInfo P) =
        (Syscalls.execute s.external call.number (Engine.syscallArguments e.context) answers (Engine.cpuInfo P)).map
          (liftResult S) ∧
      ∀ r, Syscalls.execute s.external call.number (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
        .ok r → Finish s.external r.outcome r.kernel)
    (reply : Engine.step P u (.reply answers) = .next next events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  have site := networkSite src engine selected row phase quiet step
  generalize hfd : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = fd at slot pipe file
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
      cases opened : s.external.openFiles.openFiles.get? de.openFileId with
      | none =>
        obtain ⟨_,_,sp,mappedS,mappedU⟩ := networkVmSites src engine selected row phase quiet step
        have emptyS : NoContext s.external table fd := fun other found => by
          rw [atFd] at found; cases found; exact opened
        have emptyU : NoContext u.external table fd := fun other found => by
          rw [atFd] at found; cases found; exact site.absent opened
        exact no_descriptor_reply site.before site.after call number
          ⟨⟨table,site.files.trans files,by rw [hfd]; exact emptyU⟩,fun _ => by rw [mappedU]; rfl⟩
          ⟨⟨table,files,by rw [hfd]; exact emptyS⟩,fun _ => by rw [mappedS]; rfl⟩ reply
      | some f =>
        have resolved : descriptorFile? s tid fd = some f := by
          simp only [descriptorFile?,row,tbl,atFd,opened,Option.bind_eq_bind,Option.bind_some]
        have ext : u.external = {s.external with sockets := u.external.sockets} :=
          congrArg (fun x => x.external) (NetworkWrite.networkSockets src step)
        rcases src.machine.childFds.engine tid fd f engine.1 engine.2 resolved with
          (⟨_,_,p,target⟩ | ⟨_,_,p,target⟩) | ⟨_,target | target,_⟩
        · exact readReply src site ext number (pipe files atFd opened target) reply
        · exact readReply src site ext number (pipe files atFd opened target) reply
        · exact readReply src site ext number (file files atFd opened target) reply
        · exact readReply src site ext number (file files atFd opened target) reply

theorem networkReadProof : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 0 := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule nr seek occupied step
    answers next events reply
  have callNr : Engine.syscallNumber entry.context = Read.number := BitVec.eq_of_toNat_eq nr
  have kvm : NoKvm s.external := src.machine.pid1.noKvm
  refine readFamily .read src engine selected row phase quiet
    ((maskedSyscallNumber entry).trans callNr) (occupied .read callNr) step ?_ ?_ reply
  · intro table de f p files slot opened target S
    obtain ⟨lifted,done⟩ := execute_read_pipe (S := S) s.external (sourcePlain src) kvm _ files slot opened target
      answers (Engine.cpuInfo P)
    exact ⟨lifted,fun r ran => (done r ran).finish⟩
  · intro table de f inode files slot opened target S
    exact execute_read_file s.external kvm _ files slot opened target answers (Engine.cpuInfo P)

theorem networkReadvProof : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 19 := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule nr seek occupied step
    answers next events reply
  have callNr : Engine.syscallNumber entry.context = Readv.number := BitVec.eq_of_toNat_eq nr
  have kvm : NoKvm s.external := src.machine.pid1.noKvm
  refine readFamily .readv src engine selected row phase quiet
    ((maskedSyscallNumber entry).trans callNr) (occupied .readv callNr) step ?_ ?_ reply
  · intro table de f p files slot opened target S
    obtain ⟨lifted,done⟩ := execute_readv_pipe (S := S) s.external (sourcePlain src) kvm _ files slot opened target
      answers (Engine.cpuInfo P)
    exact ⟨lifted,fun r ran => (done r ran).finish⟩
  · intro table de f inode files slot opened target S
    exact execute_readv_file s.external kvm _ files slot opened target answers (Engine.cpuInfo P)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

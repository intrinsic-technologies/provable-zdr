import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkPackets
import ProvableZdr.Gate.TraceProofs.ReplyDispatch
import ProvableZdr.Gate.Proof.NetworkPeer

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open LinuxUser.Syscalls.Files
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection

/-- Network activity preserves the description of a resolved pipe, including its open flags. -/
private theorem pipeAfterNetwork {s u : KernelState} {id event log ofd f p}
    (step : Engine.step P s (.network id event) = .next u log)
    (opened : s.external.openFiles.openFiles.get? ofd = some f) (pipe : f.target = .pipe p) :
    ∃ g, u.external.openFiles.openFiles.get? ofd = some g ∧ g.status = f.status ∧ g.target = .pipe p := by
  have present := congrArg (fun v : EngineSocketView => (v.file ofd).isSome) (network_view step)
  change ((u.external.openFiles.openFiles.get? ofd).map _).isSome =
    ((s.external.openFiles.openFiles.get? ofd).map _).isSome at present
  cases after : u.external.openFiles.openFiles.get? ofd with
  | none => rw [opened,after] at present; contradiction
  | some g =>
    obtain ⟨before,prior,flags,epoll | same⟩ := (network_child_tables step).2.2.2.2.2 ofd g after
    · cases Option.some.inj (prior.symm.trans opened)
      obtain ⟨_,_,_,bad⟩ := epoll
      rw [pipe] at bad
      contradiction
    · cases Option.some.inj (prior.symm.trans opened)
      exact ⟨g,rfl,flags,same.trans pipe⟩

/-- At the selected engine task, all three standard descriptors resolve to open pipe ends. -/
theorem querySite {h s tid t entry} (src : SourceFacts h s)
    (engine : EngineAt s tid) (selected : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .syscall entry)
    (small : ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat ∈ [0,1,2]) :
    Nonempty (PipeQuerySite s.external (Engine.syscallArguments entry.context)) := by
  let n := ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat
  obtain ⟨f,atFd⟩ := src.extra.engineOccupied tid t engine.1 row
    (fun _ exits => by rw [phase] at exits; contradiction) engine.2 n small
  have kind := src.machine.childFds.engine tid n f engine.1 engine.2 atFd
  obtain ⟨p,pipe,flags⟩ : ∃ p, f.target = .pipe p ∧ (f.status = 0 ∨ f.status = 1) := by
    rcases kind with (⟨_,flags,p,pipe⟩ | ⟨_,flags,p,pipe⟩) | ⟨large,_⟩
    · exact ⟨p,pipe,Or.inl flags⟩
    · exact ⟨p,pipe,Or.inr flags⟩
    · change n ∈ [0,1,2] at small
      simp only [List.mem_cons,List.not_mem_nil,or_false] at small
      change 3 ≤ n at large
      rcases small with z | o | two <;> omega
  unfold descriptorFile? at atFd
  cases atTable : s.external.fileTable? t.fileTable with
  | none => simp [row,atTable] at atFd
  | some table =>
    cases atEntry : table.descriptors.get? n with
    | none => simp only [row,atTable,atEntry,Option.bind_eq_bind,Option.bind_some,Option.bind_none] at atFd; contradiction
    | some slot =>
      have opened : s.external.openFiles.openFiles.get? slot.openFileId = some f := by
        simpa only [row,atTable,atEntry,Option.bind_eq_bind,Option.bind_some] using atFd
      have currentTable : s.external.currentFileTable? = some table := by
        simp [KernelData.currentFileTable?,KernelData.currentTask?,selected,row,atTable]
      have path : f.hasFlag OpenFlags.O_PATH = false := by
        rcases flags with a | a <;> simp only [OpenFile.hasFlag,a] <;> decide
      exact ⟨⟨table,currentTable,⟨n,slot,f,atEntry,opened⟩,rfl,p,pipe,path⟩⟩

/-- Both kernels resolve an engine standard descriptor to an open pipe. -/
private theorem querySites {h s u tid t entry id event log} (src : SourceFacts h s)
    (engine : EngineAt s tid) (selected : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .syscall entry)
    (small : ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat ∈ [0,1,2])
    (step : Engine.step P s (.network id event) = .next u log) :
    Nonempty (PipeQuerySite s.external (Engine.syscallArguments entry.context)) ∧
      Nonempty (PipeQuerySite u.external (Engine.syscallArguments entry.context)) := by
  obtain ⟨site⟩ := querySite src engine selected row phase small
  refine ⟨⟨site⟩,?_⟩
  obtain ⟨table,currentTable,⟨n,slot,f,atEntry,opened⟩,fd,p,pipe,path⟩ := site
  obtain ⟨g,after,mode,target⟩ := pipeAfterNetwork step opened pipe
  obtain ⟨tasks,_,_,current,tables,_⟩ := network_child_tables step
  have afterTable : u.external.currentFileTable? = some table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,KernelData.task?,KernelData.fileTable?,
      current,selected,Option.bind_some,tasks,tables] using currentTable
  have afterPath : g.hasFlag OpenFlags.O_PATH = false := by simpa only [OpenFile.hasFlag,mode] using path
  exact ⟨⟨table,afterTable,⟨n,slot,g,atEntry,after⟩,fd,p,target,afterPath⟩⟩

/-- The ioctl on stdout and SEEK_CUR on stdin produce identical errnos on both sides
of a network decision. The other permitted seek is on descriptor 3. -/
abbrev NetworkOtherPackets := NetworkPacketsAt fun entry =>
  (Engine.syscallNumber entry.context).toNat ∈ [0,1,2,3,8,9,10,11,12,19,20,231] ∧
    ((Engine.syscallNumber entry.context).toNat = 8 → (Engine.syscallArguments entry.context).arg1 = 3)

theorem networkPacketsOfQueries (remaining : NetworkOtherPackets) : NetworkCallPackets := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule allowed step answers next events reply
  let raw := Engine.syscallArguments entry.context
  let nr := (Engine.syscallNumber entry.context).toNat
  have stream (q : StreamQuery raw) (number : entry.context.get .rax &&& 0xffffffff = q.number)
      (stdio : (raw.arg1.setWidth 32).toNat ∈ [0,1,2]) :
      ∃ old es, Engine.step P s (.reply answers) = .next old es := by
    obtain ⟨⟨beforeSite⟩,⟨afterSite⟩⟩ := querySites src engine selected row phase stdio step
    have view := network_view step
    have afterRow : u.external.task? tid = some t := by
      simpa only [KernelData.task?,(network_child_tables step).1] using row
    obtain ⟨_,procs⟩ := src.machine.procs
    have before : StartupCall.Pending s tid t entry :=
      ⟨selected,row,phase,src.machine.seccomp _ _ row,quiet,src.machine.childCalls.refresh procs.tasks row,src.machine.pid1.noKvm⟩
    have after : StartupCall.Pending u tid t entry :=
      ⟨(current_of_socket_view view).trans selected,afterRow,phase,before.filters,quiet,before.refresh,network_noKvm before.kvm view⟩
    obtain ⟨_,_,_,old,_,_⟩ := pair_pipe_query after before q number afterSite beforeSite
      (bytes_of_socket_view view beforeSite.id) reply
    exact ⟨_,_,old⟩
  have args : Llama2c.argsOk nr raw = true := rule.args
  by_cases ioctl : nr = 16
  · rw [ioctl] at args
    have ok : (raw.arg1 == 1 && raw.arg2 == Llama2c.TIOCGWINSZ) = true := args
    obtain ⟨fd,req⟩ := Bool.and_eq_true_iff.mp ok
    have request : (raw.arg2.setWidth 32).setWidth 64 = Syscalls.Ioctl.TIOCGWINSZ := by
      rw [beq_iff_eq.mp req]; rfl
    apply stream (.winsize request) ((maskedSyscallNumber entry).trans (BitVec.eq_of_toNat_eq ioctl))
    simp [beq_iff_eq.mp fd]
  have numbers : nr ∈ [0,1,2,3,8,9,10,11,12,19,20,231] := by
    change nr ∈ _ at allowed
    simpa only [List.mem_cons,List.not_mem_nil,or_false,ioctl,false_or] using allowed
  by_cases seek : nr = 8
  · rw [seek] at args
    have ok : ((raw.arg1 == 3 && raw.arg2 == 0 && (raw.arg3 == Llama2c.SEEK_CUR || raw.arg3 == Llama2c.SEEK_END)) ||
      (raw.arg1 == 0 && raw.arg3 == Llama2c.SEEK_CUR)) = true := args
    rcases Bool.or_eq_true_iff.mp ok with regular | stdin
    · have fd := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp regular).1).1
      exact remaining inv src engine selected row phase quiet rule ⟨numbers,fun _ => fd⟩ step answers next events reply
    · obtain ⟨fd,whence⟩ := Bool.and_eq_true_iff.mp stdin
      have cur : raw.arg3.setWidth 32 = Lseek.Arguments.SEEK_CUR := by rw [beq_iff_eq.mp whence]; rfl
      apply stream (.seek cur) ((maskedSyscallNumber entry).trans (BitVec.eq_of_toNat_eq seek))
      simp [beq_iff_eq.mp fd]
  · exact remaining inv src engine selected row phase quiet rule ⟨numbers,fun eq => (seek eq).elim⟩ step answers next events reply

end ProvableZdr.Gate.Proof.Extra.EngineReplay

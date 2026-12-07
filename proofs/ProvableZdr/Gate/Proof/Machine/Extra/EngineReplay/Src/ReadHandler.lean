import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.StdinRead
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MissingReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnEvent

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM LinuxUserProofs.EngineProjection

theorem readUnchangedPair {run : ChildRun} {j s finish : KernelState} {jt st : Task}
    {e : SyscallEntry} {answers : List Answer} {events : List Event}
    (site : ChildSyscallSite run j s jt st e) (nr value : BitVec 64) (rest : List Answer)
    (number : e.context.get .rax &&& 0xffffffff = nr) (event : Engine.step P s (.reply answers) =
      .next (replyAfter s run.tid s.external st e value) [] → j.Current_Event = .No_Event)
    (jl : Syscalls.execute j.external nr (Engine.syscallArguments e.context) answers profileCpu =
      if rest = [] then .ok ⟨.returns value, j.external, []⟩ else .error (.input .extra))
    (sl : Syscalls.execute s.external nr (Engine.syscallArguments e.context) answers profileCpu =
      if rest = [] then .ok ⟨.returns value, s.external, []⟩ else .error (.input .extra))
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current, site.joint.found, site.joint.phase, site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current, site.solo.found, site.solo.phase, site.solo.filters⟩
  obtain ⟨_, executed, _⟩ := je.accepted actual
  rw [number, jl] at executed
  split at executed
  next empty =>
    have returnedOn {m : KernelState} {t : Task} (pending : StartupCall.Pending m run.tid t e)
        (ran : Syscalls.execute m.external nr (Engine.syscallArguments e.context) answers profileCpu =
          if rest = [] then .ok ⟨.returns value, m.external, []⟩ else .error (.input .extra)) :
        ReturningReply m run.tid e answers m.external t e value [] :=
      ⟨by rw [number, ran, ite_eq_left empty], pending.current, pending.found, pending.phase,
        pending.quiet, pending.refresh, areasKept_of_memory rfl rfl⟩
    have normal := accepted_return_normal je (returnedOn site.joint jl).executed actual
    obtain ⟨runJoint, runSolo, same, _⟩ := pair_returning_reply je se (returnedOn site.joint jl)
      (returnedOn site.solo sl) normal site.related.ext.sink site.related.ext.sink
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (runJoint.symm.trans actual)
    exact ⟨_, runSolo, same,
      returned_live site.related site.related.ext site.joint.found site.solo.found (event runSolo) site.files⟩
  next => cases executed


theorem readFdSet {run j s jt st e} (site : ChildSyscallSite run j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read) :
    ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ∈ ([0,1,2,3,4] : List Nat) := by
  have args := site.call.args
  rw [nr] at args
  change Llama2c.fdIn _ [0,3,4] = true at args
  simp [Llama2c.fdIn] at args
  rcases args with h | h | h <;> simp [h]

theorem readMissingReply {b req weights run loaded j s jt st e past answers finish events}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (missing : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events :=
  missingReplyPairOfReturn site (eventOfReturn launch ready site.toChildSyscallSite hist live site.solo.current)
    .read ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)) (readFdSet site.toChildSyscallSite nr) missing actual

/-- The descriptor, table and address space needed by the scalar pipe ABI. -/
structure ReadPipeFd (k : KernelData) (raw : RawArguments) (id : PipeId) where
  table : FileTable
  space : AddressSpace
  d : DescriptorContext k table
  fd : (raw.arg1.setWidth 32).toNat = d.descriptor
  files : k.currentFileTable? = some table
  mapped : k.currentSpace? = some space
  pipe : d.openFile.target = .pipe id
  readable : d.openFile.Readable

theorem readPipeFd {k : KernelState} {tid t e raw id f}
    (pending : StartupCall.Pending k tid t e) (mapped : k.external.currentSpace?.isSome = true)
    (found : descriptorFile? k tid (raw.arg1.setWidth 32).toNat = some f)
    (pipe : f.target = .pipe id) (readable : f.Readable) : Nonempty (ReadPipeFd k.external raw id) := by
  simp only [descriptorFile?,pending.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tab,entry,slot,file⟩ := found
  obtain ⟨space,atSpace⟩ := Option.isSome_iff_exists.mp mapped
  exact ⟨⟨table,space,⟨_,entry,f,slot,file⟩,rfl,by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,pending.current,pending.found,tab],atSpace,pipe,readable⟩⟩

/-- Resolve both ends of the scalar input descriptor, including their readable status. -/
theorem readPipeFiles {run loaded j s jt st e sf}
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read)
    (found : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some sf)
    (target : sf.target = .pipe soloPorts.source) (permitted : sf.Readable)
    : Nonempty (ReadPipeFd j.external (Engine.syscallArguments e.context) run.source) ∧
      Nonempty (ReadPipeFd s.external (Engine.syscallArguments e.context) soloPorts.source) := by
  let raw := Engine.syscallArguments e.context
  let fd := (raw.arg1.setWidth 32).toNat
  have both := site.targets fd (readFdSet site.toChildSyscallSite nr)
  rw [show descriptorFile? s run.tid fd = some sf from found,Option.map_some,target] at both
  obtain ⟨jf,jfound,jtarget⟩ := Option.map_eq_some_iff.mp both
  have kind : jf.target = .pipe run.source := by simpa [jointTarget] using jtarget
  obtain ⟨a,b,rho,atJ,atS,_⟩ := site.related.ext.pages
  have jfRead : jf.Readable := by
    have h := jfound
    have q := found
    simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h q
    obtain ⟨ja,atA,je,slotJ,fileJ⟩ := h
    obtain ⟨sb,atB,se,slotS,fileS⟩ := q
    have status := (site.files.agree site.joint.found site.solo.found atA atB slotJ slotS fileJ fileS).2
    simpa only [OpenFile.Readable,OpenFile.hasFlag,status] using permitted
  obtain ⟨jl⟩ := readPipeFd (raw := raw) site.joint (Option.isSome_of_eq_some atJ) jfound kind jfRead
  obtain ⟨sl⟩ := readPipeFd (raw := raw) site.solo (Option.isSome_of_eq_some atS) found target permitted
  exact ⟨⟨jl⟩,⟨sl⟩⟩

/-- Short-circuit stdin reads return EFAULT on a bad range, zero for a zero request,
or EOF when the last writer left. These branches need no user-copy packet. -/
theorem readEarlyReply {b req weights run loaded j s jt st e past answers finish events sf}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (found : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some sf)
    (target : sf.target = .pipe soloPorts.source) (permitted : sf.Readable)
    (early : let raw := Engine.syscallArguments e.context
      AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = false ∨ raw.arg3 = 0 ∨
      (∃ p q, j.external.pipe? run.source = some p ∧ s.external.pipe? soloPorts.source = some q ∧
        p.isEmpty = true ∧ q.isEmpty = true ∧ s.external.pipeHasWriter soloPorts.source = false))
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  let raw := Engine.syscallArguments e.context
  obtain ⟨⟨jl⟩,⟨sl⟩⟩ := readPipeFiles site nr found target permitted
  have mask : e.context.get .rax &&& 0xffffffff = Read.number := (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  have event := fun {v} => eventOfReturn (t := st) (answers := answers) (v := v) launch ready site.toChildSyscallSite hist live site.solo.current
  have jTask : j.external.currentTask?.isSome = true := by simp [KernelData.currentTask?,site.joint.current,site.joint.found]
  have sTask : s.external.currentTask?.isSome = true := by simp [KernelData.currentTask?,site.solo.current,site.solo.found]
  cases range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat with
  | false =>
    exact readUnchangedPair site.toChildSyscallSite _ _ answers mask event
      (scalar_read_pipe_bad_range _ jl.d raw jl.fd jl.files jl.mapped jl.pipe jl.readable range site.joint.kvm jTask _ _)
      (scalar_read_pipe_bad_range _ sl.d raw sl.fd sl.files sl.mapped sl.pipe sl.readable range site.solo.kvm sTask _ _) actual
  | true =>
    rcases early with bad | zero | ⟨p,q,jp,sq,je,se,closed⟩
    · exact Bool.noConfusion (range.symm.trans bad)
    · exact readUnchangedPair site.toChildSyscallSite _ _ answers mask event
        (scalar_read_pipe_zero _ jl.d raw jl.fd jl.files jl.mapped jl.pipe jl.readable range zero site.joint.kvm jTask _ _)
        (scalar_read_pipe_zero _ sl.d raw sl.fd sl.files sl.mapped sl.pipe sl.readable range zero site.solo.kvm sTask _ _) actual
    · exact readUnchangedPair site.toChildSyscallSite _ _ answers mask event
        (scalar_read_pipe_eof _ jl.d raw jl.fd jl.files jl.mapped jl.pipe jl.readable range jp je
          (site.inputWriter.trans closed) site.joint.kvm jTask _ _)
        (scalar_read_pipe_eof _ sl.d raw sl.fd sl.files sl.mapped sl.pipe sl.readable range sq se closed site.solo.kvm sTask _ _) actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

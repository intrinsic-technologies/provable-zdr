import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSignal

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem ReturnFrame.taskByte {s u : KernelState} {tid t a} (frame : ReturnFrame s.external u.external)
    (found : s.external.task? tid = some t) : Extra.taskByte u tid a = Extra.taskByte s tid a := by
  obtain ⟨after,hit,eq⟩ := frame.row found
  have space : after.space = t.space := congrArg ReturnTask.space eq
  simp only [Extra.taskByte,found,hit,Option.bind_eq_bind,Option.bind_some,space,KernelData.space?,frame.spaces,frame.backing]

theorem resources_of_task {s u : KernelState} {tid p n}
    (row : ∀ t, s.external.task? tid = some t → ∃ after, u.external.task? tid = some after ∧
      after.fileTable = t.fileTable ∧ after.fsContext = t.fsContext)
    (tables : u.external.fileTables = s.external.fileTables) (opened : u.external.openFiles = s.external.openFiles)
    (contexts : u.external.fsContexts = s.external.fsContexts)
    (table : SetupTable s tid n) (channels : SetupChannels s tid p n) :
    SetupTable u tid n ∧ SetupChannels u tid p n := by
  obtain ⟨t,tab,fi,fo,a,b,input,output,found,lookups⟩ := table
  obtain ⟨after,hit,files,fs⟩ := row t found
  obtain ⟨⟨t',root,atTask,atFs,zero⟩,inp,out,status,flag⟩ := channels
  cases Option.some.inj (found.symm.trans atTask)
  have descriptor (n) : descriptorFile? u tid n = descriptorFile? s tid n := by
    simp only [descriptorFile?,hit,found,Option.bind_eq_bind,Option.bind_some,files,KernelData.fileTable?,tables,opened]
  refine ⟨⟨after,tab,fi,fo,a,b,input,output,hit,?_⟩,⟨after,root,hit,?_,zero⟩,
    (descriptor _).trans inp,(descriptor _).trans out,(descriptor _).trans status,?_⟩
  · simpa only [files,KernelData.fileTable?,tables,opened] using lookups
  · simpa only [fs,KernelData.fsContext?,contexts] using atFs
  · simpa only [descriptorCloexec,found,hit,Option.bind_some,Option.bind_eq_bind,files,KernelData.fileTable?,tables] using flag

theorem ReturnFrame.resources {s u : KernelState} {tid p n} (frame : ReturnFrame s.external u.external)
    (table : SetupTable s tid n) (channels : SetupChannels s tid p n) :
    SetupTable u tid n ∧ SetupChannels u tid p n := by
  apply resources_of_task _ frame.fileTables frame.openFiles frame.fsContexts table channels
  intro t found
  obtain ⟨after,hit,eq⟩ := frame.row found
  exact ⟨after,hit,congrArg ReturnTask.files eq,congrArg ReturnTask.fs eq⟩

theorem ReturnFrame.userSetup {s u : KernelState} {tid t p j} (frame : ReturnFrame s.external u.external)
    (ctx : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s)
    (old : Holds rules tid p (.setup j) s) (found : s.external.task? tid = some t) (user : t.phase = .user)
    (current : s.external.current = some tid) : Holds rules tid p (.setup j) u := by
  obtain ⟨after,hit,eq⟩ := frame.row found
  have phase : after.phase = .user := (congrArg ReturnTask.phase eq).trans user
  have resume : taskResume? u tid = taskResume? s tid := by
    simp only [taskResume?,hit,found,Option.bind_eq_bind,Option.bind_some,user,phase,frame.current,current,ctx]
  have bytes (a bs) : taskBytes u tid a bs ↔ taskBytes s tid a bs := by
    simp only [taskBytes,frame.taskByte found]
  have pos : Position u tid p (.setup j) := by
    simpa only [Position,resume,ArmRegs.holds,InRegion,bytes] using old.1.1
  refine ⟨⟨pos,?_⟩,?_⟩
  · intro _ task entry w row blocked
    cases Option.some.inj (hit.symm.trans row)
    cases phase.symm.trans blocked
  · intro r hr
    obtain ⟨table,_,cwd,inp,out,status,flag⟩ := old.2 r (resume ▸ hr)
    obtain ⟨updated,c⟩ := frame.resources table ⟨cwd,inp,out,status,flag⟩
    exact ⟨updated,(pos r hr).imp_right (fun h => h.imp_right Or.inl),c.cwd,c.input,c.output,c.status,c.flag⟩

theorem ExitingAfterSignal.holds {s : KernelState} {tid p} (dead : ExitingAfterSignal s.external tid) :
    Holds rules tid p .killed s := by
  obtain ⟨t,w,found,phase,_⟩ := dead
  refine ⟨⟨⟨t,w,found,phase⟩,?_⟩,?_⟩
  · intro _ task e wait hit blocked
    cases Option.some.inj (found.symm.trans hit)
    cases phase.symm.trans blocked
  · simp [taskResume?,found,phase]

/-- A real dup2 reply either carries its issuing stage and physical return
slot to RET, or stages this very child for exit during signal delivery. -/
theorem dup_reply {s u : KernelState} {tid p j answers es} (mi : MachineInv s)
    (old : Holds rules tid p (.setup j) s) (high : 3 ≤ p.statusFd)
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 33) (step : Engine.step P s (.reply answers) = .next u es) :
    (∃ n, Holds rules tid p (.setup n) u ∧ Changes tid (.setup j) ⟨s,.reply answers,u,es⟩ (.setup n) ∧
      taskResume? u tid = some (live u) ∧ u.RIP.toNat = 0x400192 ∧ DupReturned u tid j n) ∨
    (Holds rules tid p .killed u ∧ ExitingAfterSignal u.external tid) := by
  obtain ⟨m,events,n,delivery,held,change,rip,found,selected,returned,ready,leaders⟩ := dup_reply_delivery mi old high pending nr step
  have refresh : call.task.rseqNotify = false := mi.childCalls.refresh mi.procs.choose_spec.tasks (Option.get_mem call.present)
  rcases signal_return ready leaders found rfl refresh delivery with ⟨frame,ctx,rfl⟩ | dead
  · obtain ⟨after,hit,eq⟩ := frame.row found
    have phase : after.phase = .user := congrArg ReturnTask.phase eq
    have callSame : (Edge.mk s (.reply answers) u es).call = (Edge.mk s (.reply answers) m es).call := by
      simp only [Edge.call,call.selected,pending,Option.bind_eq_bind,Option.bind_some,Option.pure_def,hit,found,phase,ctx]
    have finalChange : Changes tid (.setup j) ⟨s,.reply answers,u,es⟩ (.setup n) := by
      simpa only [Changes,DupSuccess,callSame] using change
    have returnIp : u.RIP.toNat = 0x400192 := (congrArg (fun c : Machine.ThreadContext => c.RIP.toNat) ctx).trans rip
    have word := returned.returnWord
    have final : DupReturned u tid j n := by
      refine ⟨ctx ▸ returned.outputFd,?_,ctx ▸ returned.result⟩
      rw [ctx]
      exact fun i hi => (frame.taskByte found).trans (word i hi)
    exact .inl ⟨n,frame.userSetup ctx held found rfl selected,finalChange,
      by simp [taskResume?,hit,phase,frame.current,selected,live,Machine.ThreadContext.capture],returnIp,final⟩
  · exact .inr ⟨dead.holds,dead⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack

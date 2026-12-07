import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Machine.Pid1Frame

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A peer event preserves the task's resumable context and observed bytes.
The resource frame permits an epoll ready list to change while keeping each
pipe's actual open description. -/
structure PeerView (s u : KernelState) (t : Tid) : Prop where
  task : u.external.task? t = s.external.task? t
  saved : taskResume? u t = taskResume? s t
  byte : ∀ a, taskByte u t a = taskByte s t a
  image : childExecutable u t = childExecutable s t
  table : ∀ id, u.external.fileTable? id = s.external.fileTable? id
  fs : ∀ id, u.external.fsContext? id = s.external.fsContext? id
  pipe : ∀ id file pipe, s.external.openFiles.openFiles.get? id = some file → file.target = .pipe pipe →
    u.external.openFiles.openFiles.get? id = some file

namespace PeerView

theorem bytes {s u t} (v : PeerView s u t) (a bs) : taskBytes u t a bs ↔ taskBytes s t a bs := by
  simp only [taskBytes,v.byte]

theorem setupTable {s u t j} (v : PeerView s u t) (old : SetupTable s t j) : SetupTable u t j := by
  obtain ⟨task,table,i,o,a,b,fi,fo,found,tab,ip,inp,si,op,out,rest⟩ := old
  exact ⟨task,table,i,o,a,b,fi,fo,v.task.trans found,(v.table _).trans tab,v.pipe _ _ _ ip inp,inp,si,
    v.pipe _ _ _ op out,out,rest⟩

private theorem pipeFd {s u t fd pipe mode} (v : PeerView s u t)
    (old : descriptorFile? s t fd = some (Llama2c.pipeFile pipe mode)) :
    descriptorFile? u t fd = some (Llama2c.pipeFile pipe mode) := by
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at old ⊢
  obtain ⟨task,found,table,tableAt,entry,slot,opened⟩ := old
  exact ⟨task,v.task.trans found,table,(v.table _).trans tableAt,entry,slot,v.pipe _ _ pipe opened rfl⟩

private theorem setupRow {s u t p j} (v : PeerView s u t) (old : SetupRow s t p j) : SetupRow u t p j := by
  intro r inTask
  obtain ⟨table,arm,cwd,fi,fo,fs,flag⟩ := old r (v.saved ▸ inTask)
  obtain ⟨task,ctx,found,context,dir⟩ := cwd
  exact ⟨v.setupTable table,by simpa only [ArmPosition,ArmRegs.holds,InRegion,v.bytes] using arm,
    ⟨task,ctx,v.task.trans found,(v.fs _).trans context,dir⟩,v.pipeFd fi,v.pipeFd fo,v.pipeFd fs,
    by simpa only [descriptorCloexec,v.task,v.table] using flag⟩

private theorem reporterLoad {s u t p} (v : PeerView s u t) (old : ReporterLoad s t p) : ReporterLoad u t p := by
  simpa only [ReporterLoad,v.saved,v.bytes] using old

theorem holds {s u t p ph} (v : PeerView s u t) (old : Holds rules t p ph s) : Holds rules t p ph u := by
  obtain ⟨⟨pos,wait⟩,row⟩ := old
  have waits : childExecutable u t ≠ some 4 → BlockedAt u t p := by
    simpa only [BlockedAt,descriptorId,v.task,v.table,v.image] using wait
  refine ⟨⟨?_,waits⟩,?_⟩
  · cases ph <;> simpa only [Position,ReporterLoad,InRegion,ArmRegs.holds,v.saved,v.bytes,v.image,v.task] using pos
  · cases ph with
    | setup _ => exact v.setupRow row
    | reporter _ => exact ⟨v.setupRow row.1,v.reporterLoad row.2⟩
    | engine => exact v.image.trans row
    | retired => exact v.task.trans row
    | engineExit | killed | loaderDeath | reporterExit => exact v.saved.trans row

theorem network {s u : KernelState} {id event es} (step : Engine.step P s (.network id event) = .next u es)
    (t : Tid) : PeerView s u t := by
  have v := Pid1View.network step
  obtain ⟨tasks,spaces,backing,cur,tables,_⟩ := network_child_tables step
  have machine := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  have captured := congrArg Machine.ThreadContext.capture machine
  have ctx : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := captured
  refine ⟨v.task t,?_,?_,?_,v.table,?_,?_⟩
  · simp only [taskResume?,v.task,cur,ctx]
  · intro a
    simp only [taskByte,v.task,KernelData.space?,spaces,backing]
  · simp only [childExecutable,v.task,KernelData.space?,spaces]
  · intro fs
    have same := congrArg (fun k : KernelState => k.external.fsContext? fs) machine
    exact same
  · intro id file pipe found target
    obtain ⟨after,atId,eq⟩ := v.forth id file found
    rwa [eq.eq (fun st h => by rw [target] at h; cases h)] at atId

end PeerView

/-- The task, its private memory, the pipe descriptions and its setup stage
all survive an accepted network decision. -/
theorem network_step {s u : KernelState} {t p ph id event es} (old : Holds rules t p ph s)
    (step : Engine.step P s (.network id event) = .next u es) :
    rules.edge t p ph ⟨s,.network id event,u,es⟩ ph ∧ Holds rules t p ph u := by
  have row := (PeerView.network step t).holds old
  refine ⟨?_,row⟩
  cases ph <;> first | exact Or.inl rfl | rfl | exact row.2

end ProvableZdr.Gate.Proof.Extra.ChildTrack

import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitLifetime
import ProvableZdr.Gate.Proof.Machine.EngineOccupied

import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenRows

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The concrete image and source pipe installed by the recorded exec. -/
structure EngineInput (s : KernelState) (tid : Tid) (pipe : PipeId) : Prop where
  image : EngineAt s tid
  stdin : ∃ f, descriptorFile? s tid 0 = some f ∧ f.target = .pipe pipe

theorem recordExecInput {h j w i q run joint} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (rec : Recorded h i q run joint) : EngineInput joint run.tid run.source := by
  obtain ⟨image,slot,_⟩ := recordExecResources inv src rec
  exact ⟨image,_,slot,rfl⟩

namespace EngineInput

private theorem selectors {s u : KernelState} {tid pipe t} (old : EngineInput s tid pipe)
    (after : u.external.task? tid = some t)
    (rows : ∃ b, s.external.task? tid = some b ∧ t.space = b.space ∧ t.fileTable = b.fileTable)
    (exe : ∀ sid, (u.external.space? sid).bind (·.executable) = (s.external.space? sid).bind (·.executable))
    (tables : u.external.fileTables = s.external.fileTables) (files : u.external.openFiles = s.external.openFiles) :
    EngineInput u tid pipe := by
  obtain ⟨b,before,space,tab⟩ := rows
  obtain ⟨f,slot,target⟩ := old.stdin
  exact ⟨⟨old.image.1,(childExecutable_of_task exe after before space).trans old.image.2⟩,f,
    by simpa only [descriptorFile?,after,before,Option.bind_eq_bind,Option.bind_some,tab,KernelData.fileTable?,tables,files] using slot,target⟩

private theorem ofRows {s u tid pipe t} (old : EngineInput s tid pipe)
    (found : u.external.task? tid = some t) (row : ChildKept s.external u.external)
    (tabs : u.external.fileTables = s.external.fileTables) (files : u.external.openFiles = s.external.openFiles) :
    EngineInput u tid pipe := by
  obtain ⟨b,before,fields⟩ := row.tasks _ _ found
  exact selectors old found ⟨b,before,fields.1,fields.2.1⟩ row.exe tabs files

theorem run {s u tid pipe t inputs es} (mi : MachineInv s) (old : EngineInput s tid pipe)
    (step : Engine.step P s (.run inputs) = .next u es) (found : u.external.task? tid = some t) :
    EngineInput u tid pipe := by
  have fds := Pid1Cases.run_frame mi step
  rcases (KernelFrame.run mi step).tasks with kept | ⟨actor,mid,caller,entry,_,kept,callerAt,eq⟩
  · exact ofRows old found kept fds.tables fds.opened
  · apply selectors old found _ (fun id => by rw [eq]; exact kept.exe id) fds.tables fds.opened
    rw [eq,task?_setTask] at found
    split at found
    · subst actor; cases found
      obtain ⟨b,atB,fields⟩ := kept.tasks _ _ callerAt
      exact ⟨b,atB,fields.1,fields.2.1⟩
    · obtain ⟨b,atB,fields⟩ := kept.tasks _ _ found
      exact ⟨b,atB,fields.1,fields.2.1⟩

theorem schedule {s u tid who pipe t es} (mi : MachineInv s) (old : EngineInput s tid pipe)
    (step : Engine.step P s (.schedule who) = .next u es) (found : u.external.task? tid = some t) :
    EngineInput u tid pipe := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have kept := ScheduleRows.schedule ready step
  exact ofRows old found (ChildKept.schedule ready step) kept.tables kept.opened

theorem complete {s u tid pipe t caller es} {r : Syscalls.Result}
    (old : EngineInput {s with external := r.kernel} tid pipe) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ c fp, r.outcome ≠ .restores c fp)
    (done_ : Engine.completeSyscall P s caller r = .next u es) (found : u.external.task? tid = some t) :
    EngineInput u tid pipe := by
  have kept := KernelFrame.completion ready noRestore done_
  exact ofRows old found kept.child kept.rows.tables kept.rows.opened

/-- Resolve the preserved descriptor entry against the open-file provenance of the handler. -/
theorem ofEntries {s u : KernelState} {tid pipe} (old : EngineInput s tid pipe)
    (image : EngineAt u tid)
    (entries : ∀ entry, KernelFrame.ResolvedEntry s.external tid 0 entry →
      KernelFrame.ResolvedEntry u.external tid 0 entry)
    (opened : ∀ id before after, s.external.openFiles.openFiles.get? id = some before →
      u.external.openFiles.openFiles.get? id = some after → TargetKept before.target after.target) :
    EngineInput u tid pipe := by
  obtain ⟨f,slot,target⟩ := old.stdin
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at slot
  obtain ⟨t,found,tab,table,entry,fd,file⟩ := slot
  obtain ⟨t',tab',f',found',table',fd',file'⟩ := entries entry ⟨t,tab,f,found,table,fd,file⟩
  have kept := opened _ _ _ file file'
  rw [target] at kept
  exact ⟨image,f',by simpa only [descriptorFile?,found',Option.bind_eq_bind,Option.bind_some,table',fd'] using file',
    kept.eq ⟨nofun,nofun,nofun⟩⟩

theorem ofFilesKept {s u : KernelState} {tid pipe} (old : EngineInput s tid pipe)
    (image : EngineAt u tid)
    (entries : ∀ entry, KernelFrame.ResolvedEntry s.external tid 0 entry →
      KernelFrame.ResolvedEntry u.external tid 0 entry)
    (files : FilesKept s.external u.external) : EngineInput u tid pipe := by
  apply old.ofEntries image entries
  intro id before after hit got
  obtain ⟨b,oldFile,_,target⟩ := files.opened id after got
  exact Option.some.inj (oldFile.symm.trans hit) ▸ target

/-- A live task keeps its input through each ordinary pending reply. -/
theorem closedHandler {h s w caller tid pipe answers r u es task}
    (inv : Invariant installed h s w) (mi : MachineInv s) (old : EngineInput s tid pipe)
    (call : KernelData.PendingSyscall s.external caller)
    (step : Engine.step P s (.reply answers) = .next u es)
    (pending : s.external.pendingSyscall? caller = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers)
    (found : r.kernel.task? tid = some task) (live : ∀ work, task.phase ≠ .exiting work) :
    EngineInput {s with external := r.kernel} tid pipe := by
  have kept := (Handlers.closed (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    mi.sockets (KernelFrame.callerTargets mi call) (KernelFrame.ioctlSite mi call) member ran).1.replied
  obtain ⟨b,atB,space,_⟩ := kept.tasks tid task found
  have image : EngineAt {s with external := r.kernel} tid :=
    ⟨old.image.1,(childExecutable_of_task kept.exe found atB space).trans old.image.2⟩
  apply old.ofFilesKept image _ kept.files
  have frame := KernelFrame.engine_descriptor_handler inv mi step call rfl pending ran
    tid task old.image.1 found live image.2
  rcases frame with ⟨_,entries⟩ | ⟨⟨_,nr⟩,_⟩
  · exact fun e => entries 0 (by decide) e
  · rw [nr] at member
    exact False.elim ((by decide : 59 ∉ closedReplyNumbers) member)

theorem archHandler {s caller tid pipe answers r task}
    (mi : MachineInv s) (old : EngineInput s tid pipe)
    (call : KernelData.PendingSyscall s.external caller)
    (nr : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (found : r.kernel.task? tid = some task) : EngineInput {s with external := r.kernel} tid pipe := by
  obtain ⟨_,eq | eq⟩ := Procs.arch_result mi call nr ran
  · rw [eq]; exact old
  · obtain ⟨_,atCaller,_⟩ := pendingSyscall_lookup call
    rw [eq] at found ⊢
    let changed := {call.task with phase := Task.Phase.syscall (VM.withFS call.entry (Engine.syscallArguments call.entry.context).arg2)}
    change (s.external.setTask caller changed).task? tid = some task at found
    change EngineInput {s with external := s.external.setTask caller changed} tid pipe
    apply selectors (u := {s with external := s.external.setTask caller changed}) old found _ (fun _ => rfl) rfl rfl
    rw [task?_setTask] at found
    split at found
    · subst caller
      have equal := Option.some.inj found
      rw [← equal]
      exact ⟨_,atCaller,rfl,rfl⟩
    · exact ⟨_,found,rfl,rfl⟩

theorem openHandler {s tid pipe answers r task}
    (mi : MachineInv s) (old : EngineInput s tid pipe)
    (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external 2 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r)
    (found : r.kernel.task? tid = some task) (live : ∀ work, task.phase ≠ .exiting work) :
    EngineInput {s with external := r.kernel} tid pipe := by
  obtain ⟨tasks,_,_,_,value,out⟩ := Files.open_dispatch_process_tables ran
  have oldRow : s.external.task? tid = some task := by
    simpa only [KernelData.task?,tasks] using found
  have post := KernelStop.IoFrames.childOpenReply mi old.image.1 call nr ran (by rw [out]; nofun)
  have image : EngineAt {s with external := r.kernel} tid :=
    ⟨old.image.1,(childExecutable_of_task post.1.exe found oldRow rfl).trans old.image.2⟩
  apply old.ofEntries image
  · have frame := KernelFrame.engine_descriptor_open mi ran (fun _ => False)
      tid task old.image.1 found live image.2
    exact fun e => (frame.resolve_right (fun h => h.1)).2 0 (by decide) e
  · intro id f g before after
    obtain ⟨f',got,_,target⟩ := post.2.2.kept id f before
    exact Option.some.inj (got.symm.trans after) ▸ target

/-- Every permitted engine syscall before exit-group preserves fd 0 on a live raw successor. -/
theorem engineHandler {h s w tid pipe answers r u es task}
    (inv : Invariant installed h s w) (mi : MachineInv s) (old : EngineInput s tid pipe)
    (call : KernelData.PendingSyscall s.external tid)
    (step : Engine.step P s (.reply answers) = .next u es)
    (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (allowed : (Engine.syscallNumber call.entry.context).toNat ∈ Llama2c.allowedNumbers)
    (other : Engine.syscallNumber call.entry.context ≠ 231)
    (found : r.kernel.task? tid = some task) (live : ∀ work, task.phase ≠ .exiting work) :
    EngineInput {s with external := r.kernel} tid pipe := by
  have census : ∀ n ∈ Llama2c.allowedNumbers,
      n ∈ closedReplyNumbers ∨ n = 2 ∨ n = 158 ∨ n = 231 := by decide
  rcases census _ allowed with ordinary | opened | arch | exit_
  · exact old.closedHandler inv mi call step pending ran ordinary found live
  · have nr : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq opened
    exact old.openHandler mi call nr (nr ▸ ran) found live
  · exact old.archHandler mi call (BitVec.eq_of_toNat_eq arch) ran found
  · exact (other (BitVec.eq_of_toNat_eq exit_)).elim

end EngineInput
end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

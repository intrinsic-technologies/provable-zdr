import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExec
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecFileFrame

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A surviving slot carries its entire original pipe description
through the actual loader release and signal delivery. -/
private theorem pipe_slots_at_exec {s u : KernelState} {answers es tid task table}
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (found : s.external.task? tid = some task) (tab : s.external.fileTable? task.fileTable = some table) :
    ∀ {fd id pipe mode}, table.descriptors.get? fd = some ⟨id,false⟩ →
      s.external.openFiles.openFiles.get? id = some (Llama2c.pipeFile pipe mode) →
      descriptorFile? u tid fd = some (Llama2c.pipeFile pipe mode) := by
  obtain ⟨call,r,ip,sp,_,nr,run,out,done_⟩ := KernelFrame.executed_handler mi step hit found
  obtain ⟨_,facts⟩ := mi.procs
  have installed := (Procs.ExecCall.dispatch_tables mi facts call nr run).2 ip sp out
  have result := KernelFrame.childExecveFilesFilters mi call nr run
  have after := KernelFrame.completion result.1.1.ready result.2 done_
  have files := result.1.2.2.1.trans after.child.files
  cases Option.some.inj ((pendingSyscall_lookup call).2.1.symm.trans found)
  obtain ⟨t,dest,ht,hd,shape,resolves⟩ := installed.completed after table tab
  intro fd id pipe mode slot file
  have kept : dest.descriptors.get? fd = some ⟨id,false⟩ := by
    rw [shape]
    simp [FileTable.closeOnExec, Std.TreeMap.get?_eq_getElem?,
      show table.descriptors[fd]? = some ⟨id,false⟩ from slot]
  obtain ⟨f,opened⟩ := Option.isSome_iff_exists.mp (resolves fd _ kept (Option.isSome_of_eq_some file))
  obtain ⟨_,prior,status,target⟩ := files.opened _ _ opened
  cases Option.some.inj (prior.symm.trans file)
  obtain ⟨old,was,offset⟩ := handler_offsets mi call nr run out id f (after.rows.opened ▸ opened)
  cases Option.some.inj (was.symm.trans file)
  have kind : f.target = .pipe pipe := target.eq ⟨nofun,nofun,nofun⟩
  have same : f = Llama2c.pipeFile pipe mode := by
    cases f
    change _ = OpenTarget.pipe pipe at kind
    change _ = mode at status
    change 0 = _ at offset
    cases kind; cases status; cases offset
    rfl
  simpa only [descriptorFile?,ht,hd,kept,Option.bind_eq_bind,Option.bind_some,same] using opened

/-- Tie all three inherited stdio slots to the channel identities carried
from this child's particular fork. -/
theorem channels_at_exec {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ChildTrack rules h s) (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ pre f tail p, h = pre ++ f :: tail ∧ Birth pre f tid p ∧
      (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid) ∧
      Walk rules tid p f.after tail (.setup 3) s ∧
      descriptorFile? u tid 0 = some (Llama2c.pipeFile p.input 0) ∧
      descriptorFile? u tid 1 = some (Llama2c.pipeFile p.output 1) ∧
      descriptorFile? u tid 2 = some (Llama2c.pipeFile p.output 1) := by
  obtain ⟨pre,f,tail,p,cut,birth,live,walk⟩ := record_at_exec inv mi old hit
  obtain ⟨call,_,_,_,_⟩ := pending_at_exec mi hit
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨setup,_,_,input,output,_⟩ := walk.last.2 _ saved
  obtain ⟨task,tab,inId,outId,_,_,_,_,found,table,_,_,_,_,_,_,_,_,_,fd0,fd1,fd2,_,fd5⟩ := setup
  have zero := fd0 (by decide)
  have one := fd1 (by decide)
  have two := fd2 (by decide)
  change descriptorFile? s tid 0 = _ at input
  simp only [descriptorFile?,found,table,zero,fd5,Option.bind_eq_bind,Option.bind_some] at input output
  have kept := @pipe_slots_at_exec _ _ _ _ _ _ _ mi step hit found table
  exact ⟨pre,f,tail,p,cut,birth,live,walk,kept zero input,kept one output,kept two output⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack

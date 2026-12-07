import ProvableZdr.Spec.Gate.Projection
import ProvableZdr.Gate.Contracts.Launch.ChildBridge

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude Spec.Gate.ChildKernel

private theorem selected {joint start : KernelState} {tid : Tid} {source sink : PipeId}
    (projected : projectStart joint tid source sink = some start) :
    ∃ c : Child, ∃ reader, c.tid = tid ∧ joint.external.task? tid = some c.task ∧
      joint.external.fileTable? c.task.fileTable = some c.descriptors ∧
      joint.external.fsContext? c.task.fsContext = some c.fs ∧
      start = {joint with external := projectKernel c joint.external reader source sink} := by
  unfold projectStart at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at projected
  obtain ⟨_, _, t, ht, p, _, sp, _, fds, fd, fs, dir, ⟨r, _⟩, _, rfl⟩ := projected
  exact ⟨⟨tid, t, p, sp, fds, fs⟩, r, rfl, ht, fd, dir, rfl⟩

private theorem task_lookup (c : Child) (k : KernelData) (r a b) :
    (projectKernel c k r a b).task? c.tid = some c.soloTask := by
  change (c.kernel k pid1.toProcessId r a b).task? c.tid = _
  simp [ChildBridge.task?_kernel]

/-- Projecting the exec state retains the authenticated checkpoint and tokenizer,
including their page lists and file-backed bytes. -/
theorem project_exec_files {joint start : KernelState} {tid : Tid} {source sink : PipeId}
    {body : List UInt8} {model tokenizer : FileId}
    (projected : projectStart joint tid source sink = some start)
    (files : Llama2c.Files joint tid body model tokenizer) :
    Llama2c.Files start tid body model tokenizer := by
  obtain ⟨c,r,rfl,task,_,fs,rfl⟩ := selected projected
  refine ⟨?_, files.regular⟩
  obtain ⟨root,dir,md,t,fc,rootId,dirId,complete,m,tok,metadata,kind,mode,uid,gid,ty,writable,encrypted,verity,dax,acl,ht,hfs,cwd⟩ := files.root
  rw [task] at ht
  cases ht
  rw [fs] at hfs
  cases hfs
  exact ⟨root,dir,md,c.soloTask,c.fs,rootId,dirId,complete,m,tok,metadata,kind,mode,uid,gid,ty,writable,
    encrypted,verity,dax,acl,task_lookup c _ r _ _, rfl,cwd⟩

/-- The projected task has exactly the same descriptor table as the joint child,
including its high-water mark. -/
theorem project_exec_table {joint start : KernelState} {tid : Tid} {source sink : PipeId}
    (projected : projectStart joint tid source sink = some start) :
    ∃ t u table, joint.external.task? tid = some t ∧ start.external.task? tid = some u ∧
      joint.external.fileTable? t.fileTable = some table ∧ start.external.fileTable? u.fileTable = some table := by
  obtain ⟨c,r,rfl,task,table,_,rfl⟩ := selected projected
  exact ⟨c.task,c.soloTask,c.descriptors,task,task_lookup c _ r _ _,table,rfl⟩

private theorem kept_of_entry {c : Child} {fd : DescriptorNumber} {d : DescriptorEntry}
    (entry : c.descriptors.descriptors.get? fd = some d) (reader : OpenFileId) :
    c.keepFile reader d.openFileId = true := by
  unfold Child.keepFile
  rw [Bool.or_eq_true]
  right
  exact List.any_eq_true.mpr ⟨(fd,d), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr entry, by simp⟩

/-- Every fd the child can resolve before projection resolves to the identical
open file description afterwards, including stdin, stdout and stderr. -/
theorem project_exec_fd {joint start : KernelState} {tid : Tid} {source sink : PipeId}
    (projected : projectStart joint tid source sink = some start) (fd : DescriptorNumber) :
    descriptorFile? start tid fd = descriptorFile? joint tid fd := by
  obtain ⟨c,r,rfl,task,table,_,rfl⟩ := selected projected
  have lookup := task_lookup c joint.external r source sink
  have fds : (projectKernel c joint.external r source sink).fileTable? c.soloTask.fileTable =
      some c.descriptors := rfl
  unfold descriptorFile?
  simp only [lookup, task, table, fds, Option.bind_eq_bind, Option.bind_some]
  cases h : c.descriptors.descriptors.get? fd with
  | none => rfl
  | some d =>
    have kept := kept_of_entry h r
    simp [projectKernel, kept]
    cases joint.external.openFiles.openFiles[d.openFileId]? <;> rfl

end ProvableZdr.Gate.Proof

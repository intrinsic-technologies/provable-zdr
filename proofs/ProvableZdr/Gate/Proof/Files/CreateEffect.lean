import ProvableZdr.Gate.Proof.Files.Caller
import ProvableZdr.Gate.Proof.Files.Creation
import ProvableZdr.Gate.Proof.Files.CreatePath
import ProvableZdr.Gate.Proof.Files.Lookup

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

local macro "searchIds" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.KernelState `LinuxUser.KernelData.nextUnused.go))

theorem fresh_at_cursor (k : KernelData) (unused : k.fileIdInUse k.fileSystem.nextFile = false) :
    k.freshFile = k.fileSystem.nextFile := by
  change searchIds k.fileIdsInUse k.fileIdsInUse.size k.fileSystem.nextFile = _
  cases k.fileIdsInUse.size with
  | zero => rfl
  | succ fuel =>
    change (if k.fileIdsInUse.contains k.fileSystem.nextFile then _ else _) = _
    rw [show k.fileIdsInUse.contains k.fileSystem.nextFile = false from unused]
    rfl

/-- A creating-open reply retains the file shape on early errors, and satisfies the
same edge contract on both ways Linux can leave the new inode in the filesystem. -/
theorem create_effect_contract_bytes {h s w d u es c}
    (inv : Invariant installed h s w) (observed : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 2) (ptr : c.args.arg1 = 0x4070ef)
    (flags : c.args.arg2 = 0x800c1) (rs : Open.Resources)
    (space : s.external.space? ⟨0⟩ = some rs.space)
    (uid : rs.credentials.fsuid = 0) (gid : rs.credentials.fsgid = 0)
    (umask : rs.fsContext.umask = 0o022)
    (free : s.external.fileSystem.metadata.get? 7 = none →
      h.countP allocated = 0 ∧ s.external.fileIdInUse s.external.fileSystem.nextFile = false)
    (choice : Open.Choice s.external rs createRequest)
    (tree : u.external.fileSystem = (Open.effect s.external rs createRequest choice).kernel.fileSystem)
    (backing : ∀ p ∈ u.external.fileSystem.pages, ∀ off < BackingStore.pageSize,
      u.external.backing.read p off = (Open.effect s.external rs createRequest choice).kernel.backing.read p off) :
    OnlyModelFile ⟨s,d,u,es⟩ := by
  have shape := shape_before_pid1_call inv observed pid
  have prior := fun e member => (inv.edges e member).files
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨back, unchanged | created⟩ := create_choice_files s.external rs choice
  · apply onlyModelFile_of_frame shape
    refine ⟨tree.trans unchanged,?_⟩
    intro p hp off limit
    exact (backing p ((tree.trans unchanged) ▸ hp) off limit).trans (congrArg (fun b : BackingStore => b.read p off) back)
  · obtain ⟨path,parent,name,dir,_,prepared,found,_,md,kind,mode,owner,group,changed⟩ := created
    have exactPath := create_prepare_model layout space
    rw [exactPath] at prepared
    cases prepared
    obtain ⟨rfl,rfl,rfl,missing⟩ := create_lookup shape (root_metadata_history inv.reached prior) uid found
    obtain ⟨none,unused⟩ := free missing
    have next : s.external.fileSystem.nextFile = 7 := by
      simpa only [none,Nat.add_zero] using (allocator_history inv.reached prior).1
    rw [(fresh_at_cursor _ unused).trans next] at changed
    obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
    have writer := create_model_writer layout (Option.isSome_iff_exists.mpr ⟨t,task⟩)
      observed pid nr ptr flags
    apply onlyModelFile_of_create_bytes shape ((actor_of_call observed).trans (congrArg some pid)) writer
      next (tree.trans changed) kind _ (owner.trans uid) (group.trans (create_group gid)) (fun p hp off limit =>
        (backing p hp off limit).trans (congrArg (fun b : BackingStore => b.read p off) back))
    rw [mode,umask]
    apply create_mode

end ProvableZdr.Gate.Proof.Files

import ProvableZdr.Gate.Proof.Files.CreateDispatch
import ProvableZdr.Gate.Proof.Files.CreateEffect
import ProvableZdr.Gate.Proof.Files.PrivateReturn

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The successful LinuxUser decision that dispatches the saved creating open,
including errors after linking the inode and all accepted return-time writes. -/
theorem create_reply_contract {h s w u es answers c}
    (inv : Invariant installed h s w) (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 2) (flags : c.args.arg2 = 0x800c1)
    (ptr : c.args.arg1 = 0x4070ef) (mode : c.args.arg3 = 0o444)
    (creds : ∀ t, s.external.task? pid1 = some t → t.credentials.fsuid = 0 ∧ t.credentials.fsgid = 0)
    (mask : ∀ t fs, s.external.task? pid1 = some t → s.external.fsContext? t.fsContext = some fs →
      fs.umask = 0o022)
    (free : s.external.fileSystem.metadata.get? 7 = none →
      h.countP allocated = 0 ∧ s.external.fileIdInUse s.external.fileSystem.nextFile = false) :
    OnlyModelFile ⟨s,.reply answers,u,es⟩ := by
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_,_,_,sp,_,vm,_⟩ := layout.source
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  have current : s.external.current = some pid1 := (actor_of_call observed).trans (congrArg some pid)
  have active : s.external.currentTask? = some t := by simp [KernelData.currentTask?,current,task]
  obtain ⟨r,dispatch,complete⟩ := pid1_dispatch inv.endpoint.pid1Process step observed pid
  rw [nr] at dispatch
  obtain ⟨rs,choice,rsSpace,rsCred,fs,kernel,out⟩ := create_dispatch layout inv.endpoint.noKvm
    active (layout.taskSpace t task) vm ptr flags mode dispatch
  obtain ⟨uid,gid⟩ := creds t task
  have umask := mask t rs.fsContext task (by simpa [KernelData.currentFsContext?,active] using fs)
  obtain ⟨tasks,_,_⟩ := open_dispatch_tables dispatch
  obtain ⟨spaces,pages⟩ := create_choice_pages s.external rs choice
  rw [← kernel] at spaces pages
  have privatePages := inv.endpoint.refined.machine.privateWrites
  have priv : Control.PrivateWrites r.kernel := by
    constructor
    · intro sp present
      exact privatePages.anonymous sp (by simpa only [KernelData.space?,spaces] using present)
    · intro sp present a m bp lookup write back member
      exact privatePages.disjoint sp (by simpa only [KernelData.space?,spaces] using present)
        a m bp lookup write back (pages _ member)
  have frame := quiet_return_files out priv (fun after found => by
    have before : s.external.task? pid1 = some after := by simpa only [KernelData.task?,tasks] using found
    exact ⟨inv.endpoint.pid1Quiet.not_pending before,layout.taskSpace after before⟩) complete
  apply create_effect_contract_bytes inv observed pid nr ptr flags rs (rsSpace ▸ vm)
    (rsCred ▸ uid) (rsCred ▸ gid) umask free choice
  · rw [frame.tree,kernel]
  · intro p hp off limit
    rw [frame.tree] at hp
    exact (frame.bytes p hp off limit).trans (congrArg (fun k : KernelData => k.backing.read p off) kernel)

end ProvableZdr.Gate.Proof.Files

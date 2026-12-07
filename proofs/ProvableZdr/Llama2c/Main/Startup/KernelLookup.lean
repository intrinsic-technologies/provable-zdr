import ProvableZdr.Llama2c.Calls.OpenReply

namespace ProvableZdr.Llama2c.Main.Startup
open X86 LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Kernel lookups used by the checkpoint's open syscall. All of them
    survive writes to the backing and both kinds of TLS task update. -/
structure KernelLookup (base m : KernelData) : Prop where
  current : m.current=base.current
  selected : m.currentSpace?=base.currentSpace?
  table : m.currentFileTable?=base.currentFileTable?
  cwd : m.currentFsContext?=base.currentFsContext?
  descriptions : m.openFiles=base.openFiles
  tables : m.fileTables=base.fileTables
  identities : m.hostFacts.fileIdentitiesMapped=base.hostFacts.fileIdentitiesMapped
  spaces : m.spaces=base.spaces
  ttys : m.ttys=base.ttys
  settings : m.hostFacts.settings=base.hostFacts.settings

namespace KernelLookup
theorem refl (m : KernelData) : KernelLookup m m := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem backing {base m} (h : KernelLookup base m) (b : BackingStore) :
    KernelLookup base {m with backing:=b} :=
  ⟨h.current,h.selected,h.table,h.cwd,h.descriptions,h.tables,h.identities,h.spaces,h.ttys,h.settings⟩

theorem setTask {base m tid task} (h : KernelLookup base m) (cur : m.current=some tid)
    (found : m.task? tid=some task) (t : Task) (space : t.space=task.space)
    (tab : t.fileTable=task.fileTable) (fs : t.fsContext=task.fsContext) : KernelLookup base (m.setTask tid t) := by
  have before : m.currentTask?=some task := by simp [KernelData.currentTask?,cur,found]
  have after_ : (m.setTask tid t).currentTask?=some t := by simp [KernelData.currentTask?,cur,task?_setTask]
  refine ⟨h.current,?_,?_,?_,h.descriptions,h.tables,h.identities,h.spaces,h.ttys,h.settings⟩
  · rw [← h.selected,KernelData.currentSpace?,after_,KernelData.currentSpace?,before]
    change m.space? t.space=m.space? task.space; rw [space]
  · rw [← h.table,KernelData.currentFileTable?,after_,KernelData.currentFileTable?,before]
    change m.fileTable? t.fileTable=m.fileTable? task.fileTable; rw [tab]
  · rw [← h.cwd,KernelData.currentFsContext?,after_,KernelData.currentFsContext?,before]
    change m.fsContext? t.fsContext=m.fsContext? task.fsContext; rw [fs]

theorem phase {base m n tid} (h : KernelLookup base m) (p : PhaseChanged m n tid) (cur : m.current=some tid) :
    KernelLookup base n := by
  obtain ⟨t,ph,found,_,_,rfl⟩ := p
  exact h.setTask cur found {t with phase:=ph} rfl rfl rfl

theorem clearTid {base m n tid ptr} (h : KernelLookup base m) (set : ClearChildTidSet m n tid ptr) (cur : m.current=some tid) :
    KernelLookup base n := by
  obtain ⟨t,found,rfl⟩ := set
  exact h.setTask cur found {t with clearChildTid:=ptr} rfl rfl rfl

end KernelLookup
end ProvableZdr.Llama2c.Main.Startup

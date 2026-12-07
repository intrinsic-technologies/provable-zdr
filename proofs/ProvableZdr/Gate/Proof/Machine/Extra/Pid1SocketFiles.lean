import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsCore
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Every socket open description has a descriptor in init's own table. -/
def SocketsInPid1Table (s : KernelState) : Prop :=
  ∀ id file sock, s.external.openFiles.openFiles.get? id = some file → file.target = .socket sock →
    ∃ fd, descriptorId s pid1 fd = some id

namespace Pid1SocketFiles

/-- The file lookup used by `descriptorId`, factored through the kernel data for
the intermediate states of a handler. -/
def slot (k : KernelData) (fd : DescriptorNumber) : Option OpenFileId := do
  let t ← k.task? pid1
  let table ← k.fileTable? t.fileTable
  return (← table.descriptors.get? fd).openFileId

def Holds (k : KernelData) : Prop :=
  ∀ id file sock, k.openFiles.openFiles.get? id = some file → file.target = .socket sock →
    ∃ fd, slot k fd = some id

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : Holds s.external := by
  intro id file sock hit
  rw [boot_no_files loaded id] at hit
  cases hit

def SocketBack (k u : KernelData) : Prop :=
  ∀ id file sid, u.openFiles.openFiles.get? id = some file → file.target = .socket sid →
    ∃ old, k.openFiles.openFiles.get? id = some old ∧ old.target = .socket sid

theorem socketBack_of_files {k u : KernelData} (rows : FilesKept k u) : SocketBack k u := by
  intro id file sid hit target
  obtain ⟨old,was,_,same⟩ := rows.opened _ _ hit
  refine ⟨old,was,?_⟩
  rcases same with eq | ⟨_,_,tag,_⟩ | ⟨_,_,tag,_⟩ | ⟨_,_,tag,_⟩
  · exact eq.symm.trans target
  all_goals rw [target] at tag; contradiction

theorem of_slots {k u : KernelData} (prior : Holds k) (files : SocketBack k u)
    («slots» : ∀ fd id, slot k fd = some id → slot u fd = some id) : Holds u := by
  intro id file sid hit target
  obtain ⟨old,was,tag⟩ := files _ _ _ hit target
  obtain ⟨fd,atFd⟩ := prior _ _ _ was tag
  exact ⟨fd,«slots» _ _ atFd⟩

theorem slot_forth {k u : KernelData} (same : ForkHistory.Pid1FdsEq k u) :
    ∀ fd id, slot k fd = some id → slot u fd = some id := by
  intro fd id atFd
  simp only [slot,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at atFd ⊢
  obtain ⟨t,atTask,tab,atTab,e,hit,rfl⟩ := atFd
  obtain ⟨t',now,ft,_⟩ := same.task _ atTask
  obtain ⟨tab',tabled,entries,_⟩ := same.table _ _ atTask atTab
  exact ⟨t',now,tab',ft.symm ▸ tabled,e,entries ▸ hit,rfl⟩

theorem of_exact {k u : KernelData} (prior : Holds k) (frame : ForkHistory.Pid1FdsEq.TablesOpenEq k u) : Holds u :=
  of_slots prior (fun _ f _ hit target => ⟨f,frame.files ▸ hit,target⟩) (slot_forth frame.toPid1FdsEq)

theorem network {s u sid ev es} (prior : Holds s.external) (step : Engine.step P s (.network sid ev) = .next u es) :
    Holds u.external := by
  obtain ⟨tasks,_,_,_,tables,files⟩ := network_child_tables step
  apply of_slots prior
  · intro id file sock hit target
    obtain ⟨old,was,_,tag | eq⟩ := files _ _ hit
    · obtain ⟨a,b,tag,_⟩ := tag
      rw [target] at tag
      contradiction
    · exact ⟨old,was,eq.symm.trans target⟩
  · intro fd id h
    simpa only [slot,KernelData.task?,KernelData.fileTable?,tasks,tables] using h

theorem retry {s u tid a es} (prior : Holds s.external) (mi : MachineInv s) (next : MachineInv u)
    (step : Engine.step P s (.resume tid a) = .next u es) : Holds u.external := by
  have frame := KernelFrame.resume mi step
  obtain ⟨_,_,t,e,_,_,_,row,_,resumed,_⟩ := frame.trace
  obtain ⟨new,now,_⟩ := next.pid1.pid1Process.task
  apply of_slots prior (socketBack_of_files frame.files)
  intro fd id atFd
  by_cases same : tid = pid1
  · subst tid
    have table := (resumed.self new now).2.1
    simpa only [slot,now,row,Option.bind_some,Option.bind_eq_bind,table,KernelData.fileTable?,frame.passive.tables] using atFd
  · obtain ⟨old,was,kept⟩ := resumed.others pid1 new (Ne.symm same) now
    simpa only [slot,now,was,Option.bind_some,Option.bind_eq_bind,kept.2.1,KernelData.fileTable?,frame.passive.tables] using atFd

/-- Only a reply needs a handler-specific argument. Runs and schedules preserve
the descriptor table, and retries can only remove open-file rows. -/
theorem step_of_reply {s u d es} (prior : Holds s.external) (mi : MachineInv s) (next : MachineInv u)
    (step : Engine.step P s d = .next u es)
    (reply : ∀ a, d = .reply a → Holds u.external) : Holds u.external := by
  cases d with
  | run i => exact of_exact prior (ForkHistory.Pid1FdsEq.TablesOpenEq.run mi step)
  | schedule tid => exact of_exact prior (ForkHistory.Pid1FdsEq.TablesOpenEq.schedule
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step)
  | resume tid a => exact retry prior mi next step
  | network sid ev => exact network prior step
  | reply a => exact reply a rfl
  | externalPipeEnd _ | reapExternal _ | trigger _ _ => exact (KernelFrame.accepted mi step).elim

end Pid1SocketFiles
end ProvableZdr.Gate.Proof.Extra.KernelStop

import ProvableZdr.Gate.Proof.Machine.Quiet.RestIoStores

namespace ProvableZdr.Gate.Proof.QuietRest.IoStorage
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame
open Sub.PhaseWindows Sub.PhaseWindows.ChildReadsIO Sub.ChildExecPath Sub.CatalogFrames.PageRows

private theorem tables {base k u} (old : IoStorage base k) (tasks : u.tasks = k.tasks)
    (spaces : u.spaces = k.spaces) (back : u.backing = k.backing)
    (files : u.fileSystem.contents = k.fileSystem.contents) : IoStorage base u :=
  old.advance (contents_step tasks spaces back files) (by simp only [KernelData.space?,spaces]) (.same spaces back)

private theorem setTask {base k id t} (old : IoStorage base k) (new : Task) (found : k.task? id = some t)
    (space : new.space = t.space) : IoStorage base (k.setTask id new) :=
  old.advance (.setTask _ _ _ found space.symm) rfl (.same rfl rfl)

private theorem queue {base k} (old : IoStorage base k) (id : Tid) (info : Signal.Info) :
    IoStorage base (k.modifyTask id fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) :=
  old.advance (.modifyTask _ _ _ (fun _ => rfl)) rfl (.same rfl rfl)

private theorem fatal {base k} (old : IoStorage base k) (pid proc status members) :
    IoStorage base (VM.startGroupExitMembers k pid proc status members) := by
  have stored := Stored.groupExit k pid proc status members
  have origins := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)
    (show TaskSpaceOrigins k k from fun _ t hit => ⟨t,hit,rfl⟩) pid proc status members
  have files : (VM.startGroupExitMembers k pid proc status members).fileSystem = k.fileSystem := by
    have keep := congrArg KernelData.fileSystem stored.fields
    exact keep
  exact old.advance (.of_frame (.of_tables stored.spaces files origins
    (Nat.le_of_eq (congrArg BackingStore.nextPage stored.backing).symm)))
    (by simp only [KernelData.space?,stored.spaces]) (.same stored.spaces stored.backing)

instance body (base : KernelData) : ExactWalk.BodyCore (IoStorage base) where
  tables old tasks spaces files backing _ _ _ _ := tables old tasks spaces backing (congrArg FileSystem.contents files)
  task old found _ space _ _ := setTask old _ found space
  stores old edits := old.stores edits
  queue id info old := queue old id info
  fatal pid proc status old _ _ _ := fatal old pid proc status _

instance regular (base : KernelData) : ExactIO.RegularEdits (IoStorage base) where
  tables old tasks spaces _ _ backing contents := tables old tasks spaces backing contents
  sync {k} file old := by
    obtain ⟨kept,space⟩ := sync_reads old.isolated.2 file
    exact old.reads (fun alloc => (ParentFileMemory.sync k alloc file).pages alloc) space kept
  written {k} file pos bytes old := by
    obtain ⟨kept,space⟩ := writeFile_reads old.isolated.2 file pos bytes
    exact old.reads (fun alloc => (ParentFileMemory.writeFile k alloc file pos bytes).pages alloc) space kept

end ProvableZdr.Gate.Proof.QuietRest.IoStorage

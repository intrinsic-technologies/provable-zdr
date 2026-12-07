import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkBrk
import LinuxUserProofs.Process.CheckpointCall

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap.FileMap
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory LinuxUserProofs.VM

abbrev raw : RawArguments := ⟨0,BitVec.ofNat 64 Llama2c.ckptLen,1,2,3,0⟩
abbrev args := Mmap.Arguments.decode raw

/-- Descriptor 3 either fails lookup or denotes one ordinary file description. -/
inductive Lookup (k : KernelData) (table : FileTable) : Option (FileId × OpenFile) → Prop where
  | absent (missing : ∀ c : Context, (descriptorContext? k table 3).run c = pure (none,c)) :
      Lookup k table none
  | file {id ent f} (slot : table.descriptors.get? 3 = some ent)
      (opened : k.openFiles.openFiles.get? ent.openFileId = some f) (target : f.target = .file id) :
      Lookup k table (some (id,f))

/-- Resolve the same saved description against the same filesystem on either side. -/
def source (fs : FileSystem) : Option (FileId × OpenFile) → Except Stop Mmap.Source
  | none => .ok .badDescriptor
  | some (id,f) =>
    if f.hasFlag OpenFlags.O_PATH then .ok .badDescriptor else
    match fs.metadata.get? id with
    | none => .error (.gap "mmap file metadata is unknown")
    | some md =>
      match md.kind with
      | .device _ => .error (.gap "mmap of a device node, whose driver is outside the model")
      | .symbolicLink _ => .error (.gap "mmap of a symbolic link")
      | .directory => .ok (.file id md f)
      | .regular => match fs.contents.get? id with
        | some (.known _ _) => .ok (.file id md f)
        | _ => .error (.gap "mmap of a file whose contents are unknown")

theorem resolve {k table desc} (lookup : Lookup k table desc) (c : Context) :
    (Mmap.Source.resolve k table args).run c = (source k.fileSystem desc).map (fun s => (s,c)) := by
  unfold Mmap.Source.resolve
  rw [StateT.run_bind,show args.descriptor.toNat % 2^32 = 3 from rfl]
  cases lookup with
  | absent missing => rw [missing]; rfl
  | @file id ent f slot opened target =>
    rw [descriptorContext_run k table 3 ent f c slot opened]
    simp only [pure_bind,source,FileOperations.mmapRoute,target]
    cases path : f.hasFlag OpenFlags.O_PATH with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      cases stat : k.fileSystem.metadata.get? id with
      | none => rfl
      | some md =>
        dsimp only
        cases kind : md.kind <;> first | rfl | (cases known : k.fileSystem.contents.get? id with
          | none => rfl
          | some data => cases data <;> rfl)

theorem dispatch {k t table desc} (current : k.currentTask? = some t) (files : k.currentFileTable? = some table)
    (lookup : Lookup k table desc) (c : Context) (atK : c.kernel = k) :
    (Mmap.execute args).run c = (Mmap.executeFile args).run c := by
  subst k
  have ordinary : Mmap.supported args = false := rfl
  have grows : Mmap.growsDownSupported args = false := rfl
  have fixed : args.replaces = false := rfl
  have anon : args.hasFlag Mmap.Arguments.MAP_ANONYMOUS = false := rfl
  simp only [Mmap.execute,getCurrentTask,getFileTable,StateT.run_bind,StateT.run_get,StateT.run_pure,
    current,files,fixed,Bool.false_and,Bool.false_eq_true,anon,Bool.not_false,↓reduceIte,pure_bind,
    show args.descriptor.toNat % 2^32 = 3 from rfl]
  cases lookup with
  | absent missing => rw [missing]; simp only [ordinary,grows,Bool.not_false,↓reduceIte]; rfl
  | @file id ent f slot opened target =>
    rw [descriptorContext_run _ table 3 ent f c slot opened]
    simp only [pure_bind,FileOperations.mmapRoute,target,ordinary,grows,Bool.not_false,↓reduceIte]

/-- The source and the destination resolve descriptor 3 to the identical description, including its flags. -/
theorem sites {h s u tid t e id event log} (src : SourceFacts h s) (engine : EngineAt s tid)
    (before : StartupCall.Pending s tid t e)
    (net : Engine.step P s (.network id event) = .next u log) :
    ∃ table desc, s.external.currentFileTable? = some table ∧ u.external.currentFileTable? = some table ∧
      Lookup s.external table desc ∧ Lookup u.external table desc := by
  obtain ⟨stdin,atIn⟩ := src.extra.engineOccupied tid t engine.1 before.found (by simp [before.phase]) engine.2 0 (by simp)
  simp only [descriptorFile?,before.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at atIn
  obtain ⟨table,tableAt,_,_,_⟩ := atIn
  have view := network_view net
  have tables : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,before.current,before.found,tableAt]
  have tablesU : u.external.currentFileTable? = some table :=
    (congrArg (fun v : EngineSocketView => v.machine.external.currentFileTable?) view).trans tables
  cases slot : table.descriptors.get? 3 with
  | none => exact ⟨table,none,tables,tablesU,.absent (fun c => descriptorContext_run_none _ _ _ c slot),
      .absent (fun c => descriptorContext_run_none _ _ _ c slot)⟩
  | some ent =>
    have atFile := congrArg (fun v : EngineSocketView => v.file ent.openFileId) view
    change (u.external.openFiles.openFiles.get? ent.openFileId).map _ =
      (s.external.openFiles.openFiles.get? ent.openFileId).map _ at atFile
    cases opened : s.external.openFiles.openFiles.get? ent.openFileId with
    | none =>
      rw [opened,Option.map_none] at atFile
      have no := Option.map_eq_none_iff.mp atFile
      exact ⟨table,none,tables,tablesU,.absent (fun c => descriptorContext_run_dangling _ _ _ _ c slot opened),
        .absent (fun c => descriptorContext_run_dangling _ _ _ _ c slot no)⟩
    | some f =>
      have atFd : descriptorFile? s tid 3 = some f := by
        simpa only [descriptorFile?,before.found,tableAt,Option.bind_eq_bind,Option.bind_some,slot] using opened
      have classed := src.machine.childFds.engine tid 3 f engine.1 engine.2 atFd
      obtain ⟨file,kind⟩ : ∃ i, f.target = .file i := by
        rcases classed with (⟨h,_⟩ | ⟨h | h,_⟩) | ⟨_,h | h,_⟩ <;> first | contradiction | exact ⟨_,h⟩
      cases afterRow : u.external.openFiles.openFiles.get? ent.openFileId with
      | none => rw [afterRow,opened] at atFile; contradiction
      | some g =>
        obtain ⟨f',found,_,epoll | eq⟩ := (network_child_tables net).2.2.2.2.2 _ g afterRow
        · cases Option.some.inj (opened.symm.trans found)
          obtain ⟨_,_,_,bad⟩ := epoll
          rw [kind] at bad; contradiction
        · cases Option.some.inj (opened.symm.trans found)
          have targetG := eq.trans kind
          rw [afterRow,opened] at atFile
          let mask := fun (x : OpenFile) => match x.target.testEpoll with
            | .is _ => {x with target := .epoll {}} | .isNot | .unknown => x
          change some (mask g) = some (mask f) at atFile
          have geq : g = f := by simpa [mask,targetG,kind,OpenTarget.testEpoll] using atFile
          cases geq
          exact ⟨table,some (file,f),tables,tablesU,.file slot opened kind,.file slot afterRow kind⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap.FileMap

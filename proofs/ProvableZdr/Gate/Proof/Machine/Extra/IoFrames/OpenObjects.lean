import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenFileSystem
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveOpen
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseTables
import ProvableZdr.Gate.Proof.Machine.Extra.Network
import ProvableZdr.Gate.Proof.Machine.ProcessOpen

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

/-- An open preserves every existing description and pipe. Any new description
names either a filesystem inode or its driver. -/
private structure OpenObjects (k u : KernelData) : Prop where
  old : ∀ id f, k.openFiles.openFiles.get? id = some f → u.openFiles.openFiles.get? id = some f
  new_ : ∀ id f, u.openFiles.openFiles.get? id = some f → k.openFiles.openFiles.get? id = none →
    (∃ file, f.target = .file file) ∨ (∃ driver, f.target = .driver driver)
  pipes : u.pipes = k.pipes

private theorem OpenObjects.same {k u : KernelData} (rows : u.openFiles.openFiles = k.openFiles.openFiles := by rfl)
    (pipes : u.pipes = k.pipes := by rfl) : OpenObjects k u := by
  refine ⟨fun _ _ h => rows ▸ h,?_,pipes⟩
  intro id f hit absent
  rw [rows,absent] at hit
  contradiction

private theorem OpenObjects.trans {k m u} (a : OpenObjects k m) (b : OpenObjects m u) : OpenObjects k u := by
  refine ⟨fun id f h => b.old id f (a.old id f h),?_,b.pipes.trans a.pipes⟩
  intro id f hit absent
  cases prior : m.openFiles.openFiles.get? id with
  | none => exact b.new_ id f hit prior
  | some g =>
    cases Option.some.inj ((b.old id g prior).symm.trans hit)
    exact a.new_ id _ prior absent

private theorem OpenObjects.install (k : KernelData) (table fd) (f : OpenFile) (flag : Bool)
    (plain : (∃ ino, f.target = .file ino) ∨ (∃ d, f.target = .driver d)) :
    OpenObjects k (k.installOpenFile table fd f flag) := by
  refine ⟨?_,?_,rfl⟩
  · intro id old hit
    have ne : k.freshOpenFile ≠ id := by
      rintro rfl
      rw [VM.freshOpenFile_get?] at hit
      contradiction
    change (k.openFiles.openFiles.insert k.freshOpenFile f)[id]? = some old
    simpa [Std.TreeMap.getElem?_insert, ne] using hit
  · intro id after row absent
    change (k.openFiles.openFiles.insert k.freshOpenFile f)[id]? = some after at row
    rw [Std.TreeMap.getElem?_insert] at row
    split at row
    · cases row
      exact plain
    · rw [show k.openFiles.openFiles[id]? = none from absent] at row
      contradiction

private theorem openObjects_choice {k rs req} (choice : Open.Choice k rs req) :
    OpenObjects k (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting reserved _ _ file md _ _ target next opening =>
    obtain ⟨rfl,kind⟩ := Opens.opened_source opening
    have ordinary : (∃ id, target = .file id) ∨ (∃ driver, target = .driver driver) :=
      kind.elim (fun hit => .inl ⟨_,hit⟩) .inr
    simp only [Open.effect, Files.truncate_on_open_eq]
    split
    · have kept := Sub.HandlerWalks.Live.truncateFile_tables next file 0 rs.credentials
      exact (OpenObjects.same kept.2 kept.1).trans (OpenObjects.install _ _ _ _ _ ordinary)
    · exact OpenObjects.install _ _ _ _ _ ordinary
  | created reserved path copied parent name md lookup inode fresh =>
    let made := ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.create) k rs parent name md req inode).2
    exact (OpenObjects.same (k := k) (u := made) rfl rfl).trans (OpenObjects.install _ _ _ _ _ (.inl ⟨_,rfl⟩))
  | failed err why =>
    cases why <;> try exact OpenObjects.same
    next _ _ _ file _ _ _ _ _ st =>
      cases st
      · exact OpenObjects.same
      · have kept := Sub.HandlerWalks.Live.truncateFileContents_tables k file 0
        exact OpenObjects.same kept.2 kept.1

private theorem openObjects_dispatch {s : KernelState} {raw answers cpu r} (mi : MachineInv s)
    (run : Syscalls.execute s.external 2 raw answers cpu = .ok r) : OpenObjects s.external r.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw => growingStacks (Open.execute (.decode raw))) := rfl
  obtain ⟨v,last,space,post,body,_,sweep,result⟩ := Files.dispatch_return which run
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  cases sweep
  rw [result]
  apply KernelFrame.stack_retries_with (S := OpenObjects s.external) (Q := fun _ => OpenObjects s.external) OpenObjects.same _ _ body
  · intro c id start count rest stack prior failed boundary
    apply prior.trans
    unfold StackGrowth.grow
    split <;> exact OpenObjects.same
  · intro c u out prior ok
    obtain ⟨rs,choice,_,eq,_⟩ := Files.open_run_effect ok
    exact eq ▸ prior.trans (openObjects_choice choice)

theorem openSocketsDescriptions {s : KernelState} {raw answers cpu r} (mi : MachineInv s)
    (run : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    IoSockets raw s.external r.kernel ∧ IoDescriptions s.external r.kernel := by
  let k := s.external
  have frame := openObjects_dispatch mi run
  have sockets := (Files.open_dispatch_tables run).2.1
  have lookup (id) : r.kernel.socket? id = s.external.socket? id := by simp only [KernelData.socket?,sockets]
  refine ⟨⟨congrArg SocketTable.nextSocket sockets, fun id _ => lookup id, fun id => congrArg Option.isSome (lookup id),?_,?_⟩,
    ⟨fun id f hit => ⟨f,frame.old id f hit,rfl,.inl rfl⟩,?_,?_⟩⟩
  · intro id sock hit
    exact ⟨sock,(lookup id) ▸ hit,fun _ _ h => h⟩
  · intro w valid
    obtain ⟨v,rfl⟩ := wait_vsock mi.sockets valid
    apply vsock_valid_of_endpoints v _ valid
    intro id mem
    rw [sockets]
    unfold SocketTable.waitSocket?
    cases before : s.external.openFiles.openFiles.get? id with
    | some f => rw [frame.old id f before]
    | none =>
      cases after : r.kernel.openFiles.openFiles.get? id with
      | none => rfl
      | some f =>
        rcases frame.new_ id f after before with ⟨ino,kind⟩ | ⟨drv,kind⟩ <;>
          simp [kind,guard,bind,Option.bind] <;> split <;> rfl
  · intro id f hit absent
    rcases frame.new_ id f hit absent with ⟨ino,kind⟩ | ⟨drv,kind⟩ <;> simp [kind]
  · intro p present
    simpa only [KernelData.pipe?,frame.pipes] using present

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames

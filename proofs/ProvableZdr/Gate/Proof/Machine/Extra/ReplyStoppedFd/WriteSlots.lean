import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteRegular
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadMarker
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files

inductive ScalarWriteTarget {k : KernelData} {tab} (d : DescriptorContext k tab) : Prop where
  | nsm (node) (target : d.openFile.target = .driver (.nsm node))
  | pipe (id p) (target : d.openFile.target = .pipe id) (live : k.pipe? id = some p)
  | socket (id sock st) (target : d.openFile.target = .socket id)
      (live : k.socket? id = some sock) (protocol : sock.protocolState = .vsock st)
  | file (id md size pages) (target : d.openFile.target = .file id)
      (present : k.fileSystem.metadata.get? id = some md) (kind : md.kind = .regular)
      (ordinary : reachesDevtmpfsFile md = false) (tmpfs : md.fileSystemType = some .tmpfs)
      (seals : ∀ sz pos n, sealRefuses md.seals sz pos n = false)
      (contents : k.fileSystem.contents.get? id = some (.known size pages))

theorem writeTarget_of_slots {h s w k tab} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (growth : KernelFrame.Grows s.external k) (current : s.external.current = some pid1)
    (d : DescriptorContext k tab) (found : k.currentFileTable? = some tab) : ScalarWriteTarget d := by
  have keep := CopyGrowth.kernel_after_growth growth
  have atFile : s.external.openFiles.openFiles.get? d.entry.openFileId = some d.openFile := by
    have h := d.openFilePresent
    have fields := congrArg KernelData.openFiles keep
    change k.openFiles = s.external.openFiles at fields
    rwa [fields] at h
  have atTab : s.external.currentFileTable? = some tab := by rwa [keep] at found
  have held : descriptorFile? s pid1 d.descriptor = some d.openFile := by
    rw [← kernelDescriptorFile?_eq]
    unfold KernelData.currentFileTable? KernelData.currentTask? at atTab
    rw [current] at atTab
    obtain ⟨task,row,table⟩ := Option.bind_eq_some_iff.mp atTab
    simp only [kernelDescriptorFile?,Option.bind_eq_some_iff]
    exact ⟨task,row,tab,table,d.entry,d.descriptorPresent,atFile⟩
  obtain ⟨zero,one,two,three,four,five,six,seven,above⟩ := src.machine.fds.1
  have bounded : d.descriptor < 8 := by
    by_cases tooBig : 8 ≤ d.descriptor
    · rw [above _ tooBig] at held; contradiction
    · exact Nat.lt_of_not_ge tooBig
  have pipe (p) (kind : d.openFile.target = .pipe p) : ScalarWriteTarget d := by
    have live := src.extra.stop.files _ _ atFile
    rw [kind] at live
    obtain ⟨v,got⟩ := Option.isSome_iff_exists.mp live
    exact .pipe p v kind (by rw [keep]; exact got)
  have atPipe {i} (slot : Pid1PipeSlot s i) (eq : d.descriptor = i) : ScalarWriteTarget d := by
    obtain ⟨p,tgt⟩ := KernelFrame.slot_target slot (eq ▸ held)
    exact pipe p tgt
  have small (i : Nat) (lt : i < 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases small d.descriptor bounded with eq | eq | eq | eq | eq | eq | eq | eq
  · rcases KernelFrame.slot_target zero (eq ▸ held) with file | nsm
    · obtain ⟨md,sz,ps,contents⟩ := markerReadFile inv
      exact .file 6 _ sz ps file (by rw [keep]; exact md) rfl (by decide +kernel) rfl (by intro sz pos n; cases n <;> rfl) (by rw [keep]; exact contents)
    · exact .nsm 2 nsm
  · obtain ⟨id,kind⟩ := KernelFrame.slot_target one (eq ▸ held)
    have live := src.extra.stop.files _ _ atFile
    rw [kind] at live
    obtain ⟨sock,got⟩ := Option.isSome_iff_exists.mp live
    obtain ⟨st,vsock⟩ := src.machine.sockets _ _ got
    exact .socket id sock st kind (by rw [keep]; exact got) vsock
  · rcases KernelFrame.slot_target two (eq ▸ held) with file | ⟨p,tgt⟩
    · obtain ⟨md,n,ps,stored,valid,contents⟩ := modelWriteInode inv src atFile file
      have ordinary : reachesDevtmpfsFile md = false := by rw [reachesDevtmpfsFile,valid.tmpfs]; rfl
      exact .file 7 md n ps file (by rw [keep]; exact stored) valid.regular ordinary valid.tmpfs (by intro sz pos n; rw [valid.seals]; cases n <;> rfl)
        (by rw [keep]; exact contents)
    · exact pipe p tgt
  · exact atPipe three eq
  · exact atPipe four eq
  · exact atPipe five eq
  · exact atPipe six eq
  · exact atPipe seven eq

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases

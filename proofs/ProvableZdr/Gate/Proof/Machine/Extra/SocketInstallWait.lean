import ProvableZdr.Gate.Proof.Machine.Extra.ReturnStep
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseTables
import ProvableZdr.Gate.Proof.Machine.Extra.Network

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The two allocations made by the socket syscall after reserving its descriptor. -/
abbrev socketInstall (k : KernelData) (sock : LinuxUser.Socket) (table : FileTableId)
    (fd : DescriptorNumber) (status : BitVec 32) (flag : Bool) :=
  let mid := {k with sockets := (k.sockets.allocate sock).2}
  mid.installOpenFile table fd {target := .socket k.sockets.nextSocket,offset := 0,status} flag

private theorem oldFile {k : KernelData} {key f} (row : k.openFiles.openFiles.get? key = some f)
    (sock table fd status flag) :
    (socketInstall k sock table fd status flag).openFiles.openFiles.get? key = some f := by
  let mid := {k with sockets := (k.sockets.allocate sock).2}
  have fresh : mid.freshOpenFile ≠ key := by
    intro eq
    have missing := VM.freshOpenFile_get? mid
    rw [eq] at missing
    cases missing.symm.trans row
  change (k.openFiles.openFiles.insert mid.freshOpenFile _)[key]? = some f
  simpa [Std.TreeMap.getElem?_insert,fresh] using row

private theorem waitSocket {k : KernelData} (files : usableFiles k) (bound : SocketIdsBelowNext k)
    {key f} (row : k.openFiles.openFiles.get? key = some f) (sock table fd status flag) :
    let u := socketInstall k sock table fd status flag
    u.sockets.waitSocket? u.openFiles key = k.sockets.waitSocket? k.openFiles key := by
  let u := socketInstall k sock table fd status flag
  change u.sockets.waitSocket? u.openFiles key = _
  have kept := oldFile row sock table fd status flag
  change u.openFiles.openFiles.get? key = some f at kept
  unfold SocketTable.waitSocket?
  rw [kept,row]
  simp only [Option.bind_eq_bind,Option.bind_some]
  by_cases path : (!f.hasFlag Files.OpenFlags.O_PATH) = true
  · simp only [path,guard,ite_true,pure,Option.bind_some]
    cases tag : f.target <;> try rfl
    rename_i id
    have live := files key f row
    rw [tag] at live
    obtain ⟨old,lookup⟩ := Option.isSome_iff_exists.mp live
    have below := bound id old lookup
    change (k.sockets.sockets.insert k.sockets.nextSocket sock)[id]? = k.sockets.sockets[id]?
    simp [Std.TreeMap.getElem?_insert,Nat.ne_of_gt below]
  · simp [guard,path,failure,Alternative.failure]

/-- Allocating a fresh VSOCK endpoint preserves every blocked or exiting task's
retained file and socket protocol checks, and adds no failed connection. -/
theorem stop_of_socket_install {h s} (stop : KernelStop h s) (only : OnlyVsockSockets s.external)
    (sock : LinuxUser.Socket) (table fd status flag)
    (freshState : sock.protocolState = .vsock .unconnected)
    (files : usableFiles (socketInstall s.external sock table fd status flag))
    (owners : SocketOwnership (socketInstall s.external sock table fd status flag) ∧
      SocketIdsBelowNext (socketInstall s.external sock table fd status flag)) :
    KernelStop h (withReturnFiles s (socketInstall s.external sock table fd status flag)) := by
  let k := s.external
  let final := socketInstall k sock table fd status flag
  let u := withReturnFiles s final
  change KernelStop h u
  have endpoint {id t w} (row : k.task? id = some t) (held : t.heldWait = some w)
      (key : OpenFileId) (mem : key ∈ w.references) :
      u.external.sockets.waitSocket? u.external.openFiles key = k.sockets.waitSocket? k.openFiles key := by
    obtain ⟨opened,seen,_⟩ := stop.held id t w row held key mem
    exact waitSocket stop.files stop.ownership.2 seen sock table fd status flag
  refine ⟨stop.debug,stop.issue,files,⟨?_,?_⟩,?_,?_,stop.signals,stop.exitWork,owners⟩
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ member
    have row : k.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have ok := List.all_eq_true.mp stop.sockets.1 (id,t) member
    cases held : t.heldWait with
    | none => simp [held]
    | some w =>
      cases w <;> simp only [held] at ok ⊢ <;> try rfl
      case socket sw =>
        obtain ⟨v,rfl⟩ := wait_vsock only ok
        exact vsock_valid_of_endpoints (k := k) (u := u.external) v (endpoint row held) ok
  · intro id current row
    change (k.sockets.sockets.insert k.sockets.nextSocket sock)[id]? = some current at row
    by_cases eq : k.sockets.nextSocket = id
    · subst id
      simp only [Std.TreeMap.getElem?_insert_self,Option.some.injEq] at row
      subst current
      simp [Socket.vsockState?,freshState]
    · exact stop.sockets.2 _ _ (by simpa [KernelData.socket?,SocketTable.socket?,Std.TreeMap.getElem?_insert,eq] using row)
  · intro id t w row held key mem
    obtain ⟨f,seen,flags⟩ := stop.held id t w row held key mem
    exact ⟨f,oldFile seen sock table fd status flag,flags⟩
  · intro id t e w row blocked scope
    obtain ⟨args,_,child,parent⟩ := stop.blocked id t e w row blocked scope
    exact ⟨waitArgs_of_space (s := s) rfl rfl args,trivial,child,parent⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop

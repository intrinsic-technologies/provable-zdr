import ProvableZdr.Gate.Proof.Machine.Extra.TransferRelease
import LinuxUser.Socket.Valid

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Allocating a VSOCK installs its only owning description at the previous
socket counter. Every pre-existing description names a smaller socket. -/
theorem socket_install_ownership {k : KernelData} (usable : usableFiles k)
    (own : SocketOwnership k) (bound : SocketIdsBelowNext k) (sock : Socket)
    (table : FileTableId) (descriptor : DescriptorNumber) (opened : OpenFile) (cloexec : Bool)
    (kind : opened.target = .socket k.sockets.nextSocket) :
    let mid := {k with sockets := (k.sockets.allocate sock).2}
    let after := mid.installOpenFile table descriptor opened cloexec
    SocketOwnership after ∧ SocketIdsBelowNext after := by
  let mid := {k with sockets := (k.sockets.allocate sock).2}
  let after := mid.installOpenFile table descriptor opened cloexec
  change SocketOwnership after ∧ SocketIdsBelowNext after
  have rows (id f) (hit : after.openFiles.openFiles.get? id = some f) :
      (id = mid.freshOpenFile ∧ f = opened) ∨ k.openFiles.openFiles.get? id = some f := by
    change (k.openFiles.openFiles.insert mid.freshOpenFile opened)[id]? = some f at hit
    by_cases newId : mid.freshOpenFile = id
    · subst id
      exact .inl ⟨rfl,(Option.some.inj (by simpa using hit : some opened = some f)).symm⟩
    · exact .inr (by simpa [Std.TreeMap.getElem?_insert,newId] using hit)
  have oldBound {id f sid} (row : k.openFiles.openFiles.get? id = some f) (tgt : f.target = .socket sid) :
      sid < k.sockets.nextSocket := by
    have live := usable id f row
    rw [tgt] at live
    obtain ⟨old,prior⟩ := Option.isSome_iff_exists.mp live
    exact bound sid old prior
  constructor
  · intro sid _ i j x y _ a b xt yt
    rcases rows i x a with ⟨rfl,rfl⟩ | oldX <;> rcases rows j y b with ⟨rfl,rfl⟩ | oldY
    · rfl
    · cases OpenTarget.socket.inj (kind.symm.trans xt)
      exact (Nat.lt_irrefl _ (oldBound oldY yt)).elim
    · cases OpenTarget.socket.inj (kind.symm.trans yt)
      exact (Nat.lt_irrefl _ (oldBound oldX xt)).elim
    · have live := usable i x oldX
      rw [xt] at live
      obtain ⟨previous,prior⟩ := Option.isSome_iff_exists.mp live
      exact own sid previous i j x y prior oldX oldY xt yt
  · intro sid found hit
    change (k.sockets.sockets.insert k.sockets.nextSocket sock)[sid]? = some found at hit
    change sid < k.sockets.nextSocket + 1
    by_cases eq : k.sockets.nextSocket = sid
    · subst sid
      exact Nat.lt_succ_self _
    · have prior : k.socket? sid = some found := by
        change k.sockets.sockets[sid]? = some found
        simpa [Std.TreeMap.getElem?_insert,eq] using hit
      exact Nat.lt_succ_of_lt (bound sid found prior)

end ProvableZdr.Gate.Proof.Extra.KernelStop

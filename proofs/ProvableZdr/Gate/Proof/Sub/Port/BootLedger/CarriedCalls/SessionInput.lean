import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CarriedStorage
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Decisions
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SessionFd
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.Common
import ProvableZdr.Gate.Contracts.Reply.ObserveShape
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Rows

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine

/-- A scalar read in this group is at the heartbeat wrapper. Its slot has a live port-9000 socket. -/
private theorem readPeer {ctx mode h s} (chains : callers h ∈ socketChains)
    (row : wrapperRow (callers h) mode h s ctx) (site : (ctx.RIP.toNat, 0) ∈ Coverage.syscallRows) :
    LivePeerFd s (reg ctx .rbx) 9000 := by
  simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  simp only [socketChains, List.mem_cons, List.mem_nil_iff, or_false] at chains
  rcases chains with cc | cc | cc | cc | cc | cc | cc <;> rw [cc] at row
  all_goals simp only [wrapperRow] at row
  all_goals first
    | (obtain ⟨_, lo, hi, _⟩ := row; omega)
    | (obtain ⟨lo, hi, _⟩ := row; omega)
    | (obtain ⟨lo, hi, _, pre, _⟩ := row
       obtain ⟨_,_,_,_,id,stage,fd,weak,live⟩ := pre (by omega)
       exact live)

private theorem openFromCall (e : Edge) (c : Call) :
    e.callFile c = (callFileId e c).bind e.before.external.openFiles.openFiles.get? := by
  cases dec : e.decision <;> simp [Edge.callFile, callFileId, dec, descriptorId, descriptorFile?, Option.bind_assoc] <;> rfl

/-- All boot socket files are installed, and PID 1 can hold a socket only at fd 1.
This identifies the actual file resolved on a retry as well as on an initial reply. -/
theorem Carried.noSessionInput {h s w d u es task entry} (k : Carried h s w d u es task entry)
    (chains : callers h ∈ socketChains) : (Contracts.Reply.rxc installed ⟨s,d,u,es⟩).getD .empty = .empty := by
  apply Contracts.Reply.rxc_empty_of
  intro c call who zero f file peer
  exfalso
  have saved := saved_rows (entry := entry) k.st chains k.found
  have atSite := (K2d.saved_site k.parts.machine k.found k.carries).1
  have heartbeat : LivePeerFd s (reg (Pid1Prov.savedIssueContext entry) .rbx) 9000 := by
    cases carried_turn k with
    | stutter => cases call
    | network => cases call
    | reply p cur pending same eq phase =>
      simp only [Edge.call,cur,pending,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
        Option.some.injEq,eq] at call
      subst c
      apply readPeer chains (saved.1 phase)
      simpa only [← zero] using atSite
    | resume wait phase off =>
      simp only [Edge.call,k.found,phase,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at call
      subst c
      apply readPeer chains (saved.2 wait phase)
      simpa only [← zero] using atSite
  have target : ∃ sid, f.target = .socket sid := by
    rw [vsock_peer_eq] at peer
    cases t : f.target <;> simp [KernelData.socketForTarget?,t,bind,Option.bind] at peer ⊢
  obtain ⟨sid,target⟩ := target
  rw [openFromCall] at file
  obtain ⟨ofd,_,atFile⟩ := Option.bind_eq_some_iff.mp file
  obtain ⟨slot,atSlot⟩ := k.socketStorage.2 ofd f sid atFile target
  have opened : descriptorFile? s pid1 slot = some f := by
    rw [descriptor_lookup, show descriptorId s pid1 slot = some ofd from atSlot]
    exact atFile
  obtain ⟨g,id,other,kind,prior⟩ := heartbeat
  have «slots» := (socketSlotOne k.parts.machine.fds.1 opened target).trans (socketSlotOne k.parts.machine.fds.1 other kind).symm
  rw [«slots»] at opened
  cases Option.some.inj (other.symm.trans opened)
  rw [prior] at peer
  cases peer

/-- A boot marker read resolves only an inode, and marker wrappers cannot carry a blocked wait. -/
theorem Carried.markerNoSessionInput {h s w d u es task entry mode} (k : Carried h s w d u es task entry)
    (chain : callers h ∈ markerChains) (row : bootRow h s mode (Pid1Prov.savedIssueContext entry))
    (site : K2a.MarkerSite (callers h) (Pid1Prov.savedIssueContext entry).RIP.toNat
      (Engine.syscallNumber entry.context).toNat) : (Contracts.Reply.rxc installed ⟨s,d,u,es⟩).getD .empty = .empty := by
  apply Contracts.Reply.rxc_empty_of
  intro c seen who nr f file peer
  exfalso
  cases carried_turn k with
  | stutter => cases seen
  | network => cases seen
  | resume wait phase off => cases K2a.row_settled chain ((k.st.rows.2 task k.found).2.2.1 entry wait phase)
  | reply call cur pending same saved phase =>
    simp only [Edge.call,cur,pending,saved,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at seen
    subst c
    have num : (Engine.syscallNumber entry.context).toNat = 0 := nr
    have early : callers h ≠ K2a.nsmChain := by
      intro eq
      rw [eq,num] at site
      simp [K2a.MarkerSite,K2a.nsmChain] at site
    have atFd : descriptorFile? s pid1 _ = some f := file
    have target := K2a.row_marker chain row early _ f atFd
    change installed.vsock.peer s f = some (3,5000) at peer
    rw [vsock_peer_eq,target] at peer
    cases peer

end ProvableZdr.Gate.Proof.Boot

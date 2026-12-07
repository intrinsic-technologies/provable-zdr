import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootTransferStorage
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallWrite

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls CallSetup Boot Boot.K2d Contracts.Wire

theorem writeReplyFields {h s w a u es} (ref : KernelData.PendingSyscall s.external pid1)
    (k : Carried h s w (.reply a) u es ref.task ref.entry)
    (chain : callers h = [0x40057f,0x400ab7,0x40000a])
    (pend : s.external.pendingSyscall? pid1 = some ref) : TransferFields h ⟨s,.reply a,u,es⟩ := by
  obtain ⟨cur,row,ph⟩ := pendingSyscall_lookup ref
  obtain ⟨_,num,_,fd,_,buf,len,id,_,socket,peer,_⟩ := write_setup k chain ph
  obtain ⟨opened,slot,target⟩ := sockFd_target socket
  obtain ⟨table,desc,atTable,atFd,file⟩ := descriptorFile_parts row slot
  have selected : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,cur,row,atTable]
  have layout := k.inv.endpoint.refined.machine.images
  obtain ⟨_,_,_,sp,_,vm,_⟩ := layout.source
  have space : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,cur,row,layout.taskSpace _ row,vm]
  have port : ∀ sock remote q, s.external.socket? id = some sock →
      sock.protocolState = .vsock (.connected remote q) → remote.port = 9000 := by
    intro sock remote q found conn
    have addr := peer.1 opened slot (remote.cid.toNat,remote.port.toNat) (by
      rw [vsock_peer_eq]; simp [target,KernelData.socketForTarget?,found,LinuxUser.Socket.vsockState?,conn])
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj addr).2
  let mi := k.parts.machine
  obtain ⟨r,ran,done_⟩ := K2c.reply_run mi ref cur pend k.step
  apply transferReply k.inv mi ref pend (by rw [num]; decide) ran done_
  rw [num] at ran
  have raw := heartbeat_write cur row ph mi.pid1.pid1Process mi.pid1.pid1Quiet mi.defaultActions
    mi.pid1.noKvm mi.sockets selected (fd ▸ atFd) file target space (heartbeat_buffer layout vm).1
    (fun rest => heartbeat_gather layout vm rfl space rest (some []) (Engine.cpuInfo P))
    buf len port ran
  cases raw with
  | quiet _ _ _ _ _ kernel _ | blocked _ _ kernel _ | sent _ _ _ _ _ _ _ _ kernel _ =>
    rw [kernel]; exact .same

theorem writeResumeFields {h s w a u es t entry wait}
    (k : Carried h s w (.resume pid1 a) u es t entry)
    (chain : callers h = [0x40057f,0x400ab7,0x40000a])
    (ph : t.phase = .blocked entry wait) : TransferFields h ⟨s,.resume pid1 a,u,es⟩ := by
  obtain ⟨it,rfl,slot,buf,len,start⟩ := k.heartbeat_send_wait chain ph heartbeat_write_issued heartbeat_write_reblocked
  have wr := (saved_rows k.st (by simp [chain,socketChains]) k.found).2 _ ph
  rw [chain] at wr
  obtain ⟨lo,hi,pre,_⟩ := wr
  have site := (saved_site k.parts.machine k.found k.carries).1
  have pc : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x40016e := by
    simp only [Coverage.syscallRows,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at site
    omega
  obtain ⟨_,_,_,_,id,_,socket,peer,_⟩ := pre (by omega)
  obtain ⟨file,opened,target⟩ := sockFd_target socket
  obtain ⟨tab,desc,tableAt,fdAt,fileAt⟩ := descriptorFile_parts k.found opened
  have sameFile : desc.openFileId = it.file := by
    simpa only [descriptorId,k.found,tableAt,fdAt,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq] using slot
  rw [sameFile] at fileAt
  have held : DescriptorRetains s.external it.file := ⟨_,tab,_,desc,tableAt,fdAt,sameFile⟩
  have present := k.parts.stop.files _ _ fileAt
  rw [target] at present
  obtain ⟨sock,found⟩ := Option.isSome_iff_exists.mp present
  have port : ∀ remote q, sock.protocolState = .vsock (.connected remote q) → remote.port = 9000 := by
    intro remote q conn
    have addr := peer.1 file opened (remote.cid.toNat,remote.port.toNat) (by
      rw [vsock_peer_eq]; simp [target,KernelData.socketForTarget?,found,LinuxUser.Socket.vsockState?,conn])
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj addr).2
  obtain ⟨_,facts⟩ := k.parts.machine.procs
  obtain ⟨r,run,_⟩ := Contracts.Attempt.resume_step_run k.step
  have ext : u.external = r.kernel := congrArg (·.external) (accepted_resume_state run k.step).1
  have raw := heartbeat_write_retry k.parts.machine k.inv.endpoint.refined.machine.images k.found ph
    (Procs.blocked_off_current facts.tasks k.found ph) fileAt target found held buf len start port run
  have space := k.inv.endpoint.refined.machine.images.taskSpace t k.found
  cases raw with
  | quiet _ _ kernel _ | blocked kernel _ | sent _ _ _ _ _ _ _ kernel _ =>
    apply transferResume k.inv
    · rw [ext,kernel]; exact .same
    · intro t' hit
      rw [ext,kernel] at hit
      simp only [parkedWriter,task?_setTask,ite_true,Option.some.injEq] at hit
      cases hit; exact space

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn

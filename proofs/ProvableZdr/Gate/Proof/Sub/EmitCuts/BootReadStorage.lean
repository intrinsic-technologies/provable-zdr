import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootTransferStorage
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallRead

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls CallSetup Boot Contracts.Wire

private theorem readBuffer {h s w d u es t entry mode} (k : Carried h s w d u es t entry)
    (row : wrapperRow [0x4005ab,0x400ab7,0x40000a] mode h s (Pid1Prov.savedIssueContext entry)) :
    let raw := Engine.syscallArguments entry.context
    raw.arg3 = 1 ∧ Pid1BssAddress raw.arg2.toNat ∧
      ∀ i < raw.arg3.toNat, Pid1BssAddress (raw.arg2.toNat + i) := by
  obtain ⟨lo, hi, r14, pre, _⟩ := row
  obtain ⟨site, args, _, ret⟩ := K2d.saved_site k.parts.machine k.found k.carries
  have pc : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000ce := by
    simp only [Coverage.syscallRows,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at site
    omega
  obtain ⟨_, buf, len, _⟩ := pre (by omega)
  have count : (Engine.syscallArguments entry.context).arg3 = 1 := by
    rw [args]; exact BitVec.eq_of_toNat_eq len
  have address : (Engine.syscallArguments entry.context).arg2.toNat = Boot.reg (entry.complete 1) .rsp + 15 := by
    rw [args]
    change Boot.reg (Pid1Prov.savedIssueContext entry) .rsi = _
    rw [buf,r14]
    simp only [Boot.reg,Kept.complete_regs entry 1 .rsp (by decide)]
  have inside := K2d.rsp_bss k.parts.frames.2.1 k.found k.carries 1 (by rw [ret,pc])
  refine ⟨count,address ▸ inside,?_⟩
  intro i bound
  rw [count] at bound
  change i < 1 at bound
  have : i = 0 := by omega
  simpa only [this,Nat.add_zero,address] using inside

/-- The initial read uses the validated one-byte BSS range, so the native
read cannot grow the stack and the driver sweep leaves its memory intact. -/
theorem readReplyFields {h s w a u es} (ref : KernelData.PendingSyscall s.external pid1)
    (k : Carried h s w (.reply a) u es ref.task ref.entry)
    (chain : callers h = [0x4005ab,0x400ab7,0x40000a])
    (pend : s.external.pendingSyscall? pid1 = some ref) : TransferFields h ⟨s,.reply a,u,es⟩ := by
  obtain ⟨cur,row,ph⟩ := pendingSyscall_lookup ref
  obtain ⟨_,num,_,fd,_,_,_,_,_,id,_,sock,peer,_⟩ := K2d.read_setup k chain ph
  obtain ⟨conn,_,_,_,_⟩ := K2d.live_connected cur row sock peer (read_live k chain ph)
  let raw := Engine.syscallArguments ref.entry.context
  have wr := (saved_rows k.st (by simp [chain,socketChains]) k.found).1 ph
  rw [chain] at wr
  obtain ⟨_,_,span⟩ := readBuffer k wr
  obtain ⟨r,ran,finish⟩ := K2c.reply_run k.parts.machine ref cur pend k.step
  apply transferReply k.inv k.parts.machine ref pend (by rw [num]; decide) ran finish
  rw [num] at ran
  obtain ⟨last,body,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := fun a => growingStacks (Syscalls.Files.Read.execute (.decode a))) rfl ran
  have ready := Receive.BssSpaceReady.of_inv k.inv cur
  have sr : ConnectedReadFd s.external (raw.arg1.setWidth 32).toNat := fd ▸ conn
  obtain ⟨mid,native,eq⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
    ProvableZdr.Gate.Proof.ReadParts.growingStacks_no_grew) (fun st err =>
      (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel ProvableZdr.Gate.Proof.ReadParts.read_execute_bss_no_grewStack)
        sr ready span err) body
  obtain ⟨rel,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
    ProvableZdr.Gate.Proof.ReadParts.read_execute_bssRel) sr ready span native
  have same : last.kernel = mid.kernel := by rw [eq]
  rw [release (same ▸ Contracts.Attempt.noKvm_of_tables k.inv.endpoint.noKvm rel.bss.openFiles rel.bss.kvm),same]
  exact .of_read rel

theorem readResumeFields {h s w a u es t entry wait} (k : Carried h s w (.resume pid1 a) u es t entry)
    (chain : callers h = [0x4005ab,0x400ab7,0x40000a])
    (ph : t.phase = .blocked entry wait) : TransferFields h ⟨s,.resume pid1 a,u,es⟩ := by
  obtain ⟨file,flags,rfl,_⟩ := k.heartbeat_receive_wait chain ph K2d.heartbeat_read_issued K2d.heartbeat_read_reblocked
  let raw := Engine.syscallArguments entry.context
  let it := Syscalls.Socket.Stream.scalar file flags raw.arg2 1
  let args := Syscalls.Files.Read.Arguments.decode raw
  have wr := (saved_rows k.st (by simp [chain,socketChains]) k.found).2 _ ph
  rw [chain] at wr
  obtain ⟨len,inside,span⟩ := readBuffer k wr
  have shape : it = Syscalls.Socket.Stream.scalar file flags args.buffer (min args.count.toNat Syscalls.Files.maxRwCount) := by
    change it = Syscalls.Socket.Stream.scalar file flags raw.arg2 (min (Engine.syscallArguments entry.context).arg3.toNat _)
    rw [len]; rfl
  obtain ⟨_,opened,id,sock,peer,q,fileAt,target,atSock,protocol,_⟩ := k.parts.stop.transfer_socket_source false k.found ph
  have conn : Connected ⟨resumeKernel s.external t entry,a,[],some [],Engine.cpuInfo P⟩ it id sock peer q :=
    ⟨⟨opened,fileAt,target⟩,atSock,protocol⟩
  have retained : DescriptorRetains s.external it.file := k.parts.machine.fds.blockedSession k.found (.inl ph)
  obtain ⟨_,facts⟩ := k.parts.machine.procs
  obtain ⟨rel,_⟩ := ReadParts.read_resume_bss_rel_of_connected k.inv k.found ph
    (Procs.blocked_off_current facts.tasks k.found ph) k.inv.endpoint.refined.lifetime.domain
    conn retained shape inside span k.step
  apply transferResume k.inv (.of_read rel)
  intro target hit
  obtain ⟨after,found,home,_⟩ := rel.bss.pid1Meta t k.found
  cases Option.some.inj (found.symm.trans hit)
  exact home.trans (k.inv.endpoint.refined.machine.images.taskSpace t k.found)

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn

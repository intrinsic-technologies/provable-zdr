import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootTransferStorage
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallConnect

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls CallSetup Boot

private theorem connectMemory {s : KernelState} {a r} (mi : MachineInv s)
    (ref : KernelData.PendingSyscall s.external pid1) {port}
    (len : (ref.entry.context.get .rdx).toNat = 16)
    (addr : SockaddrPart s (ref.entry.context.get .rsi).toNat port 16)
    (ran : Syscalls.execute s.external 42 (Engine.syscallArguments ref.entry.context) a (Engine.cpuInfo P) = .ok r) :
    TransferMemory s.external r.kernel := by
  obtain ⟨cur,row,ph⟩ := pendingSyscall_lookup ref
  obtain ⟨sp,vm⟩ := K2c.sockaddr_space row addr
  let args := Socket.Connect.Arguments.decode (Engine.syscallArguments ref.entry.context)
  let ctx : Context := ⟨s.external,a,[],none,Engine.cpuInfo P⟩
  have size : args.length = 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [args,Socket.Connect.Arguments.decode,Engine.syscallArguments,BitVec.toNat_setWidth,len]
    rfl
  obtain ⟨last,body,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl ran
  have end_ := K2c.connect_exec_end (ctx := {ctx with failedGrowths := some []}) (args := args)
    cur row ph (mi.pid1.pid1Quiet.not_pending row) vm size (K2c.sockaddr_mapped row vm addr) mi.sockets rfl
  obtain ⟨mid,native,eq⟩ := K2c.growing_first body end_.1
  have final := end_.2 _ _ native
  have preserved : VM.NoKvm mid.kernel ∧ TransferMemory s.external mid.kernel := by
    generalize ho : r.outcome = o at final
    cases final with
    | early _ _ same _ =>
      rw [same]; exact ⟨mi.pid1.noKvm,.same⟩
    | vsock _ _ _ _ _ _ _ _ origin _ how =>
      cases how with
      | returns _ _ _ _ same _ _ | waits _ same _ _ | sent _ _ _ same _ =>
        rw [same,origin]; exact ⟨⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩,.same⟩
  have same : last.kernel = mid.kernel := by rw [eq]
  exact (release (same ▸ preserved.1)).trans same ▸ preserved.2

theorem connectReplyFields {h s w a u es} (ref : KernelData.PendingSyscall s.external pid1)
    (k : Carried h s w (.reply a) u es ref.task ref.entry)
    (chain : callers h = [0x400542,0x400aa7,0x40000a] ∨ callers h = [0x400542,0x400ac9,0x40000a])
    (num : Engine.syscallNumber ref.entry.context = 42)
    (pend : s.external.pendingSyscall? pid1 = some ref) : TransferFields h ⟨s,.reply a,u,es⟩ := by
  obtain ⟨cur,row,ph⟩ := pendingSyscall_lookup ref
  obtain ⟨cm,id,v,cmOk,cc,atRow,pc,_⟩ := connect_setup k chain ref cur pend rfl rfl ph
  obtain ⟨_,_,_,_,_,_,pre,_⟩ := atRow
  obtain ⟨_,address,size,_⟩ := pre (by omega)
  obtain ⟨r,ran,done_⟩ := K2c.reply_run k.parts.machine ref cur pend k.step
  apply transferReply k.inv k.parts.machine ref pend (by rw [num]; decide) ran done_
  exact connectMemory k.parts.machine ref (size (by omega)) (address rfl) (num ▸ ran)

theorem connectResumeFields {h s w a u es t entry wait}
    (k : Carried h s w (.resume pid1 a) u es t entry)
    (chain : callers h = [0x400542,0x400aa7,0x40000a] ∨ callers h = [0x400542,0x400ac9,0x40000a])
    (ph : t.phase = .blocked entry wait) : TransferFields h ⟨s,.resume pid1 a,u,es⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := resume_setup k chain ph
  obtain ⟨_,end_⟩ := K2c.connect_resume_end k.parts.stop k.parts.machine k.found ph (resume_held k ph) k.step
  have home := k.inv.endpoint.refined.machine.images.taskSpace t k.found
  apply transferResume k.inv
  · rcases K2c.stepEnd_cases end_ with eq | ⟨_,_,_,_,_,eq⟩ <;> rw [eq] <;> exact .same
  · intro task found
    rcases (K2c.stepEnd_view k.found end_).2.2.2 with ⟨row,_⟩ | ⟨_,_,row,_,_⟩ <;>
      cases Option.some.inj (row.symm.trans found) <;> exact home

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn

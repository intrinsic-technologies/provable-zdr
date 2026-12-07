import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.AttestControl
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.IoctlMemory
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePipeStorage
import ProvableZdr.Gate.Proof.Sub.Port.AttestCutsGate
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Session

/-! # Successor machine control at both attestation returns -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire
open Sub.HandlerWalks

private theorem resumed_control {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    {k : KernelData} {v : BitVec 64} (q : KernelData.PendingSyscall k pid1)
    (tasks : k.tasks = s.external.tasks) (memory : CopyMemory s.external k)
    (same : u = Engine.resumeSyscall {s with external := k} q (Engine.returnFromSyscall q.entry v)) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  subst u
  let u := Engine.resumeSyscall {s with external := k} q (Engine.returnFromSyscall q.entry v)
  have found : k.task? pid1 = some q.task := Option.get_mem q.present
  have before : s.external.task? pid1 = some q.task := by
    simpa only [KernelData.task?,tasks] using found
  have after : u.external.task? pid1 = some {q.task with phase := .user} := by
    simp [u,Engine.resumeSyscall,task?_setTask]
  have copied : CopyMemory s.external u.external := memory.trans (.same rfl rfl rfl)
  obtain ⟨images,backing,priv⟩ := copied.layout (e := ⟨s,d,u,es⟩) edge.inv (by
    intro t row
    cases Option.some.inj (after.symm.trans row)
    exact edge.inv.endpoint.refined.machine.images.taskSpace q.task before)
  exact attest_control_of_storage edge images backing priv

private theorem draw_control {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c) (nr : c.nr = 318) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  obtain ⟨⟨answers,rfl⟩,_⟩ :=
    Receive.attest_draw_reply_active GateContract.savedEntryIssue edge.inv edge.machine edge.step edge.call pid nr
  obtain ⟨lo,hi⟩ := Sub.Port.attest_draw_buffer edge nr
  obtain ⟨p,pending,num,regs,_⟩ := Contracts.Attempt.call_reply rfl edge.call
  revert p pending num regs
  rw [pid]
  intro p pending num regs
  obtain ⟨out,ran,_⟩ := Files.pid1_dispatch edge.inv.endpoint.pid1Process edge.step edge.call pid
  rw [nr] at ran
  obtain ⟨ready,b,value,rfl,writes⟩ := Receive.attest_draw_dispatch_write edge.inv p.selected ran lo hi
  let k := {s.external with randomReady := ready,backing := b}
  have memory : CopyMemory s.external k := by
    rcases writes with old | ⟨sp,bytes,space,bound,write⟩
    · exact .same rfl old rfl
    · apply pipe_pair_memory (s := s) (u := k) space write _ rfl rfl rfl
      intro i short
      change 0x408000 ≤ c.args.arg1.toNat+i ∧ c.args.arg1.toNat+i-0x408000 < 0x14c728
      omega
  have n318 : Engine.syscallNumber p.entry.context = 318 := BitVec.toNat_inj.mp (num.symm.trans nr)
  obtain ⟨q,same,_⟩ := returning_reply_state pending (edge.inv.endpoint.pid1Process.seccomp p)
    (r := {outcome := .returns value,kernel := k}) (by rw [n318,←regs]; exact ran) rfl
    (fun t seen => ⟨edge.inv.endpoint.pid1Quiet.not_pending seen,(edge.machine.pid1.settled t seen).notify⟩) edge.step
  exact resumed_control edge q rfl memory same

private theorem ioctl_control {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 16) : Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  have trace := attest_header_of_operands Pid1Entries.mainStackPremises.coverage Pid1Entries.mainStackPremises.machine
    GateContract.savedEntryIssue (fun inv sel pc _ => AttestWalk.attest_load_143 Sub.AttestIoctl.sessionAtEncoder inv sel pc)
    edge nr
  obtain ⟨answers,rfl,submitted⟩ := Receive.attest_history_submitted_driver edge nr trace
  obtain ⟨p,pending,num,cmd,addr,raw⟩ := trace.pending
  obtain ⟨t,sp,found,vm,cur,full⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory ProvableZdr.Gate.Contracts.Wire.request_page)
      edge.inv p.selected
  obtain ⟨req,read,_,_⟩ := (privconst% ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory ProvableZdr.Gate.Contracts.Wire.gathered)
    found vm 0x447bb0 143 full
  have input (rest : List Answer) : (readUserBytes 0x447bb0 143).run
      ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ = .ok (some req,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩) :=
    ioctl_copy_input cur (by decide) (by decide) full read
  obtain ⟨v,b,ran⟩ := submitted req raw input
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push req,backing := b}
  have packets := attest_driver_memory edge.inv p.selected req answers raw input
  rw [ran] at packets
  have memory : CopyMemory s.external k := by cases packets with | accepted _ _ valid => exact valid
  obtain ⟨table,lookup,fd,descriptor,device,opened⟩ := attest_nsm_descriptor_projection edge.machine.fds _ p num rfl
  have task : s.external.currentTask?.isSome = true := by
    simpa only [KernelData.currentTask?,p.selected,Option.bind_some] using p.present
  have complete := attestation_dispatch (final := k) fd lookup descriptor device opened cmd (addr ▸ ran)
    (by exact ⟨edge.inv.endpoint.noKvm.files,edge.inv.endpoint.noKvm.vms⟩) task
  obtain ⟨q,same,_⟩ := returning_reply_state pending (edge.inv.endpoint.pid1Process.seccomp p) (num ▸ complete) rfl
    (fun t seen => ⟨edge.inv.endpoint.pid1Quiet.not_pending seen,(edge.machine.pid1.settled t seen).notify⟩) edge.step
  exact resumed_control edge q rfl memory same

theorem attest_return_control {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u :=
  edge.number.elim (ioctl_control edge) (draw_control edge)

end ProvableZdr.Gate.Proof.Pid1Crypto

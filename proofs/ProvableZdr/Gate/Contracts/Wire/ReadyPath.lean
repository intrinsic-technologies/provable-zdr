import ProvableZdr.Gate.Contracts.Wire.ReadyProcessor
import ProvableZdr.Gate.Contracts.Wire.ReadyRetMachine

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- The recorded scalar write, from its gate CALL through the first reply.
The actual issue edge witnesses the historical entry used by packet transport. -/
structure ReadyWritePath (h pre : List Edge) (issued : Edge) where
  s : KernelState
  i : StepInputs
  u : KernelState
  body : List Edge
  t : KernelState
  j : StepInputs
  v : KernelState
  issueEvents : List Event
  delay : List Edge
  origin : issued = ⟨s,.run i,u,[]⟩
  history : h = (pre ++ issued :: body) ++ ⟨t,.run j,v,issueEvents⟩ :: delay
  active : Control.selected s
  call : Ordinary pid1 s i u
  direct : gateCallLength s.RIP.toNat = some 5
  target : relativeBranchAt s.RIP.toNat = some writePrelude.entry
  lo : 0x408000 ≤ (pushAddr s).toNat
  hi : (pushAddr s).toNat + 8 ≤ 0x554728
  firstIssue : ∀ e ∈ body, parentInstruction e ≠ some writePrelude.issue
  peer : ∀ e ∈ body, WrapperPeer ⟨issued,5⟩ e
  atIssue : Control.selected t
  ip : t.RIP = writePrelude.issue
  firstReply : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a

theorem ReadyWritePath.entry {h pre issued r w} (path : ReadyWritePath h pre issued)
    (inv : Invariant installed h r w) (pc : issued.before.RIP.toNat ∈ ReleasePC.frameWrites) :
    ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true := by
  rcases path with ⟨s,i,u,body,t,j,v,es,delay,rfl,rfl,_,_,_,_,_,_,_,_,active,ip,_⟩
  let z : Edge := ⟨t,.run j,v,es⟩
  let before := pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: body
  have src : ∃ w, Invariant installed before t w := by
    obtain ⟨w,arch⟩ := inv.prefix before.length z (by simp [before,z])
    change Invariant installed ((before ++ z :: delay).take before.length) t w at arch
    exact ⟨w,by simpa using arch⟩
  obtain ⟨_,src⟩ := src
  obtain ⟨task,_,run⟩ := wire_syscall_entry src active (.inr ip) j
  have step := (last_segment (e := z) inv.reached).1
  have actual : v = Syscall.pending t pid1 task j.bits := (Step.Result.next.inj (step.symm.trans run)).1
  refine ⟨z,?_,?_⟩
  · simp [z,List.append_assoc]
  · simp [wireSyscallEntry,z,active.1,active.2,pc,ip,actual,Syscall.pending,task?_setTask,Task.Phase.syscallEntry?]
    rfl

/-- A returning socket handler on this measured history produces machine
control at the RET without a successor control or readiness hypothesis. -/
theorem ReadyWritePath.machine {h pre issued r w z es answers} (path : ReadyWritePath h pre issued)
    (inv : Invariant installed h r w) (pc : issued.before.RIP.toNat ∈ ReleasePC.frameWrites)
    {caller : KernelData.PendingSyscall r.external pid1} {value output final}
    (pending : r.external.pendingSyscall? pid1 = some caller)
    (run : Syscalls.execute r.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok ⟨.returns value,final,output⟩)
    (sockets : final = {r.external with sockets := final.sockets}) (refresh : caller.task.rseqNotify = false)
    (step : Engine.step P r (.reply answers) = .next z es) :
    caller.entry.returnPoint.rip = 0x400170 ∧
      Control.MachineControl (h ++ [⟨r,.reply answers,z,es⟩]) z := by
  rcases path with ⟨s,i,u,body,t,j,v,issueEvents,delay,rfl,rfl,active,call,direct,target,lo,hi,
    first,peers,atIssue,ip,noReply⟩
  let f : CallFrame := ⟨⟨s,.run i,u,[]⟩,5⟩
  obtain ⟨sel,ret,_,_,read,word,_⟩ := ready_wrapper_return inv active call direct target lo hi first peers
    atIssue ip noReply pending run sockets refresh step
  obtain ⟨setup,ready,rip⟩ := ready_reply_processor inv atIssue ip noReply pending run sockets refresh step
  obtain ⟨_,frame⟩ := socket_returning_reply inv pending run sockets refresh
  have limit : s.RIP.toNat + 5 < LinuxUserProofs.Memory.userLimit := by
    have all : ReleasePC.frameWrites.all (fun a => decide (a + 5 < LinuxUserProofs.Memory.userLimit)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all _ pc)
  have low : (stackTop z).toNat < LinuxUserProofs.Memory.userLimit := by
    rw [word]
    change (s.RIP.toNat + 5) % (2 ^ 64) < _
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) limit
  exact ⟨rip,ready_ret_machine (e := ⟨r,.reply answers,z,es⟩) inv (frame _ _ step) sel ret setup ready read low⟩

end ProvableZdr.Gate.Contracts.Wire

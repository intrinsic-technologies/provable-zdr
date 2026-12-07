import ProvableZdr.Gate.Contracts.Wire.Entry
import ProvableZdr.Gate.Contracts.Wire.WrapperEntry
import ProvableZdr.Gate.LinuxLemmas.Socket

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem after_reg (s : KernelState) (r : X86.Syntax.Reg) (arg : r ∈ [.rdi,.rsi,.rdx]) :
    (Syscall.afterSyscall s).regValue r = s.regValue r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at arg
  rcases arg with rfl|rfl|rfl
  · change (Syscall.afterSyscall s).GPR[7] = s.GPR[7]
    rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)]
  · change (Syscall.afterSyscall s).GPR[6] = s.GPR[6]
    rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)]
  · change (Syscall.afterSyscall s).GPR[2] = s.GPR[2]
    rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)]

private theorem setTask_live {s u : KernelState} {task newer ch}
    (old : s.external.task? pid1 = some task) (frame : u.external = s.external.setTask pid1 newer)
    (table : newer.fileTable = task.fileTable) (live : SessionFd.live ch installed s) :
    SessionFd.live ch installed u := by
  obtain ⟨ref,file,opened,sock,peer⟩ := live
  have here : u.external.task? pid1 = some newer := by rw [frame]; simp [task?_setTask]
  refine ⟨?_,file,?_,sock,?_⟩
  · unfold descriptorId at ref ⊢
    rw [old] at ref
    rw [here]
    change (do
      let tab ← u.external.fileTable? newer.fileTable
      return (← tab.descriptors.get? ch.fd).openFileId) = _
    rw [table,frame]
    exact ref
  · rw [frame]; exact opened
  · rw [LinuxLemmas.peer_eq] at peer ⊢
    rw [frame]
    exact peer

/-- Entering either wrapper's SYSCALL preserves the refinement. For a
session read or write, its owner supplies the original buffer or frame on an
initial reply. The caller supplies the wrapper PC and its loaded EAX value. -/
theorem wire_entry_refinement {h s w} (inv : Invariant installed h s w) (nonempty : h ≠ [])
    (active : gateUser s) (site : (s.RIP = 0x4000ce ∧ s.regValue .rax = 0) ∨
      (s.RIP = 0x40016e ∧ s.regValue .rax = 1)) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  obtain ⟨task,found,step⟩ := wire_syscall_entry inv active (site.imp And.left And.left) i
  let u := Syscall.pending s pid1 task i.bits
  let entry := Syscall.entryOf (attemptState s i.bits)
  let newer := {task with phase := Task.Phase.syscall entry}
  have kernel : u.external = s.external.setTask pid1 newer := rfl
  have cur : u.external.current = some pid1 := by rw [kernel]; exact active.1
  have actual : u.external.task? pid1 = some newer := by rw [kernel]; simp [task?_setTask]
  have inactive : (u.external.task? pid1).any (fun t => t.phase.isUser) = false := by rw [actual]; rfl
  let edge := Edge.mk s (.run i) u []
  have owner : siteAt (h ++ [edge]) u = siteAt h s := by
    have none : enterSite u = Option.none := by simp [enterSite,inactive]
    simp [siteAt,none,List.foldl_append,edge]
  have readback (a n : Nat) : memory u pid1 a n = memory s pid1 a n := by
    unfold memory
    rw [actual,found,kernel]; rfl
  have regs (r : X86.Syntax.Reg) (arg : r ∈ [.rdi,.rsi,.rdx]) : u.regValue r = s.regValue r := by
    exact after_reg (attemptState s i.bits) r arg
  obtain ⟨rx,mon⟩ := Successor.run_observations (h := h) (i := i) active.1 (show u.external.drivers.nsmRequests = s.external.drivers.nsmRequests by rfl)
  have frame : WrapperFrame installed h edge := ⟨regs,readback,
    fun _ live => setTask_live found kernel rfl live,owner,mon,rx,rfl⟩
  have saved : (Engine.syscallNumber entry.context).toNat = (s.regValue .rax |>.setWidth 32).toNat := by
    change ((((Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))).get .rax).setWidth 32).setWidth 64).toNat = _
    rw [Syscall.afterSyscall_rax]
    exact BitVec.toNat_setWidth_of_le (by decide)
  have captured {c : Call} (args : c.args = Engine.syscallArguments entry.context) :
      c.args.arg1 = s.regValue .rdi ∧ c.args.arg2 = s.regValue .rsi ∧ c.args.arg3 = s.regValue .rdx := by
    rw [args]
    exact ⟨regs .rdi (by decide), regs .rsi (by decide), regs .rdx (by decide)⟩
  have excluded : (Engine.syscallNumber entry.context).toNat ≠ 34 ∧
      (Engine.syscallNumber entry.context).toNat ≠ 62 := by
    rw [saved]
    rcases site with ⟨_,n⟩|⟨_,n⟩ <;> rw [n] <;> decide
  refine ⟨u,step,Successor.syscall_entry inv nonempty active found step kernel excluded.1 excluded.2 ?_ ?_⟩
  · intro a v es c recv who isRead nr args
    rcases site with ⟨pc,_⟩ | ⟨_,n⟩
    · exact read_initial_cursor inv nonempty active recv pc frame who (captured args)
    · rw [saved,n,isRead] at nr; contradiction
  · intro a v es c send who isWrite nr args
    rcases site with ⟨_,n⟩ | ⟨pc,_⟩
    · rw [saved,n,isWrite] at nr; contradiction
    · exact write_initial_pending inv nonempty active send pc frame who (captured args)

end ProvableZdr.Gate.Contracts.Wire

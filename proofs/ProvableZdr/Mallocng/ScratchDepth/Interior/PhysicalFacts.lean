import ProvableZdr.Mallocng.ScratchDepth.Interior.RawFrame
import ProvableZdr.Mallocng.ScratchDepth.Interior.KernelEdge

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData} {G : Image.Instrs engineMachine img}

/-- The engine-side conditions used to classify external decisions and to
    return a raw memory syscall to its saved user context. -/
structure CallFacts (k : KernelData) : Prop where
  quiet : CurrentQuiet k
  kvm : NoKvm k
  socketAbsent : ∀ id, k.socket? id = none
  zombies : NoExternalZombie k

theorem CallFacts.memory {k u} (q : CallFacts k) (h : MemoryOnly k u) : CallFacts u := by
  obtain ⟨cur,tasks,procs,_,_,sock⟩ := h.fields
  exact ⟨q.quiet.of_tasks cur tasks,h.noKvm q.kvm,fun id => by simpa only [KernelData.socket?,sock] using q.socketAbsent id,
    q.zombies.of_processes procs⟩

theorem CallFacts.phase {k u tid} (q : CallFacts k) (h : PhaseChanged k u tid) : CallFacts u := by
  refine ⟨h.currentQuiet q.quiet,h.noKvm q.kvm,?_,q.zombies.of_processes h.processes⟩
  obtain ⟨task,phase,_,_,_,rfl⟩ := h
  exact q.socketAbsent

theorem CallFacts.expiry {k} (q : CallFacts k) (file st dl tm) : CallFacts (expiredKernel k file st dl tm) :=
  ⟨currentQuiet_expiredKernel q.quiet file st dl tm,noKvm_expiredKernel q.kvm file st dl tm,q.socketAbsent,q.zombies.expiredKernel file st dl tm⟩

theorem running_relation {x : State img} {tid t} (ag : Agrees G.lifting x) (run : Running x tid t) :
    ThreadRel G 0 t x.machine := by
  obtain ⟨task,found,user⟩ := run.user
  have store := ((ag.tasks tid _ run.position).user found user).2.2.2.2.2
  have rel := ag.instrRel run.current run.position found user
  rw [Thread.withStore_eq_self store] at rel
  exact ⟨rel.boundary.congr (by rw [install_rip]; rfl) (fun r => (Reg.read_install r _ default).symm),
    rel.store,⟨rel.user,fun _ _ => ReadyMidRepAt.of_inputs rel.ready,rel.rep,rel.fsgs⟩,rel.code⟩

theorem CallFacts.next {x y : State img} {tid t u} (q : CallFacts x.machine.external)
    (ag : Agrees G.lifting x) (run : Running x tid t) (ag' : Agrees G.lifting y) (run' : Running y tid u)
    (step : t.step img = .next u) : CallFacts y.machine.external := by
  have change := thread_step_store step
  rw [(running_relation ag run).store,(running_relation ag' run').store] at change
  apply q.memory
  change {y.machine.external with spaces := x.machine.external.spaces, backing := x.machine.external.backing} = x.machine.external
  conv => lhs; rw [change]

theorem pending_space {x : State img} {tid f site cont stack regs} (ag : Agrees G.lifting x)
    (pend : PendingCall x tid f site cont stack regs) :
    ∃ task sp, x.machine.external.currentTask? = some task ∧ x.machine.external.currentSpace? = some sp := by
  obtain ⟨sid,⟨sp,space,_⟩,tasks⟩ := (ag.machine ⟨tid,_,pend.position⟩).1
  obtain ⟨task,found,eqn⟩ := tasks tid _ pend.position
  refine ⟨task,sp,?_,?_⟩
  · simp only [KernelData.currentTask?,pend.current,Option.bind_some,found]
  · simp only [KernelData.currentSpace?,KernelData.currentTask?,pend.current,Option.bind_some,found,eqn,space]

end ProvableZdr.Mallocng.ScratchDepth.Interior

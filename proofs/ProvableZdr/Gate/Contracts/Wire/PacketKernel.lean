import ProvableZdr.Gate.Proof.ReplyResult
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUserPrelude

/-- The send updates a socket and the syscall completion changes PID 1's
phase. A blocked caller can also release the processor. -/
structure PacketKernelUpdate (s u : KernelState) : Prop where
  update : ∃ task phase current sockets, s.external.task? pid1 = some task ∧ ({task with phase := phase} : Task).exitWork = none ∧
    u.external = ({s.external with current := current, sockets := sockets} : KernelData).setTask pid1 {task with phase := phase}

structure PacketKernelFacts (s u : KernelState) : Prop where
  quiet : Cleanup.Pid1SignalsQuiet u.external
  process : Pid1ProcessFacts u.external
  sockets : EngineSocketFree u
  kvm : VM.NoKvm u.external
  taskKeys : ∀ t, t ∈ u.external.tasks → t ∈ s.external.tasks
  groupKeys : ∀ g, g ∈ u.external.processes → g ∈ s.external.processes
  peers : ∀ tid, tid ≠ pid1 → u.external.task? tid = s.external.task? tid
  groups : ∀ pid, u.external.process? pid = s.external.process? pid
  memory : ∀ a n, memory u pid1 a n = memory s pid1 a n
  gateByte : ∀ a, Control.gateByte u a = Control.gateByte s a
  nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests

/-- A sampled clock and a phase change preserve all resources used by the
wire and child refinements. -/
theorem clock_kernel_facts {h s u w task phase current sockets time}
    (ep : Proof.Endpoint installed h s w)
    (found : s.external.task? pid1 = some task)
    (alive : ({task with phase} : Task).exitWork = none)
    (frame : u.external = ({s.external with current, sockets, time} : KernelData).setTask pid1
      {task with phase}) : PacketKernelFacts s u := by
  let newTask := {task with phase := phase}
  have own : u.external.task? pid1 = some newTask := by rw [frame,task?_setTask]; rfl
  have peer (t : Tid) (neq : t ≠ pid1) : u.external.task? t = s.external.task? t := by
    rw [frame,task?_setTask,ite_eq_right (Ne.symm neq)]
    rfl
  have spaces (id : AddressSpaceId) : u.external.space? id = s.external.space? id := by rw [frame]; rfl
  have files (id : FileTableId) : u.external.fileTable? id = s.external.fileTable? id := by rw [frame]; rfl
  have openFiles : u.external.openFiles = s.external.openFiles := by rw [frame]; rfl
  have desc (t : Tid) (fd : Nat) : descriptorFile? u t fd = descriptorFile? s t fd := by
    unfold descriptorFile?
    by_cases id : t = pid1
    · subst t; simp only [own,found,Option.bind_some,bind,newTask,files,openFiles]
    · simp only [peer t id,files,openFiles]
  have oldAlive : task.exitWork = none := by
    obtain ⟨old,lookup,_,work,_⟩ := ep.pid1Process.task
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    exact work
  obtain ⟨process,quiet⟩ := reply_process_transport ep.pid1Process ep.pid1Quiet found own
    (by rw [frame]; rfl) (by rw [frame]; rfl) (by rw [frame]; rfl) rfl (alive.trans oldAlive.symm) rfl rfl rfl rfl
  refine ⟨quiet,process,?_,?_,?_,?_,peer,?_,?_,?_,?_⟩
  · intro t child sp present space engine fd f file
    rw [spaces] at space
    rw [desc] at file
    by_cases id : t = pid1
    · subst t
      obtain rfl := Option.some.inj (own.symm.trans present)
      exact ep.sockets _ task sp found space engine fd f file
    · rw [peer t id] at present
      exact ep.sockets t child sp present space engine fd f file
  · exact ⟨by rw [openFiles]; exact ep.noKvm.files,by rw [frame]; exact ep.noKvm.vms⟩
  · intro t member
    by_cases id : t = pid1
    · subst t
      apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
      exact Option.isSome_iff_exists.mpr ⟨_,found⟩
    · apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
      change (s.external.task? t).isSome
      rw [← peer t id]
      exact Std.TreeMap.mem_iff_isSome_getElem?.mp member
  · rw [frame]; exact fun _ x => x
  · intro id; rw [frame]; rfl
  · intro a n
    have backing : u.external.backing = s.external.backing := by rw [frame]; rfl
    simp only [memory,own,found,bind,Option.bind_some,newTask,spaces,backing]
  · intro a
    have backing : u.external.backing = s.external.backing := by rw [frame]; rfl
    simp only [Control.gateByte,own,found,bind,Option.bind_some,newTask,spaces,backing]
  · rw [frame]; rfl

theorem packet_kernel_facts {h s u w} (ep : Proof.Endpoint installed h s w) (frame : PacketKernelUpdate s u) :
    PacketKernelFacts s u := by
  obtain ⟨⟨task,phase,current,sockets,found,alive,update⟩⟩ := frame
  exact clock_kernel_facts (time := s.external.time) ep found alive update

/-- A returning reply whose handler only modified the socket has exactly
the packet kernel update after the engine restores the user context. -/
theorem packet_update_of_reply {s u : KernelState} {answers events value}
    {call : KernelData.PendingSyscall s.external pid1} {r : Syscalls.Result}
    (caller : s.external.pendingSyscall? pid1 = some call)
    (allow : Engine.seccompVerdict s.external call = .allow)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (ret : r.outcome = .returns value)
    (sockets : r.kernel = {s.external with sockets := r.kernel.sockets})
    (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseqNotify = false)
    (step : Engine.step P s (.reply answers) = .next u events) : PacketKernelUpdate s u := by
  obtain ⟨c,state,_⟩ := returning_reply_state caller allow ran ret quiet step
  have found : r.kernel.task? pid1 = some c.task := Option.get_mem c.present
  have table : r.kernel.task? pid1 = s.external.task? pid1 := (congrArg (fun k : KernelData => k.task? pid1) sockets).trans rfl
  refine ⟨c.task,.user,s.external.current,r.kernel.sockets,table ▸ found,rfl,?_⟩
  rw [state]
  change r.kernel.setTask pid1 _ = _
  exact congrArg (fun k : KernelData => k.setTask pid1 {c.task with phase := .user}) sockets

end ProvableZdr.Gate.Contracts.Wire

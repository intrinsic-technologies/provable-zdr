import ProvableZdr.Gate.Contracts.Wire.WireEntry
import ProvableZdr.Gate.Contracts.Wire.Ordinary
import ProvableZdr.Gate.Contracts.Cleanup.SignalState

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude LinuxUserProofs X86.UserProcess

private theorem pending_cuts {h w} {s : KernelState} {i t} (setup : s.IA32_LSTAR = Machine.syscallEntry)
    (found : s.external.task? pid1 = some t)
    (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte s a = none)
    (pending : SendPendingCut installed h)
    (pause : TerminalPauseContext (Syscall.pending s pid1 t i) →
      TerminalPauseGuard installed h (Syscall.pending s pid1 t i)) :
    MachineCuts installed h (Syscall.pending s pid1 t i) w := by
  have pc : (Syscall.pending s pid1 t i).RIP = Machine.syscallEntry := setup
  constructor
  · intro rec
    have addr := rec.2.2
    rw [pc] at addr
    contradiction
  case lowPagesClear =>
    intro a lo hi
    let newer := {t with phase := Task.Phase.syscall (Syscall.entryOf (attemptState s i))}
    have after : (Syscall.pending s pid1 t i).external.task? pid1 = some newer := by
      change (s.external.setTask pid1 newer).task? pid1 = _
      simp [task?_setTask]
    have space : (Syscall.pending s pid1 t i).external.space? t.space = s.external.space? t.space := rfl
    have backing : (Syscall.pending s pid1 t i).external.backing = s.external.backing := rfl
    simpa only [Control.gateByte,after,found,newer,space,backing,bind,Option.bind] using low a lo hi
  case sendPending => exact pending
  case terminalPause => exact pause
  all_goals
    intro _ pos
    rw [pc] at pos
    exact (of_decide_eq_false (by decide) pos).elim

private theorem pending_pause {h w} {s : KernelState} {i t}
    (ref : Refinement installed h (Syscall.pending s pid1 t i) w) :
    TerminalPauseContext (Syscall.pending s pid1 t i) →
      TerminalPauseGuard installed h (Syscall.pending s pid1 t i) := by
  let saved := Syscall.entryOf (attemptState s i)
  let newer := {t with phase := Task.Phase.syscall saved}
  have here : (Syscall.pending s pid1 t i).external.task? pid1 = some newer := by
    change (s.external.setTask pid1 newer).task? pid1 = _
    simp [task?_setTask]
  rintro (⟨ctx,get,_⟩ | ⟨task,entry,get,pending,nr⟩)
  · simp [Control.scrubContext,here,newer] at get
  · rw [← Option.some.inj (here.symm.trans get)] at pending
    change some saved = some entry at pending
    exact ref.machine.scrub.pauseGuard (.inr ⟨newer,saved,here,.inl rfl,Option.some.inj pending ▸ nr⟩)

private theorem pending_files {s : KernelState} {task} {bits} (found : s.external.task? pid1 = some task)
    (tid : Tid) (fd : Nat) :
    descriptorFile? (Syscall.pending s pid1 task bits) tid fd = descriptorFile? s tid fd := by
  let newer := {task with phase := Task.Phase.syscall (Syscall.entryOf (attemptState s bits))}
  have taskUpdate : (Syscall.pending s pid1 task bits).external = s.external.setTask pid1 newer := rfl
  unfold descriptorFile?
  by_cases eq : tid = pid1
  · subst tid
    rw [taskUpdate,task?_setTask,found]
    rfl
  · rw [taskUpdate,task?_setTask]
    rw [ite_eq_right (Ne.symm eq)]
    rfl

private theorem pending_sockets {s : KernelState} {task bits}
    (found : s.external.task? pid1 = some task) (old : EngineSocketFree s) :
    EngineSocketFree (Syscall.pending s pid1 task bits) := by
  let newer := {task with phase := Task.Phase.syscall (Syscall.entryOf (attemptState s bits))}
  have update : (Syscall.pending s pid1 task bits).external = s.external.setTask pid1 newer := rfl
  intro tid t space get present exe fd f lookup
  rw [pending_files found] at lookup
  rw [update,task?_setTask] at get
  by_cases eq : tid = pid1
  · subst tid
    simp at get
    subst t
    exact old pid1 task space found present exe fd f lookup
  · rw [ite_eq_right (Ne.symm eq)] at get
    exact old tid t space get present exe fd f lookup

private theorem pending_overflow {h s w task} {i : StepInputs} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (active : gateUser s) :
    let u := Syscall.pending s pid1 task i.bits
    OverflowCleanup installed (h ++ [⟨s,.run i,u,[]⟩]) u := by
  intro u seen
  obtain ⟨_,mon⟩ := Successor.run_observations (h := h) (i := i) active.1
    (show u.external.drivers.nsmRequests = s.external.drivers.nsmRequests from rfl)
  have past : OverflowSeen h := by
    obtain ⟨e,mem,late⟩ := seen
    rcases List.mem_append.mp mem with prev|last
    · exact ⟨e,prev,late⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨_,_,call,_⟩ := late
      contradiction
  obtain ⟨phase,old,pipes⟩ := inv.endpoint.overflow past
  rw [mon]
  refine ⟨phase,old,?_⟩
  rintro (⟨_,pos⟩ | tried)
  · have pc : u.RIP = Machine.syscallEntry := (inv.endpoint.refined.machine.syscall active).lstar
    rw [pc] at pos
    exact (of_decide_eq_false (by decide) pos).elim
  · intro fd f lookup
    exact pipes (.inr tried) fd f (by rwa [pending_files found] at lookup)

private theorem pending_process {s : KernelState} {task bits}
    (found : s.external.task? pid1 = some task)
    (quiet : Cleanup.Pid1SignalsQuiet s.external) (process : Pid1ProcessFacts s.external) :
    let k := (Syscall.pending s pid1 task bits).external
    Cleanup.Pid1SignalsQuiet k ∧ Pid1ProcessFacts k := by
  intro k
  let newer := {task with phase := Task.Phase.syscall (Syscall.entryOf (attemptState s bits))}
  have get : k.task? pid1 = some newer := by
    change (s.external.setTask pid1 newer).task? _ = _
    simp [task?_setTask]
  obtain ⟨t,hp,pid,_,filters⟩ := process.task
  obtain rfl := Option.some.inj (hp.symm.trans found)
  exact ⟨quiet.setPhase found _,process.rootNamespace,process.reaper,
    ⟨newer,get,pid,rfl,filters⟩,process.group⟩

/-- The saved syscall changes the selected task phase and preserves the plan,
the process and descriptor invariants, and the NSM log. -/
theorem pending_entry_effect {h s w t} (inv : Invariant installed h s w) (hist : h ≠ [])
    (active : gateUser s) (found : s.external.task? pid1 = some t) (i : StepInputs)
    (ref : let u := Syscall.pending s pid1 t i.bits
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w) :
    let e := Edge.mk s (.run i) (Syscall.pending s pid1 t i.bits) []
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  let u := Syscall.pending s pid1 t i.bits
  let e := Edge.mk s (.run i) u []
  have shape : ModelFileShape s.external.fileSystem := by
    cases inv.reached with
    | boot => contradiction
    | @snoc pre before d _ es _ _ => exact shape_after (inv.edges ⟨before,d,s,es⟩ (by simp)).files
  have files : ProvableZdr.Ladder.FileSystemUnchanged s u := ⟨rfl,fun _ _ _ _ => rfl⟩
  have call : e.call = none := rfl
  have edge : EdgeFacts installed e := by
    refine ⟨onlyModelFile_of_frame shape files,inv.endpoint.sockets,pending_sockets found inv.endpoint.sockets,?_,?_,?_⟩
    · intro id
      change ttyWritten s (Syscall.pending s pid1 t i.bits) id = []
      unfold ttyWritten
      have same : (Syscall.pending s pid1 t i.bits).external.tty? id = s.external.tty? id := rfl
      rw [same]
      cases s.external.tty? id <;> simp
    · simp [call]
    · intro _ ex; contradiction
  have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := rfl
  obtain ⟨_,mon⟩ := Successor.run_observations (h := h) (i := i) active.1 log
  obtain ⟨quiet,proc⟩ := pending_process (bits := i.bits) found inv.endpoint.pid1Quiet inv.endpoint.pid1Process
  have facts : ChildFacts h w e := ⟨.other rfl log,by simp [call],edge,mon ▸ inv.endpoint.monitor,
    pending_cuts (inv.endpoint.refined.machine.syscall active).lstar found inv.endpoint.memory.lowPagesClear
      (SendPendingCut.frame inv.endpoint.memory.sendPending (by rw [mon])) (pending_pause ref),pending_overflow inv found active,ref,
    quiet,proc,⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩⟩
  exact ⟨child_effect inv facts,by simp [planned,framesAt,sessionFrames,vsockOut],congrArg Prod.fst (nsm_silent log)⟩

/-- The instruction entering a session read or write reaches the saved syscall,
preserves the frame plan and has no NSM observation. It applies to every run
decision at the two wrapper SYSCALLs with the release's loaded EAX value. -/
theorem wire_entry_effect {h s w} (inv : Invariant installed h s w) (hist : h ≠ [])
    (active : gateUser s) (site : (s.RIP = 0x4000ce ∧ s.regValue .rax = 0) ∨
      (s.RIP = 0x40016e ∧ s.regValue .rax = 1)) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  obtain ⟨u,step,_,ref⟩ := wire_entry_refinement inv hist active site i
  obtain ⟨t,found,pending⟩ := wire_syscall_entry inv active (site.imp And.left And.left) i
  obtain rfl := (Step.Result.next.inj (step.symm.trans pending)).1
  exact ⟨_,step,pending_entry_effect inv hist active found i ref⟩

end ProvableZdr.Gate.Contracts.Wire

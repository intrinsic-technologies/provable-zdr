import ProvableZdr.Gate.Contracts.Cleanup.Pause
import ProvableZdr.Gate.Contracts.Cleanup.Calls
import ProvableZdr.Gate.Proof.Network

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem phase_of_pending {k : KernelData} {tid} (c : KernelData.PendingSyscall k tid) :
    c.task.phase = .syscall c.entry := by
  have valid := c.pending
  change c.task.phase.syscallEntry?.isSome = true at valid
  cases h : c.task.phase <;> simp [h,Task.Phase.syscallEntry?] at valid
  simp [KernelData.PendingSyscall.entry,h,Task.Phase.syscallEntry?]

private theorem shape_at_pending {h s w} (inv : Invariant installed h s w)
    (c : KernelData.PendingSyscall s.external pid1) : ModelFileShape s.external.fileSystem := by
  cases inv.reached with
  | boot _ loaded =>
    obtain ⟨t,found,user⟩ := (boot_pid1_process loaded).2
    obtain rfl := Option.some.inj (found.symm.trans (Option.get_mem c.present))
    have pending := phase_of_pending c
    change ((s.external.task? pid1).get c.present).phase = _ at pending
    rw [user] at pending
    contradiction
  | @snoc pre prev d _ es _ _ => exact shape_after (inv.edges ⟨prev,d,s,es⟩ (by simp)).files

/-- A blocking pause reply satisfies the frozen edge predicates, retains the
initial process facts and the empty queues, and records call 34 with no result. -/
theorem pid1_pause_edge {h s w} (inv : Invariant installed h s w)
    {c : KernelData.PendingSyscall s.external pid1} (caller : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) :
    ∃ u t, Engine.step P s (.reply []) = .next u [] ∧ t.phase = .blocked c.entry .pause ∧
      u.external.task? pid1 = some t ∧ (Edge.mk s (.reply []) u []).call =
        some ⟨pid1,34,Engine.syscallArguments c.entry.context,none⟩ ∧
      EdgeFacts installed ⟨s,.reply [],u,[]⟩ ∧ Pid1SignalsQuiet u.external ∧
      Pid1ProcessFacts u.external ∧ VM.NoKvm u.external ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (∀ packet, Engine.step P u (.resume pid1 packet) = .reject) ∧
      ∀ addr len, memory u pid1 addr len = memory s pid1 addr len := by
  obtain ⟨u,t,step,off,after,blocked,quiet,reject,mem,frame⟩ :=
    pid1_pause_reply_frame inv.endpoint.pid1Quiet caller nr (inv.endpoint.pid1Process.seccomp c) []
  let edge := Edge.mk s (.reply []) u []
  have before : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have phase := phase_of_pending c
  have call : edge.call = some ⟨pid1,34,Engine.syscallArguments c.entry.context,none⟩ := by
    simp [edge,Edge.call,c.selected,caller,after,blocked,nr,bind,pure,Option.bind]
  have spaces : u.external.spaces = s.external.spaces := by rw [frame.kernel]
  have tables : u.external.fileTables = s.external.fileTables := by rw [frame.kernel]
  have opens : u.external.openFiles = s.external.openFiles := by rw [frame.kernel]
  have files : ProvableZdr.Ladder.FileSystemUnchanged s u := by
    refine ⟨by rw [frame.kernel],?_⟩
    intros; rw [frame.kernel]
  have sockets : EngineSocketFree u := by
    intro tid task vm lookup mapped image fd f desc id
    by_cases parent : tid = pid1
    · subst tid
      cases Option.some.inj (after.symm.trans lookup)
      apply inv.endpoint.sockets pid1 c.task vm before _ image fd f _ id
      · simpa only [KernelData.space?,spaces,frame.space] using mapped
      · simpa only [descriptorFile?,before,after,bind,Option.bind,KernelData.fileTable?,tables,opens,frame.files]
          using desc
    · apply inv.endpoint.sockets tid task vm ((frame.peer tid parent).symm.trans lookup) _ image fd f _ id
      · simpa only [KernelData.space?,spaces] using mapped
      · simpa only [descriptorFile?,frame.peer tid parent,KernelData.fileTable?,tables,opens] using desc
  have edgeFacts : EdgeFacts installed edge := by
    refine ⟨onlyModelFile_of_frame (shape_at_pending inv c) files,inv.endpoint.sockets,sockets,?_,?_,?_⟩
    · intro id
      have tty : u.external.tty? id = s.external.tty? id := congrArg (·.tty? id) frame.kernel
      cases h : s.external.tty? id <;> simp [edge,ttyWritten,h,tty]
    · intro obs found
      cases Option.some.inj (call.symm.trans found)
      exact cleanup_permitted_call inv call rfl (by change 34 ∈ ([2,3,34,61,62,230] : List Nat); decide)
    · intro tid ran
      change executed ⟨s,.reply [],u,[]⟩ tid = true at ran
      by_cases eq : tid = pid1
      · subst tid
        simp [executed,c.selected,before,phase,caller,nr,Id.run,pure] at ran
      · simp [executed,c.selected,Ne.symm eq,Id.run,pure] at ran
  obtain ⟨old,found,proc,_,filter⟩ := inv.endpoint.pid1Process.task
  cases Option.some.inj (before.symm.trans found)
  have process : Pid1ProcessFacts u.external := by
    refine ⟨(congrArg (fun k : KernelData => k.hostFacts.nestedPidNamespace) frame.kernel).trans
      inv.endpoint.pid1Process.rootNamespace,(show u.external.namespaceReaper = s.external.namespaceReaper by rw [frame.kernel]).trans
      inv.endpoint.pid1Process.reaper,⟨t,after,frame.process.trans proc,?_,frame.seccomp.trans filter⟩,?_⟩
    · simp [Task.exitWork,blocked]
    · simpa only [KernelData.process?,show u.external.processes = s.external.processes by rw [frame.kernel]] using inv.endpoint.pid1Process.group
  have safe : VM.NoKvm u.external :=
    ⟨by simpa only [opens] using inv.endpoint.noKvm.files,by rw [frame.kernel]; exact inv.endpoint.noKvm.vms⟩
  exact ⟨u,t,step,blocked,after,call,edgeFacts,quiet,process,safe,by rw [frame.kernel],reject,mem⟩

end ProvableZdr.Gate.Proof.Cleanup

import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleDelivery
import ProvableZdr.Gate.Proof.Machine.Extra.RunCopies
import ProvableZdr.Gate.Proof.Machine.Quiet.StepSafe

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- Rows used by stop preservation on a scalar return. Descriptor tables, data
backing and the clock may all be updated by the handler. -/
def ReturnFrame (k u : KernelData) : Prop :=
  u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.spaces = k.spaces ∧ u.fileSystem = k.fileSystem ∧
  u.openFiles = k.openFiles ∧ u.sockets = k.sockets ∧ u.pipes = k.pipes ∧ u.nextPidIdentity = k.nextPidIdentity ∧
  u.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace

/-- Keep the source task and memory rows while adopting the handler's open
descriptions, sockets and pipes. This lets signal delivery use these resources
even when the syscall has created a file or changed its offset. -/
def withReturnFiles (s : KernelState) (k : KernelData) : KernelState :=
  {s with external := {s.external with openFiles := k.openFiles, sockets := k.sockets, pipes := k.pipes}}

/-- Descriptor-number tables can change while every saved wait retains its
open description. The stop predicate uses the descriptions and task rows. -/
theorem stop_of_file_tables {h s} (stop : KernelStop h s) (tables) :
    KernelStop h {s with external.fileTables := tables} :=
  ⟨stop.debug,stop.issue,stop.files,stop.sockets,stop.held,stop.blocked,stop.signals,stop.exitWork,stop.ownership⟩

/-- A returning handler can change its caller's mappings while keeping executable
identities and the address spaces used by existing blocked waits. -/
theorem return_files_across_spaces {h s u tid r value answers es grown} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (returned : r.outcome = Outcome.returns value)
    (growth : KernelFrame.Grows s.external grown)
    (kernel : ReturnFrame (withReturnFiles {s with external := grown} r.kernel).external
      {r.kernel with spaces := grown.spaces})
    (exe : ∀ id, (r.kernel.space? id).bind (·.executable) = (grown.space? id).bind (·.executable))
    (peers : ∀ id (old : Task) e wait, s.external.task? id = some old → old.phase = .blocked e wait →
      r.kernel.space? old.space = grown.space? old.space)
    (seed : KernelStop h (withReturnFiles s r.kernel))
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨out,k,events⟩ := r
  cases returned
  obtain ⟨tasks,groups,_,fs,files,sockets,pipes,ident,host⟩ := kernel
  dsimp only [withReturnFiles] at tasks groups fs files sockets pipes ident host
  have unchanged := CopyGrowth.kernel_after_growth growth
  have same {α : Type} (f : KernelData → α) (keep : ∀ (sp : Std.TreeMap AddressSpaceId AddressSpace compare) (b : BackingStore),
      f {s.external with spaces := sp, backing := b} = f s.external) : f grown = f s.external :=
    (congrArg f unchanged).trans (keep _ _)
  replace tasks := tasks.trans (same KernelData.tasks (fun _ _ => rfl))
  replace groups := groups.trans (same KernelData.processes (fun _ _ => rfl))
  replace ident := ident.trans (same KernelData.nextPidIdentity (fun _ _ => rfl))
  replace host := host.trans (same (fun k => k.hostFacts.nestedPidNamespace) (fun _ _ => rfl))
  let mid : KernelState := {s with external := k}
  have atId (id) : k.task? id = s.external.task? id := by simp only [KernelData.task?,tasks]
  have atGroup (id) : k.process? id = s.external.process? id := by simp only [KernelData.process?,groups]
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true] at done_
  -- lean-x86: a restart code is a gap on both sides of the clone-restart test.
  have gapIte : ∀ (c : Prop) {_ : Decidable c} (a b),
      (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
    intro c _ a b
    by_cases hc : c <;> simp [hc]
  split at done_
  case isTrue =>
    exfalso
    repeat' (first | contradiction | exact gapIte _ _ _ done_ | split at done_)
  cases atMid : mid.external.pendingSyscall? tid
  · change (k.pendingSyscall? tid) = none at atMid
    simp [atMid] at done_
  rename_i nextCall
  have atMid' : k.pendingSyscall? tid = some nextCall := atMid
  simp only [atMid'] at done_
  obtain ⟨_,nextFound,nextPhase⟩ := pendingSyscall_lookup nextCall
  have same : nextCall.task = call.task := Option.some.inj (nextFound.symm.trans ((atId tid).trans found))
  have sameEntry : nextCall.entry = call.entry := Task.Phase.syscall.inj (nextPhase.symm.trans (same ▸ phase))
  let next := Engine.resumeSyscall mid nextCall (Engine.returnFromSyscall nextCall.entry value)
  let active := {call.task with phase := Task.Phase.user}
  have row : next.external.task? tid = some active := by simp [next,active,Engine.resumeSyscall,task?_setTask,same]
  change Engine.deliverSignals P next tid events = .next u es at done_
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have live : Files.DeliveryReady next.external := by
    refine ⟨host.trans ready.root,?_,fun id p gp => ready.actions id p ((atGroup id).symm.trans gp)⟩
    change ((mid.external.setTask tid {nextCall.task with phase := .user}).task? pid1).map _ = _
    rw [same]
    rw [task?_setTask]
    split
    · subst tid; simpa only [found,Option.map_some] using ready.init
    · change (k.task? pid1).map Task.process = _; rw [atId]; exact ready.init
  have inactive (t : Task) (atTid : next.external.task? tid = some t) : t.rseq = none := by
    cases Option.some.inj (row.symm.trans atTid)
    exact mi.childCalls.rseq tid call.task found
  let base := Resources.initial seed noStart
  let prev : Resources (withReturnFiles s k).external mid.external := base.tables tasks groups rfl rfl rfl ident
  have initial : ScheduleState (withReturnFiles s k).external next.external :=
    ⟨by
       change Resources _ (mid.external.setTask tid {nextCall.task with phase := .user})
       rw [same]
       exact prev.set tid ((atId tid).trans found) ((prev.rows tid _ ((atId tid).trans found)).active .user (.inl rfl)) rfl (fun _ mem => mem),
     by
       change saved (mid.external.setTask tid {nextCall.task with phase := .user})
       rw [same]
       exact saved_set (k := mid.external) (fun id t row => saved_of_stop stop id t ((atId id).symm.trans row)) tid active True.intro⟩
  have after := initial.delivery live inactive done_
  have changed : TaskKeeps call.task active := by
    refine ⟨rfl,rfl,?_,?_,fun h => h⟩
    · intro _ impossible; cases impossible
    · rintro _ (⟨_,impossible⟩ | ⟨_,impossible⟩) <;> cases impossible
  have activated : ChildKept mid.external next.external := by
    change ChildKept _ (mid.external.setTask tid {nextCall.task with phase := .user})
    rw [same]; exact ChildKept.setTask_here active ((atId tid).trans found) changed
  have kept := activated.trans (ChildKept.default_delivery live done_)
  have area := KernelFrame.delivery_storage live inactive done_
  have debug : Machine.debugPending u = false := by
    have clear := saved_of_stop stop _ _ found
    rw [phase] at clear
    apply (delivery_debug live done_).trans
    change Machine.debugPending ((Engine.returnFromSyscall nextCall.entry value).installUser mid) = false
    rw [sameEntry]
    exact clear
  have executable (id) := (kept.exe id).trans (show (mid.external.space? id).bind (·.executable) = (s.external.space? id).bind (·.executable) by
    change (k.space? id).bind (·.executable) = _
    exact (exe id).trans (growth.quiet.exe id))
  apply after.resources.stop_at seed executable (debug_of_saved after.saved (fun _ _ _ _ _ => debug))
    (fun _ _ _ hit entry => issue_of_task_rows stop _ _ (fun id new seen => by
      obtain ⟨before,was,frame⟩ := kept.tasks id new seen
      exact ⟨before,(atId id).symm.trans was,frame⟩) hit entry)
  intro id old new e wait found _ blocked _ space _ _ args
  have eq : u.external.space? new.space = grown.space? old.space := by
    rw [← space]
    exact (congrArg (fun spaces => spaces.get? old.space) area.spaces).trans (peers id old e wait found blocked)
  have disk := (congrArg KernelData.fileSystem area.fields).trans fs
  exact waitArgs_of_space (s := {s with external := grown}) eq disk (CopyGrowth.waitArgs_after_growth growth args)

/-- Completion of a scalar reply transports the handler's file facts through
signal delivery. The issuing entry still comes from the actual edge source. -/
theorem return_files_step {h s u tid r value answers es grown} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (returned : r.outcome = Outcome.returns value)
    (growth : KernelFrame.Grows s.external grown)
    (kernel : ReturnFrame (withReturnFiles {s with external := grown} r.kernel).external r.kernel)
    (seed : KernelStop h (withReturnFiles s r.kernel))
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨tasks,groups,spaces,fs,files,sockets,pipes,ident,host⟩ := kernel
  apply return_files_across_spaces stop mi noStart call returned growth
    ⟨tasks,groups,rfl,fs,files,sockets,pipes,ident,host⟩ _ _ seed done_
  · intro id
    simp only [KernelData.space?, spaces]
    rfl
  · intro id old e wait found blocked
    exact congrArg (fun m => m.get? old.space) spaces

/-- Returning handlers that leave the resource tables in place use the stop
facts from the source directly. -/
theorem return_grown_step {h s u tid r value answers es grown} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (returned : r.outcome = Outcome.returns value)
    (growth : KernelFrame.Grows s.external grown) (kernel : ReturnFrame grown r.kernel)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨tasks,groups,spaces,fs,files,sockets,pipes,ident,host⟩ := kernel
  have eq := CopyGrowth.kernel_after_growth growth
  have fileAt := files.trans (congrArg KernelData.openFiles eq)
  have socketAt := sockets.trans (congrArg KernelData.sockets eq)
  have pipeAt := pipes.trans (congrArg KernelData.pipes eq)
  apply return_files_step stop mi noStart call returned growth
    ⟨tasks,groups,spaces,fs,rfl,rfl,rfl,ident,host⟩ _ done_
  simpa only [withReturnFiles,fileAt,socketAt,pipeAt] using stop

/-- If the mappings are already in place, the return uses the original address spaces. -/
theorem return_frame_step {h s u tid r value answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (returned : r.outcome = Outcome.returns value)
    (kernel : ReturnFrame s.external r.kernel)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u :=
  return_grown_step stop mi noStart call returned .refl kernel done_

/-- A scalar return consumes the saved entry. The signal scan can also dequeue a pending signal
or start group exit before control returns to the user. -/
theorem return_memory_step {h s u tid r value answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (returned : r.outcome = Outcome.returns value)
    (kernel : r.kernel = {s.external with backing := r.kernel.backing,time := r.kernel.time})
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u :=
  return_frame_step stop mi noStart call returned (by rw [kernel]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) done_

theorem return_step {h s u tid r value answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (returned : r.outcome = Outcome.returns value) (kernel : r.kernel = s.external)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u :=
  return_memory_step stop mi noStart call returned (by rw [kernel]) done_

end ProvableZdr.Gate.Proof.Extra.KernelStop

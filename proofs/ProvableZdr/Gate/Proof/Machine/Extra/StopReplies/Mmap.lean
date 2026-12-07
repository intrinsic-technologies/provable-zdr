import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.MmapTables
import ProvableZdr.Gate.Proof.Machine.Extra.ReturnStep
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.MmapReply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

private theorem checked_ranges {s u : KernelState} {t v : Task} {id e w}
    (old : waitArgs s id t e w)
    (clean : ∀ ac addr len, u.external.pastEndStop? v.space ac addr len = none) :
    waitArgs u id v e w := by
  have move {ac bs done remaining} (p : copyRanges s.external t ac bs done remaining) :
      copyRanges u.external v ac bs done remaining :=
    ⟨p.1, fun _ _ _ _ _ => clean ..⟩
  cases w <;> first | exact old | exact move old | skip
  case socket sw =>
    cases sw <;> first | exact old | skip
    rename_i vs
    cases vs <;> first | exact old | exact move old | exact ⟨move old.1, old.2⟩

private theorem parent_ranges {k : KernelData} (parent : ParentBssValid k)
    {u : KernelData} (spaces : u.spaces = k.spaces) (ac : AddressSpace.Access) (addr len : Nat) :
    u.pastEndStop? ⟨0⟩ ac addr len = none := by
  cases vm : u.space? ⟨0⟩ with
  | none => simp [KernelData.pastEndStop?,vm]
  | some sp =>
    have original : k.space? ⟨0⟩ = some sp := by simpa only [KernelData.space?,spaces] using vm
    simp only [KernelData.pastEndStop?,vm]
    generalize consumed : sp.accessiblePrefix u.backing ac addr len = n
    by_cases short : n < len
    · cases hit : sp.mappingAt? (addr+n) with
      | none => simp [consumed,short,hit,guard,bind,Option.bind,pure,Pure.pure]
      | some m =>
        have plain := ParentBssValid.mapping_noFile (parent.noFileRegions sp original) hit
        simp [consumed,short,hit,KernelData.pastEndMayBeMapped,plain,guard,bind,Option.bind,pure,Pure.pure,failure,Alternative.failure]
    · simp [consumed,short,guard,bind,Option.bind,pure,Pure.pure,failure,Alternative.failure]

/-- The only possible blocked peer of the child is PID 1. Its regions continue to be
file-free after the mmap handler, including the file synchronization and driver sweep. -/
theorem step {h s u tid answers es r}
    (stop : KernelStop h s) (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external 9 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  have off : s.external.current ≠ some pid1 := fun hit => child (Option.some.inj (cur.symm.trans hit))
  have post := (PrefixSyscalls.mmap (P := fun _ => False) pk (.inl off) ran).1.prefixData pk
  have shape := tables mi.pid1.noKvm ran
  unfold Tables at shape
  have tasks := congrArg KernelData.tasks shape
  have groups := congrArg KernelData.processes shape
  have atId (id) : r.kernel.task? id = s.external.task? id := by simp only [KernelData.task?,tasks]
  obtain ⟨v,_,_,_,_,returned,_,_⟩ := Files.dispatch_return
    (body := fun raw => Memory.Mmap.execute (.decode raw)) (nr := 9) rfl ran
  obtain ⟨later,_,row,_,delivered⟩ := completeSyscall_return_delivery returned done_
  let mid : KernelState := {s with external := r.kernel}
  let next := Engine.resumeSyscall mid later (Engine.returnFromSyscall later.entry v)
  change Engine.deliverSignals P next tid r.events = .next u es at delivered
  obtain ⟨_,laterRow,laterPhase⟩ := pendingSyscall_lookup later
  have same : later.task = call.task := Option.some.inj (laterRow.symm.trans ((atId tid).trans found))
  have entry : later.entry = call.entry := Task.Phase.syscall.inj (laterPhase.symm.trans (same ▸ phase))
  have machineReady := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have ready : Files.DeliveryReady next.external := by
    refine ⟨(congrArg (fun k : KernelData => k.hostFacts.nestedPidNamespace) shape).trans machineReady.root,?_,?_⟩
    · change ((r.kernel.setTask tid {later.task with phase := .user}).task? pid1).map Task.process = _
      rw [task?_setTask,ite_eq_right child, atId]
      exact machineReady.init
    · intro id p seen
      change r.kernel.process? id = some p at seen
      exact machineReady.actions id p (by simpa only [KernelData.process?,groups] using seen)
  have inactive : ∀ t, next.external.task? tid = some t → t.rseq = none := by
    intro t hit
    cases Option.some.inj (row.symm.trans hit)
    exact same ▸ mi.childCalls.rseq tid call.task found
  have before : ScheduleState s.external r.kernel :=
    ⟨(Resources.initial stop pk.noStarting).tables tasks groups (by rw [shape])
      (by rw [shape]) (by rw [shape]) rfl,
     saved_tables (saved_of_stop stop) tasks⟩
  have resumed : ScheduleState s.external next.external := before.install laterRow
  have after := resumed.delivery ready inactive delivered
  have changed : TaskKeeps later.task {later.task with phase := .user} := by
    refine ⟨rfl,rfl,?_,?_,fun h => h⟩
    · intro _ impossible; cases impossible
    · rintro _ (⟨_,impossible⟩ | ⟨_,impossible⟩) <;> cases impossible
  have kept := (ChildKept.setTask_here _ laterRow changed).trans (ChildKept.default_delivery ready delivered)
  have clear : Machine.debugPending u = false := by
    apply (delivery_debug ready delivered).trans
    change Machine.debugPending ((Engine.returnFromSyscall later.entry v).installUser mid) = false
    rw [entry]
    have debug := saved_of_stop stop _ _ found
    rw [phase] at debug
    exact debug
  apply after.resources.stop stop
    (fun id => (kept.exe id).trans ((Handlers.mmap ran).1.replied.exe id))
    (debug_of_saved after.saved (fun _ _ _ _ _ => clear))
    (fun _ _ _ hit en => issue_of_task_rows stop _ _ (fun id t seen => by
      obtain ⟨old,was,frame⟩ := kept.tasks id t seen
      exact ⟨old,(atId id).symm.trans was,frame⟩) hit en)
  intro id old new e wait seen _ blocked _ space _ _ args
  rcases (KernelFrame.childApart mi found child).2.1 id old seen with rfl | rfl
  · cases Option.some.inj (found.symm.trans seen)
    rw [phase] at blocked
    cases blocked
  · apply checked_ranges args
    rw [← space,pk.bssValid.pid1Space old seen]
    exact parent_ranges post.bssValid (KernelFrame.delivery_storage ready inactive delivered).spaces

end ProvableZdr.Gate.Proof.Extra.KernelStop.MmapReply


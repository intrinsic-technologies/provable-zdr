import ProvableZdr.Gate.Proof.Machine.Extra.CallerEdit
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Files.Dispatch

/-! Returning handlers that edit only their caller's row, process accounting or limits,
the clocks and the caller's bytes: clock_gettime and prlimit64. Every blocked peer keeps
its saved ranges. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions.KernelKeeps

/-- The kernel facts kept by a handler that edits only its caller's row, process
accounting, clocks and the bytes of the caller's space. -/
structure CallerFrame (base : KernelData) (tid : Tid) (old : Task) (k : KernelData) : Prop where
  same : strip k = strip base
  row : ∃ edited, TaskEdit old edited ∧ ∀ id, k.task? id = (base.setTask tid edited).task? id
  groups : GroupsKept base k
  exe : ∀ id, (k.space? id).bind (·.executable) = (base.space? id).bind (·.executable)
  peers : ∀ peer, old.space ≠ peer → k.space? peer = base.space? peer

namespace CallerFrame

theorem refl {base : KernelData} {tid old} (found : base.task? tid = some old) : CallerFrame base tid old base := by
  refine ⟨rfl,⟨old,TaskEdit.refl old,fun id => ?_⟩,GroupsKept.refl _,fun _ => rfl,fun _ _ => rfl⟩
  rw [task?_setTask]
  split
  · rename_i same; subst same; exact found
  · rfl

theorem time {base tid old k} (frame : CallerFrame base tid old k) (t : TimeState) :
    CallerFrame base tid old {k with time := t} :=
  ⟨frame.same,frame.row,frame.groups,frame.exe,frame.peers⟩

theorem modify {base tid old k} (frame : CallerFrame base tid old k) (pid : ProcessId) (f : Process → Process)
    (pending : ∀ p, (f p).sharedPending = p.sharedPending) (actions : ∀ p, (f p).signalActions = p.signalActions) :
    CallerFrame base tid old (k.modifyProcess pid f) :=
  ⟨frame.same,frame.row,frame.groups.modify pid f pending actions,frame.exe,frame.peers⟩

theorem current {base tid old k} (frame : CallerFrame base tid old k) (cur : base.current = some tid) :
    k.current = some tid := by
  have := congrArg KernelData.current frame.same
  exact this.trans cur

theorem setCurrent {base tid old k id task} (frame : CallerFrame base tid old k) (cur : base.current = some tid)
    (selected : k.current = some id) (found : k.task? id = some task) (g : Task → Task)
    (keep : ∀ t, TaskEdit t (g t)) : CallerFrame base tid old (k.setTask id (g task)) := by
  obtain rfl : id = tid := Option.some.inj (selected.symm.trans (frame.current cur))
  obtain ⟨edited,edit,rows⟩ := frame.row
  have was : task = edited := by
    have := (found.symm.trans (rows id))
    rw [task?_setTask] at this
    simpa using this
  subst was
  refine ⟨frame.same,⟨g task,edit.trans (keep task),fun q => ?_⟩,frame.groups,frame.exe,frame.peers⟩
  rw [task?_setTask,task?_setTask]
  split
  · rfl
  · rename_i other
    have := rows q
    rw [task?_setTask] at this
    simpa [other] using this

private theorem cow_pages_other (k : KernelData) {sid peer : AddressSpaceId} (apart : sid ≠ peer)
    (address len : Nat) : (k.copyFilePages sid address len).space? peer = k.space? peer := by
  have one (k : KernelData) (page : Nat) : ((k.copyFilePage sid page).getD k).space? peer = k.space? peer := by
    cases copied : k.copyFilePage sid page with
    | none => rfl
    | some u =>
      unfold KernelData.copyFilePage at copied
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
      obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copied
      simp [KernelData.modifySpace,KernelData.space?,Std.TreeMap.getElem?_modify,apart]
  have go (k : KernelData) (page n : Nat) :
      (KernelData.copyFilePages.go sid k page n).space? peer = k.space? peer := by
    induction n generalizing k page with
    | zero => rfl
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | exact (ih _ _).trans (one _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

theorem copy {base tid old k next addr bytes} (frame : CallerFrame base tid old k) (cur : base.current = some tid)
    (copied : KernelData.copyToUser k addr bytes = some next) : CallerFrame base tid old next := by
  obtain ⟨edited,edit,rows⟩ := frame.row
  have selected := frame.current cur
  have exe := Quiet.copy copied
  have peersOf : ∀ peer, old.space ≠ peer → next.space? peer = k.space? peer := by
    intro peer different
    unfold KernelData.copyToUser at copied
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
    obtain ⟨t,found,_,_,_,_,rfl⟩ := copied
    have atTid : k.task? tid = some t := by
      simpa only [KernelData.currentTask?,selected,Option.bind_some] using found
    have : t = edited := by
      have := atTid.symm.trans (rows tid)
      simpa [task?_setTask] using this
    subst this
    exact cow_pages_other k (edit.space ▸ different) addr bytes.length
  cases Procs.MemoryFrame.copy copied
  exact ⟨frame.same,⟨edited,edit,rows⟩,frame.groups,fun id => (exe.exe id).trans (frame.exe id),
    fun peer different => (peersOf peer different).trans (frame.peers peer different)⟩

theorem noKvm {base tid old k s} (frame : CallerFrame base tid old k) (growth : KernelFrame.Grows s base)
    (clean : VM.NoKvm s) : VM.NoKvm k := by
  have grew := CopyGrowth.kernel_after_growth growth
  have files : k.openFiles = s.openFiles := by
    have a := congrArg KernelData.openFiles frame.same
    have b := congrArg KernelData.openFiles grew
    exact a.trans b
  have kvm : k.drivers.kvm = s.drivers.kvm := by
    have a := congrArg (fun k : KernelData => k.drivers.kvm) frame.same
    have b := congrArg (fun k : KernelData => k.drivers.kvm) grew
    exact a.trans b
  exact ⟨by rw [files]; exact clean.files,by rw [kvm]; exact clean.vms⟩

end CallerFrame

private theorem read_clock (id : Nat) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
  have proc : Walk.Reads getProcess := by unfold getProcess; repeat' reads_step
  repeat' first | with_reducible exact proc | with_reducible exact Walk.Reads.current | with_reducible exact Walk.Reads.task | reads_step

theorem clock_frame {base tid old} (cur : base.current = some tid) (args : Time.ClockGettime.Arguments) :
    Files.WriteActions.KernelKeeps (CallerFrame base tid old) (Time.ClockGettime.execute args) := by
  have readTime (clock : Clock) : Files.WriteActions.KernelKeeps (CallerFrame base tid old) (Time.readTime clock) := by
    intro ctx last v h ran
    obtain ⟨time, kernel⟩ := Contracts.Sink.read_time_kernel ran
    exact kernel ▸ h.time time
  have write (addr bytes full) : Files.WriteActions.KernelKeeps (CallerFrame base tid old)
      (writeUserBytes addr bytes full) := by
    intro ctx last ok h ran
    rcases ForkHistory.writeUserBytes_effect ran with ⟨_,same⟩ | ⟨_,_,copied,_⟩
    · exact same ▸ h
    · exact h.copy cur copied
  have clockRead (id : Nat) : Files.WriteActions.KernelKeeps (CallerFrame base tid old)
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) :=
    fun h ran => read_clock id ran ▸ h
  have accounting (pid : ProcessId) (f : Process → Process)
      (pending : ∀ p, (f p).sharedPending = p.sharedPending)
      (actions : ∀ p, (f p).signalActions = p.signalActions) :
      Files.WriteActions.KernelKeeps (CallerFrame base tid old) (modifyKernel fun k => k.modifyProcess pid f) := by
    rintro _ _ _ h ⟨⟩; exact h.modify pid f pending actions
  have sample (v : Option Nat) : Files.WriteActions.KernelKeeps (CallerFrame base tid old)
      (modifyCurrentTask fun t => {t with processCpuSample := v}) := by
    intro ctx last u h ran
    obtain ⟨id,task,selected,found,kernel⟩ := run_modifyCurrentTask ran
    exact kernel ▸ h.setCurrent cur selected found (fun t => {t with processCpuSample := v})
      (fun _ => ⟨rfl,rfl,fun _ m => m,rfl,rfl,rfl⟩)
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`.
  have choice (cl : Clock) : Files.WriteActions.KernelKeeps (CallerFrame base tid old)
      (Time.ClockGettime.Choice.read cl) := by
    have discardAnswer : Files.WriteActions.KernelKeeps (CallerFrame base tid old)
        (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply readTime
      | with_reducible exact Files.WriteActions.KernelKeeps.peekError
      | exact discardAnswer
      | ((try dsimp only) <;> first
        | with_reducible exact getState
        | with_reducible exact answer
        | with_reducible apply ret
        | with_reducible apply stop
        | with_reducible apply branch
        | with_reducible refine seq ?_ (fun _ => ?_)
        | split)
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readTime
    | with_reducible apply choice
    | with_reducible apply clockRead
    | with_reducible apply write
    | with_reducible exact sample _
    | (with_reducible apply accounting <;> intro <;> rfl)
    | ((try dsimp only) <;> first
      | with_reducible exact task
      | with_reducible exact process
      | with_reducible exact getState
      | with_reducible exact answer
      | with_reducible apply ret
      | with_reducible apply stop
      | with_reducible apply branch
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split)

/-- A returning handler whose body keeps `CallerFrame` from every selected source kernel. -/
theorem caller_reply_of_frame {h s u w tid answers es r nr} {body : RawArguments → SysM (BitVec 64)}
    (inv : Invariant installed h s w) (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (which : catalog.lookup nr = some (Handler.returning fun raw => growingStacks (body raw)))
    (keeps : ∀ base, base.current = some tid →
      Files.WriteActions.KernelKeeps (CallerFrame base tid call.task) (body (Engine.syscallArguments call.entry.context)))
    (ran : Syscalls.execute s.external nr (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨current,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨v,mid,space,post,acted,returned,sweep,final⟩ := Files.dispatch_return which ran
  have kept : ∃ grown, KernelFrame.Grows s.external grown ∧ CallerFrame grown tid call.task mid.kernel := by
    apply KernelFrame.stack_retries (Q := fun _ k => ∃ grown, KernelFrame.Grows s.external grown ∧
      CallerFrame grown tid call.task k) _ acted
    intro c last _ growth run
    have grew := CopyGrowth.kernel_after_growth growth
    have cur : c.kernel.current = some tid := by
      have := congrArg KernelData.current grew; exact this.trans current
    have row : c.kernel.task? tid = some call.task := by
      have := congrArg (fun k => k.task? tid) grew; exact this.trans found
    exact ⟨_,growth,keeps _ cur (CallerFrame.refl row) run⟩
  obtain ⟨grown,growth,frame⟩ := kept
  have clean := frame.noKvm growth mi.pid1.noKvm
  change Kvm.releaseUnheld space mid = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  have grew := CopyGrowth.kernel_after_growth growth
  obtain ⟨out,kernel,events⟩ := r
  cases returned
  cases final
  obtain ⟨edited,edit,rows⟩ := frame.row
  have stripGrown : strip grown = strip s.external := by
    rw [grew]; rfl
  have taskGrown (id) : grown.task? id = s.external.task? id := by
    have := congrArg (fun k => k.task? id) grew; exact this
  have procGrown (id) : grown.process? id = s.external.process? id := by
    have := congrArg (fun k => k.process? id) grew; exact this
  have groupsGrown : GroupsKept s.external grown :=
    fun pid p hit => ⟨p,(procGrown pid).symm.trans hit,rfl,rfl⟩
  apply caller_frame_return inv stop mi noStart current found phase edit growth
    (frame.same.trans stripGrown) _ (groupsGrown.trans frame.groups) frame.exe frame.peers finish
  intro id
  rw [rows id,task?_setTask,task?_setTask,taskGrown]

/-- clock_gettime returns after editing its caller's CPU sample, its process's
CPU accounting, the clock observations and the caller's timespec bytes. -/
theorem clock_reply_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 228 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u :=
  caller_reply_of_frame (body := fun raw => Time.ClockGettime.execute (Time.ClockGettime.Arguments.decode raw))
    inv stop mi noStart call rfl (fun _ cur => clock_frame cur _) ran finish

/-- prlimit64 may replace a resource limit of a process row and copies the old limit
to the caller. Process limits are outside the stop field. -/
theorem limit_reply_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 302 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u :=
  caller_reply_of_frame (body := fun raw => Prlimit64.execute (Prlimit64.Arguments.decode raw))
    inv stop mi noStart call rfl
    (fun _ cur => KernelFrame.prlimit_body (fun copied h => h.copy cur copied)
      (fun _ pid _ _ h => h.modify pid _ (fun _ => rfl) (fun _ => rfl)) _) ran finish

/-- The engine is the only caller of arch_prctl, and its measured call sets the FS base. -/
theorem arch_startup {s : KernelState} {tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 158) :
    StartupControl call.entry := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have engine : childExecutable s tid = some 4 := by
    refine Classical.byContradiction (fun gate => ?_)
    have listed := (mi.childCalls.gate.pending tid child call gate).allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have args := (mi.childCalls.engine.pending tid child call engine).1.args
  rw [number] at args
  change (raw.arg1 == Llama2c.ARCH_SET_FS) = true at args
  exact .inr ⟨number, congrArg (BitVec.setWidth 32) (eq_of_beq args)⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop

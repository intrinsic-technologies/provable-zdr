import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.MmapNsm
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.ReadReturns

/-! # Boot ledger: a `read` of a regular file keeps the NSM log

`file_keeps`: the regular-file `read` body keeps the NSM log and the task map (it copies to user
memory and moves the file offset). `read_reply_nsm`: an accepted PID-1 `read` reply on a table
whose descriptors all select regular files keeps the NSM log. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt Transfers
open Files.WriteActions

namespace K2a

/-- The NSM log and the task map, as a kernel property. -/
abbrev LogTasks (N : Array (List UInt8)) (T : Std.TreeMap Tid LinuxUser.Task compare)
    (k : KernelData) : Prop :=
  k.drivers.nsmRequests = N ∧ k.tasks = T

theorem keeps_map {base : KernelData → Prop} {α β} (f : α → β) {act : SysM α}
    (one : KernelKeeps base act) : KernelKeeps base (f <$> act) := by
  intro ctx next value pre ok
  rw [StateT.run_map] at ok
  cases ran : act.run ctx with
  | error err => rw [ran] at ok; cases ok
  | ok p => obtain ⟨v, mid⟩ := p; rw [ran] at ok; cases ok; exact one pre ran

local macro "keeps_step" : tactic => `(tactic| (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;>
  (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.succeeds
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible apply keeps_map
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

section
open LinuxUser.Syscalls.Files
variable {base : KernelData → Prop}

theorem gap_keeps (call md) : KernelKeeps base (gapOnDeviceNodeOrDevtmpfsFile call md) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' keeps_step

theorem destination_keeps {k ctx} (r : ReadRegularContext k ctx) :
    KernelKeeps base r.checkDestination := by
  unfold ReadRegularContext.checkDestination
  repeat' keeps_step

theorem choice_keeps (call pos k ctx r) : KernelKeeps base (readTransferChoice call pos k ctx r) := by
  unfold readTransferChoice
  repeat' keeps_step

-- lean-x86: `Read.executeFile` gaps on an `O_DIRECT` transfer before the target split.
theorem direct_keeps {k table} (call) (file : FileContext k table) :
    KernelKeeps base (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' keeps_step

end

local macro "fileEffect" : tactic => do
  let e := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Files.Read.Targets
    `LinuxUser.Syscalls.Files.Read.FileTarget.effect)
  return ← `(tactic| unfold $e)

open LinuxUser.Syscalls.Files in
theorem effect_keeps {k : KernelData} {table : FileTable} (ctx : Read.FileTarget.Context k table)
    (choice) {N T} (base : LogTasks N T k) :
    KernelKeeps (LogTasks N T) (Read.effect k (.file ctx) choice) := by
  unfold Read.effect
  dsimp only
  fileEffect
  repeat' first
    | keeps_step
  all_goals
    apply KernelKeeps.effect
    rename_i copied
    have frame := Procs.MemoryFrame.copy copied
    cases frame
    first
    | exact base
    | simp only [Syscalls.Effect.returning, KernelData.setOpenFileOffset]
      repeat' first | exact base | split

open LinuxUser.Syscalls.Files in
theorem file_keeps {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    (space buffer count) {N T} (base : LogTasks N T k) :
    KernelKeeps (LogTasks N T) (Read.executeFile d space buffer count) := by
  unfold Read.executeFile
  repeat' first
    | with_reducible apply gap_keeps
    | with_reducible apply destination_keeps
    | with_reducible apply choice_keeps
    | with_reducible apply direct_keeps
    | keeps_step
  all_goals exact effect_keeps _ _ base

open LinuxUser.Syscalls.Files in
theorem checkRead_keeps {base : KernelData → Prop} {k table} (call) (d : DescriptorContext k table)
    (buffer count) : KernelKeeps base (checkRead call d buffer count) := by
  unfold checkRead transferSupport
  repeat' keeps_step

open LinuxUser.Syscalls.Files in
theorem read_body_keeps {ctx last : Context} {out} (args : Read.Arguments) {N T}
    (targets : FileTargets ctx.kernel) (base : LogTasks N T ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out, last)) : LogTasks N T last.kernel := by
  unfold Read.execute at ran
  have afterState := run_get_bind ran
  dsimp only at afterState
  obtain ⟨table, space, desc, mid, tabled, unchanged, tail⟩ := front afterState
  have baseMid : LogTasks N T mid.kernel := by rw [unchanged]; exact base
  cases desc with
  | none => exact KernelKeeps.ret _ baseMid tail
  | some d =>
    obtain ⟨x, target⟩ := targets table d.descriptor d.entry d.openFile tabled d.descriptorPresent
      d.openFilePresent
    obtain ⟨access, m, checked, transfer⟩ := run_bind_ok tail
    have baseM : LogTasks N T m.kernel := checkRead_keeps _ _ _ _ baseMid checked
    cases access with
    | error fail => exact KernelKeeps.ret _ baseM transfer
    | ok good =>
      dsimp only at transfer
      unfold FileOperations.read at transfer
      split at transfer <;> first
        | exact file_keeps _ _ _ _ base baseM transfer
        | (rename_i other; rw [target] at other; cases other)

/-- A dispatched handler's outcome, with the NSM log and the task map of the result: the driver
sweep on a return keeps both. -/
theorem dispatch_logTasks {k nr raw answers cpu r body}
    (route : catalog.lookup nr = some body)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    ∃ last, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (r.outcome,last) ∧
      r.kernel.drivers.nsmRequests = last.kernel.drivers.nsmRequests ∧ r.kernel.tasks = last.kernel.tasks := by
  unfold Syscalls.execute at ran
  rw [route] at ran
  unfold runOutcome at ran
  dsimp only [bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair run
  obtain ⟨out,after⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at run
  obtain ⟨value,mid,handler,finish⟩ := Files.sysm_bind_ok run
  cases value <;> dsimp only at finish <;> try (cases finish; exact ⟨_,handler,rfl,rfl⟩)
  obtain ⟨task,next,getTask,sweep⟩ := Files.sysm_bind_ok finish
  obtain ⟨⟨⟩,last,release,done_⟩ := Files.sysm_bind_ok sweep
  cases done_
  have same : next = mid := by
    unfold getCurrentTask at getTask
    rw [StateT.run_bind,StateT.run_get,pure_bind] at getTask
    split at getTask <;> cases getTask
    rfl
  subst next
  exact ⟨_, handler, congrArg Prod.fst
    ((privconst% ProvableZdr.Gate.Contracts.Cleanup.OpenNsm ProvableZdr.Gate.Proof.Cleanup.OpenLog.driver_logOf) release),
    Files.driver_tasks release⟩

theorem grow_logTasks {N T} {k : KernelData} (old : LogTasks N T k) (id start count pm kind) :
    LogTasks N T (StackGrowth.grow k id start count pm kind) := by
  unfold StackGrowth.grow
  split <;> exact old

open LinuxUser.Syscalls.Files in
/-- A PID-1 `read` reply on a table whose descriptors all select regular files keeps the NSM
log. -/
theorem read_reply_nsm {h s w u answers es c} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (targets : FileTargets s.external) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨res, dispatch, complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at dispatch
  have which : catalog.lookup 0 = some (fun raw => growingStacks (Read.execute (.decode raw))) := rfl
  obtain ⟨last, run, nsm, tasks⟩ := dispatch_logTasks which dispatch
  have kept : LogTasks s.external.drivers.nsmRequests s.external.tasks last.kernel :=
    growing_stacks_post (Read.execute (.decode c.args))
      (fun k => LogTasks s.external.drivers.nsmRequests s.external.tasks k ∧ FileTargets k)
      (fun _ k => LogTasks s.external.drivers.nsmRequests s.external.tasks k)
      (fun _ _ _ b body => read_body_keeps _ b.2 b.1 body)
      (fun k id st n pm kind old => ⟨grow_logTasks old.1 id st n pm kind, old.2.grow id st n pm kind⟩)
      (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) ⟨⟨rfl, rfl⟩, targets⟩ run
  obtain ⟨v, out⟩ := read_returns targets dispatch
  have quiet : ∀ t, res.kernel.task? pid1 = some t → t.signalPending = false := fun _ got =>
    inv.endpoint.pid1Quiet.not_pending (by
      simpa only [KernelData.task?, tasks, kept.2] using got)
  exact (Cleanup.completed_reply_value out quiet complete).2.2.2.trans (nsm.trans kept.1)

end K2a
end ProvableZdr.Gate.Proof.Boot

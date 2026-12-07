import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeCopy
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Machine.ParentReadFirst
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.Fields.Procs

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs
open Contracts Contracts.Wire Pid1OpenSites.Launch

private def NoExit (op : SysM Syscalls.Outcome) : Prop :=
  ∀ (ctx last : Context), op.run ctx ≠ .ok (.exits,last)

private theorem NoExit.bind {α : Type} (before : SysM α) {tail : α → SysM Syscalls.Outcome}
    (keep : ∀ a, NoExit (tail a)) : NoExit (before >>= tail) := by
  intro ctx last ran
  obtain ⟨a,mid,_,rest⟩ := Contracts.Attempt.run_bind_ok ran
  exact keep a mid last rest

private theorem NoExit.block (w : Wait) : NoExit (block w) := by
  intro ctx last ran
  exact Syscalls.Outcome.noConfusion (Contracts.Attempt.block_run_frame ran).1

private theorem NoExit.returns (v : BitVec 64) : NoExit (pure (.returns v)) := by
  intro ctx last ran
  cases ran

private theorem NoExit.stop (err : Stop) : NoExit (throw err) := by intro ctx last ran; contradiction

local macro "no_exit_step" : tactic => `(tactic| first
  | with_reducible apply NoExit.returns
  | with_reducible apply NoExit.stop
  | with_reducible apply NoExit.block
  | with_reducible refine NoExit.bind _ (fun _ => ?_)
  | dsimp only
  | split)

private theorem pipe_noExit (file opened id addr count) : NoExit (Pipe.read file opened id addr count) := by
  have pass (buffers n first) : NoExit
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers n first) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
    repeat' no_exit_step
  unfold Pipe.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply pass | no_exit_step

private theorem pipe_body_noExit {ctx last : Context} (args : Read.Arguments)
    (pipe : Nsm.PipeFd args.descriptor.toNat ctx.kernel) :
    (Read.execute args).run ctx ≠ .ok (.exits,last) := by
  intro run
  unfold Read.execute at run
  have tail := Transfers.run_get_bind run
  dsimp only at tail
  obtain ⟨table,c1,look,tail⟩ := Attempt.run_bind_ok tail
  obtain ⟨rfl,tab⟩ := Transfers.run_getFileTable look
  obtain ⟨space,c2,_,tail⟩ := Attempt.run_bind_ok tail
  obtain ⟨choice,c3,fdRun,tail⟩ := Attempt.run_bind_ok tail
  cases choice with
  | none => cases tail
  | some d =>
    have fd := Transfers.run_descriptorContext fdRun
    obtain ⟨p,target⟩ := pipe table d.entry d.openFile tab (fd ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at tail
    obtain ⟨check,mid,_,tail⟩ := Attempt.run_bind_ok tail
    cases check with
    | error _ => cases tail
    | ok access =>
      change (FileOperations.read d space args.buffer args.count access).run mid = .ok (.exits,last) at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | (rename_i alternative; rw [target] at alternative; contradiction)
        | exact pipe_noExit _ _ _ _ _ mid last tail
        | contradiction

/-- Stack growth preserves the descriptor lookup and PID 1's kernel task. An unheld driver
release preserves the positive read's kernel on the reached no-KVM path. -/
theorem read_dispatch_copy {k : KernelData} {raw answers cpu r} (pipe : Nsm.PipeFd (raw.arg1.setWidth 32).toNat k)
    (safe : VM.NoKvm k) (dispatch : Syscalls.execute k 0 raw answers cpu = .ok r) :
    r.outcome ≠ .exits ∧ ∀ v, r.outcome = .returns v → 0 < v.toInt →
      raw.arg2.toNat + raw.arg3.toNat ≤ AddressSpace.userAddressLimit ∧
      PipeReadback raw.arg2 raw.arg3.toNat k r.kernel v ∧ r.kernel.tasks = k.tasks := by
  have route : catalog.lookup 0 = some (fun raw => growingStacks (Read.execute (.decode raw))) := rfl
  obtain ⟨last,body,_,_,sweep⟩ := Cleanup.OpenEvents.dispatch_outcome_release route dispatch
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  have state {start : Context} (g : KernelFrame.Grows k start.kernel) :
      Nsm.PipeFd (raw.arg1.setWidth 32).toNat start.kernel ∧ VM.NoKvm start.kernel ∧
      start.kernel.currentTask? = k.currentTask? ∧ start.kernel.tasks = k.tasks := by
    apply g.induct_state (A := fun u => Nsm.PipeFd (raw.arg1.setWidth 32).toNat u ∧ VM.NoKvm u ∧
      u.currentTask? = k.currentTask? ∧ u.tasks = k.tasks) ⟨pipe,safe,rfl,rfl⟩
    intro mid id n m reg hit old
    unfold StackGrowth.grow
    split <;> exact ⟨old.1,⟨old.2.1.files,old.2.1.vms⟩,old.2.2⟩
  constructor
  · apply KernelFrame.stack_retries (ctx := ctx) (Q := fun out _ => out ≠ .exits) _ body
    intro start next out grows actual exit
    rw [exit] at actual
    exact pipe_body_noExit (.decode raw) (state grows).1 actual
  · intro v out pos
    have result := KernelFrame.stack_retries (ctx := ctx)
      (Q := fun out u => out = .returns v →
        raw.arg2.toNat + raw.arg3.toNat ≤ AddressSpace.userAddressLimit ∧
        PipeReadback raw.arg2 raw.arg3.toNat k u v ∧ u.tasks = k.tasks ∧ VM.NoKvm u) (by
          intro c mid outcome grows actual ret
          rw [ret] at actual
          obtain ⟨pipes,clean,cur,tasks⟩ := state grows
          obtain ⟨range,⟨bound,back⟩,same,nokvm⟩ := read_body_positive (.decode raw) pipes pos actual
          exact ⟨range,⟨bound,fun t found => back t (cur ▸ found)⟩,same.trans tasks,nokvm clean⟩) body out
    rw [sweep result.2.2.2]
    exact ⟨result.1,result.2.1,result.2.2.1⟩

/-- Even an empty read has a trace memory observation at any address in the live parent's space. -/
theorem empty_returned {e : Edge} {c : Call} (process : Pid1ProcessFacts e.after.external)
    (valid : e.after.external.tasksValid = true) (who : c.tid = pid1) (zero : c.result = some 0) :
    returnedBytes e c c.args.arg2 = some ByteArray.empty := by
  obtain ⟨t,found,_,alive,_⟩ := process.task
  obtain ⟨space,atSpace⟩ := (KernelFrame.task_resources valid found
    (by simp [Task.holdsResources,alive])).2.1
  unfold returnedBytes
  rw [zero,who]
  change memory e.after pid1 c.args.arg2.toNat 0 = some .empty
  simp only [memory,found,atSpace,bind,Option.bind]
  rfl

theorem pipeFd_of_reply_file {s u : KernelState} {answers es c f id}
    (ref : KernelData.PendingSyscall s.external c.tid)
    (lookup : (Edge.mk s (.reply answers) u es).callFile c = some f) (target : f.target = .pipe id) :
    Nsm.PipeFd (c.args.arg1.setWidth 32).toNat s.external := by
  have here := (Attempt.ref_task ref).1
  have selected : s.external.current = some c.tid := ref.selected
  have current : s.external.currentTask? = some ref.task := by
    simp only [KernelData.currentTask?,selected,Option.bind_some,here]
  intro table entry opened tableAt slot fileAt
  have tab : s.external.fileTable? ref.task.fileTable = some table := by
    simpa [KernelData.currentFileTable?,current] using tableAt
  have observed : (Edge.mk s (.reply answers) u es).callFile c = some opened := by
    simp only [Edge.callFile,descriptorFile?,Option.bind_eq_bind,here,tab,slot,fileAt,Option.bind_some]
  cases Option.some.inj (observed.symm.trans lookup)
  exact ⟨id,target⟩

/-- An issued read of a pipe accounts for the exact prefix reported in the parent wrapper.
Stack-growth retries, partial copies and the completion's rseq refresh are included. -/
theorem read_reply_copy {h s w answers u es c i q n} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (cs : CallStep h ⟨s,.reply answers,u,es⟩ c i q) (nr : c.nr = 0)
    (site : ReadSiteFacts ⟨s,.reply answers,u,es⟩ c q) (res : c.result = some n) (nonneg : 0 ≤ n) :
    ∃ bytes, returnedBytes ⟨s,.reply answers,u,es⟩ c c.args.arg2 = some bytes ∧
      bytes.size ≤ c.args.arg3.toNat := by
  by_cases zero : n = 0
  · subst n
    obtain ⟨_,facts⟩ := Fields.Procs.step_reply inv mi step
    exact ⟨.empty,empty_returned (Fields.Pid1.step_reply inv mi step).pid1Process facts.tasks cs.tid res,
      Nat.zero_le _⟩
  obtain ⟨r,raw,finish⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step cs.call cs.tid
  obtain ⟨ref,pending,num,args,observed⟩ := Attempt.call_reply rfl cs.call
  have typed : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    simpa only [num,args,BitVec.ofNat_toNat,BitVec.setWidth_eq] using raw
  have init := (Fields.Pid1.replyHandler_transfer inv mi ref pending (by rw [← num,nr]; decide) typed).1
  rw [nr] at raw
  have here : s.external.task? c.tid = some ref.task := (Attempt.ref_task ref).1
  obtain ⟨f,id,lookup,target⟩ := site.file
  have pipe := pipeFd_of_reply_file ref lookup target
  have current : s.external.currentTask? = some ref.task := by
    have selected : s.external.current = some c.tid := ref.selected
    simp only [KernelData.currentTask?,selected,Option.bind_some,here]
  obtain ⟨noExit,readback⟩ := read_dispatch_copy pipe inv.endpoint.noKvm raw
  have p : KernelData.PendingSyscall s.external pid1 := cs.tid ▸ ref
  have targets := KernelFrame.callerTargets mi p
  have ready := Files.DeliveryReady.of_process inv.endpoint.pid1Process mi.defaultActions
  obtain ⟨_,restore,exec⟩ := Handlers.read ready mi.sockets targets raw
  cases how : r.outcome with
  | returns v =>
    have quiet (t) (present : r.kernel.task? c.tid = some t) := init.quiet.not_pending (cs.tid ▸ present)
    obtain ⟨value,_⟩ := Cleanup.completed_reply_observation cs.call how quiet (cs.tid ▸ finish)
    have eq := Option.some.inj (value.symm.trans res)
    have positive : 0 < v.toInt := by omega
    obtain ⟨range,⟨bound,back⟩,tasks⟩ := readback v how positive
    have present : r.kernel.task? c.tid = some ref.task := by simpa only [KernelData.task?,tasks] using here
    obtain ⟨bs,read,size⟩ := completed_read_memory how present (quiet _ present) (cs.tid ▸ finish)
      positive (a := c.args.arg2.toNat) (by omega) (back ref.task current)
    refine ⟨bs,?_,size ▸ bound⟩
    simpa [returnedBytes,value,show 0 ≤ v.toInt by omega,guard] using read
  | blocked =>
    obtain ⟨t,w,found,parked⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst
      ProvableZdr.Gate.Proof.read_parked_phase) p targets mi.sockets raw how
    have unset := Attempt.complete_blocked how (fun t' other => by
      cases Option.some.inj (other.symm.trans found); exact ⟨_,_,parked⟩) finish
    rw [cs.tid,unset,Option.map_none,res] at observed
    contradiction
  | exits => exact (noExit how).elim
  | restores ctx fp => exact (restore ctx fp how).elim
  | executes entry stack => exact (exec entry stack how).elim

/-- Only resumed positive pipe reads still need the saved scalar iterator for readback. -/
def ReadResumeCopy : Prop :=
  ∀ {h s w u es answers c i q n}, Invariant installed h s w → MachineInv s → siteAt h s = .launch →
    Engine.step P s (.resume pid1 answers) = .next u es → CallStep h ⟨s,.resume pid1 answers,u,es⟩ c i q →
    c.nr = 0 → ReadSiteFacts ⟨s,.resume pid1 answers,u,es⟩ c q → c.result = some n → 0 < n →
    ∃ bytes, returnedBytes ⟨s,.resume pid1 answers,u,es⟩ c c.args.arg2 = some bytes ∧ bytes.size ≤ c.args.arg3.toNat

theorem readCopy_of_resume (retry : ReadResumeCopy) : ReadCopy := by
  intro h s w d u es c i q n inv mi site step cs nr pipes result nonneg
  rcases Attempt.call_cases cs.call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    exact read_reply_copy inv mi step cs nr pipes result nonneg
  · have actual : d = .resume pid1 a := dec.trans (congrArg (fun t => Decision.resume t a) cs.tid)
    subst d
    by_cases zero : n = 0
    · subst n
      obtain ⟨_,facts⟩ := Fields.Procs.step_resume inv mi step
      exact ⟨.empty, empty_returned (Fields.Pid1.step_resume inv mi step).pid1Process facts.tasks cs.tid result,
        Nat.zero_le _⟩
    · exact retry inv mi site step cs nr pipes result (by omega)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks

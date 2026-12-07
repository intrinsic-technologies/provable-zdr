import ProvableZdr.Gate.Contracts.Reply.LoadKey
import ProvableZdr.Gate.Contracts.CallSetup.KernelReplyTargets
import ProvableZdr.Gate.Proof.Files.RandomTables
import ProvableZdr.Gate.Proof.Files.Caller
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.GateCase

/-! # Closing `GateContract.load_key_link`

An edge that observes an NSM reply is PID 1's accepted `ioctl` (syscall 16) on
`.driver (.nsm 2)` (`nsm_reply_facts`).  The raw NSM ioctl handler only reads/writes
user bytes and appends to `nsmRequests`, so it returns a scalar value while preserving
`KernelData.tasks`.  By `CallSetup.returning_syscall_pc` the resumed user PC is the
saved `entry.returnPoint.rip`.  In `Coverage.Pid1Ctx`, syscall 16 comes uniquely from
`0x4000f6`, whose continuation `0x4000f8` is not a site marker (`enterSite = none`).
Combined with `GatePost`'s NSM-at-ATTEST clause, `Contracts.Reply.load_key_link_of`
closes `LoadKeyLink`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Files Files.WriteActions.KernelKeeps Contracts.Reply

private theorem inspect_sysm {α} {base : KernelData → Prop} (f : Context → SysM α)
    (rest : ∀ c, base c.kernel → Files.WriteActions.KernelKeeps base (f c)) :
    Files.WriteActions.KernelKeeps base (get >>= f) := by
  intro ctx last value prior ran
  exact rest ctx prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

local macro "nsm_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible exact task
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible apply succeeds
  | with_reducible apply access
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem readUserBytes_keeps {base : KernelData → Prop} (addr : BitVec 64) (count : Nat) :
    Files.WriteActions.KernelKeeps base (readUserBytes addr count) := by
  have space : Files.WriteActions.KernelKeeps base getAddressSpace := by
    unfold getAddressSpace; repeat' nsm_step
  unfold readUserBytes
  repeat' first
    | with_reducible exact space
    | nsm_step

private theorem checkShortCopyFault_keeps {base : KernelData → Prop} (count reachable : Nat) :
    Files.WriteActions.KernelKeeps base (checkShortCopyFault count reachable) := by
  unfold checkShortCopyFault
  repeat' nsm_step

private theorem setKernel_keeps {base : KernelData → Prop} {k : KernelData} (ok : base k) :
    Files.WriteActions.KernelKeeps base (setKernel k) := by
  intro ctx last value _ ran
  simp only [setKernel, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run] at ran
  cases ran
  exact ok

private theorem writeUserBytesWithCount_tables {k0 : KernelData} (addr : BitVec 64)
    (bytes : List UInt8) (count : Nat) (checkFullRange : Bool) :
    Files.WriteActions.KernelKeeps
      (fun u => processContextTables u = processContextTables k0)
      (writeUserBytesWithCount addr bytes count checkFullRange) := by
  let base := fun u => processContextTables u = processContextTables k0
  have space : Files.WriteActions.KernelKeeps base getAddressSpace := by
    unfold getAddressSpace; repeat' nsm_step
  unfold writeUserBytesWithCount writeUserBytesEnd
  try dsimp only
  repeat' first
    | with_reducible exact space
    | with_reducible apply checkShortCopyFault_keeps
    | with_reducible exact setKernel_keeps ((copy_to_user_process_tables (by assumption)).trans (by assumption))
    | with_reducible refine inspect_sysm _ (fun _ saved => ?_)
    | nsm_step

private theorem writeUserBytes_tables {k0 : KernelData} (addr : BitVec 64)
    (bytes : List UInt8) (checkFullRange : Bool) :
    Files.WriteActions.KernelKeeps
      (fun u => processContextTables u = processContextTables k0)
      (writeUserBytes addr bytes checkFullRange) := by
  unfold writeUserBytes
  repeat' first
    | exact writeUserBytesWithCount_tables addr bytes _ checkFullRange
    | nsm_step

private theorem modifyKernel_nsm_tables {k0 : KernelData} (req : List UInt8) :
    Files.WriteActions.KernelKeeps
      (fun u => processContextTables u = processContextTables k0)
      (modifyKernel fun k => { k with drivers.nsmRequests := k.drivers.nsmRequests.push req }) := by
  intro ctx last value prior ran
  simp only [modifyKernel, StateT.run] at ran
  cases ran
  exact prior

private theorem nsm_ioctl_tables {k0 : KernelData} (command address : BitVec 64) :
    Files.WriteActions.KernelKeeps
      (fun u => processContextTables u = processContextTables k0)
      (LinuxUser.Nsm.ioctl command address) := by
  unfold LinuxUser.Nsm.ioctl LinuxUser.Nsm.Choice.read
  repeat' first
    | with_reducible apply readUserBytes_keeps
    | with_reducible apply writeUserBytes_tables
    | with_reducible apply modifyKernel_nsm_tables
    | nsm_step

private def NsmDescriptor (raw : RawArguments) (k : KernelData) : Prop :=
  ∃ (table : FileTable) (d : Files.DescriptorContext k table) (minor : FileId),
    k.currentFileTable? = some table ∧ d.descriptor = (raw.arg1.setWidth 32).toNat ∧
    d.openFile.target = .driver (.nsm minor)

private theorem nsmDescriptor_grow (raw : RawArguments) (k : KernelData)
    (id start count perms kind) (desc : NsmDescriptor raw k) :
    NsmDescriptor raw (StackGrowth.grow k id start count perms kind) := by
  obtain ⟨table, ⟨fd, entry, file, seen, opened⟩, minor, files, num, target⟩ := desc
  unfold StackGrowth.grow
  split <;> exact ⟨table, ⟨fd, entry, file, seen, opened⟩, minor, files, num, target⟩

private theorem nsm_ioctl_body {ctx last : Context} {out : Outcome} {raw : RawArguments}
    (desc : NsmDescriptor raw ctx.kernel)
    (ran : (Ioctl.execute (Ioctl.Arguments.decode raw)).run ctx = .ok (out, last)) :
    processContextTables last.kernel = processContextTables ctx.kernel ∧ ∃ v, out = .returns v := by
  obtain ⟨table, fd, minor, lookup, num, target⟩ := desc
  have tab : getFileTable.run ctx = .ok (table, ctx) := by
    simp [getFileTable, StateT.run_bind, lookup]; rfl
  have resolved : (Files.descriptorContext? ctx.kernel table (raw.arg1.setWidth 32).toNat).run ctx =
      .ok (some fd, ctx) := by
    rw [← num]
    exact VM.descriptorContext_run _ _ _ _ _ _ fd.descriptorPresent fd.openFilePresent
  have okBind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
  simp only [Ioctl.execute, Ioctl.Arguments.decode, StateT.run_bind, StateT.run_get, pure_bind,
    tab, okBind] at ran
  rw [resolved, okBind] at ran
  simp only [Files.FileOperations.ioctl, target, DriverFile.ioctl] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; exact ⟨rfl, _, rfl⟩)
    | (rw [StateT.run_map] at ran
       cases h : (LinuxUser.Nsm.ioctl _ _).run ctx with
       | error err => rw [h] at ran; contradiction
       | ok pair =>
         obtain ⟨v, after⟩ := pair
         rw [h] at ran
         cases ran
         exact ⟨nsm_ioctl_tables _ _ rfl h, v, rfl⟩)

private theorem growing_nsm_ioctl {ctx last : Context} {out : Outcome} {raw : RawArguments}
    (desc : NsmDescriptor raw ctx.kernel)
    (ran : (growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw))).run ctx = .ok (out, last)) :
    processContextTables last.kernel = processContextTables ctx.kernel ∧ ∃ v, out = .returns v := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at desc ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · have grown := ih (desc := nsmDescriptor_grow _ _ _ _ _ _ _ desc) (ran := ran)
        unfold StackGrowth.grow at grown
        split at grown <;> exact grown
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact nsm_ioctl_body desc ok
    · contradiction

/-- Executing syscall 16 on an NSM descriptor always returns a scalar value and
preserves the task table. -/
theorem nsm_execute_tasks {k : KernelData} {args : RawArguments} {answers cpu r}
    {table : FileTable} {fd : Files.DescriptorContext k table} {minor : FileId}
    (lookup : k.currentFileTable? = some table)
    (descriptor : fd.descriptor = (args.arg1.setWidth 32).toNat)
    (target : fd.openFile.target = .driver (.nsm minor))
    (ran : Syscalls.execute k 16 args answers cpu = .ok r) :
    r.kernel.tasks = k.tasks ∧ ∃ v, r.outcome = .returns v := by
  have which : catalog.lookup 16 = some (fun raw =>
      growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [bind, Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair eq
  obtain ⟨out, post⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at eq
  obtain ⟨midOut, mid, bodyRan, rest⟩ := Files.sysm_bind_ok eq
  obtain ⟨tables, v, ret⟩ := growing_nsm_ioctl ⟨table, fd, minor, lookup, descriptor, target⟩ bodyRan
  subst ret
  obtain ⟨curTask, mid2, taskRan, releaseThen⟩ := Files.sysm_bind_ok rest
  unfold getCurrentTask at taskRan
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at taskRan
  split at taskRan <;> try contradiction
  cases taskRan
  obtain ⟨⟨⟩, after, sweep, done⟩ := Files.sysm_bind_ok releaseThen
  cases done
  exact ⟨(Files.driver_tasks sweep).trans (congrArg Prod.fst tables), v, rfl⟩

private theorem syscall_16_pc {pc : BitVec 64} (site : pc ∈ CallSetup.syscallPCs)
    (row : (pc.toNat, 16) ∈ Coverage.syscallRows) : pc = 0x4000f6 := by
  have all : CallSetup.syscallPCs.all (fun p =>
      !(Coverage.syscallRows.contains (p.toNat, 16)) || p == 0x4000f6) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all pc site
  simp at h
  exact h.resolve_left (fun bad => bad row)

private theorem openTarget_nsm2 {t : OpenTarget}
    (h : (t == .driver (.nsm 2)) = true) : t = .driver (.nsm 2) := by
  cases t with
  | driver drv =>
    cases drv with
    | nsm node =>
      have eq : (node == 2) = true := h
      rw [beq_iff_eq.mp eq]
    | null _ => cases h
    | kvm _ => cases h
  | file _ => cases h
  | tty _ => cases h
  | eventfd _ => cases h
  | timerfd _ => cases h
  | pipe _ => cases h
  | epoll _ => cases h
  | socket _ => cases h
  | external => cases h

/-- After an edge observing an NSM reply, PID 1 is not at a site marker. -/
theorem nsm_reply_site_of_ctx
    (ctxOf : ∀ {h s w}, Invariant installed h s w → Coverage.Pid1Ctx s) :
    Contracts.Reply.NsmReplySite := by
  intro h w e inv step hr
  obtain ⟨raw, _, _, answers, c, f, dec, hc, tid, nr, _, hf, targetB⟩ := nsm_reply_facts hr
  obtain ⟨s, d, u, es⟩ := e
  change d = .reply answers at dec
  subst dec
  change (Edge.mk s (.reply answers) u es).call = some c at hc
  have cur : s.external.current = some pid1 := (Files.actor_of_call hc).trans (congrArg some tid)
  cases pend : s.external.pendingSyscall? pid1 with
  | none => simp [Edge.call, cur, pend] at hc
  | some old =>
    have hc' := hc
    simp only [Edge.call, cur, pend, bind, Option.bind, pure, Option.some.injEq] at hc'
    have nrVal : (Engine.syscallNumber old.entry.context).toNat = 16 := by
      have := congrArg Call.nr hc'
      exact this.trans nr
    have target : f.target = .driver (.nsm 2) := openTarget_nsm2 targetB
    have descLookup : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some f := by
      simpa [Edge.callFile, tid] using hf
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at descLookup
    obtain ⟨task, found, table, tab, entry, ent, opened⟩ := descLookup
    have ftLookup : s.external.currentFileTable? = some table := by
      simp [KernelData.currentFileTable?, KernelData.currentTask?, cur, found, tab]
    let fd : Files.DescriptorContext s.external table := ⟨_, entry, f, ent, opened⟩
    obtain ⟨r, ran, complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step hc tid
    rw [nr] at ran
    obtain ⟨tasksEq, v, ret⟩ := nsm_execute_tasks (fd := fd) ftLookup rfl target ran
    cases postPend : r.kernel.pendingSyscall? pid1 with
    | none =>
      simp only [Engine.completeSyscall, ret, Rseq.guardTransition, postPend] at complete
      repeat' first
        | contradiction
        | exact absurd complete ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
        | split at complete
    | some c' =>
      have cTaskEq : c'.task = old.task := by
        have h1 : r.kernel.task? pid1 = some c'.task := Option.get_mem c'.present
        have h2 : s.external.task? pid1 = some c'.task := by
          simpa only [KernelData.task?, tasksEq] using h1
        exact Option.some.inj (h2.symm.trans (Option.get_mem old.present))
      have entryEq : c'.entry = old.entry := by
        unfold KernelData.PendingSyscall.entry
        simp only [cTaskEq]
      have quiet : c'.task.signalPending = false := by
        rw [cTaskEq]
        exact inv.endpoint.pid1Quiet.not_pending (Option.get_mem old.present)
      obtain ⟨_, ripEq⟩ := CallSetup.returning_syscall_pc postPend ret quiet complete
      have oldFound : s.external.task? pid1 = some old.task := Option.get_mem old.present
      have oldPhase : old.task.phase = .syscall old.entry := by
        have valid := old.pending
        change old.task.phase.syscallEntry?.isSome = true at valid
        cases ph : old.task.phase <;>
          simp [ph, Task.Phase.syscallEntry?, KernelData.PendingSyscall.entry] at valid ⊢
      obtain ⟨pc, retPC, regs, _, _⟩ := (ctxOf inv).pending oldFound oldPhase
      have pcEq : pc = 0x4000f6 := syscall_16_pc regs.site (nrVal ▸ regs.row)
      have uRip : u.RIP = 0x4000f8 := by
        rw [ripEq, entryEq, retPC, pcEq]
        decide
      unfold enterSite
      split
      · rfl
      · rw [uRip]
        simp only [show (0x4000f8 : BitVec 64).toNat = 0x4000f8 from rfl]
        have notFail : (0x4000f8 : Nat) ∉ ReleasePC.failHeaders := by decide
        simp [notFail]

/-- From the gate site cases, an accepted step observing an NSM reply starts at `.attest`. -/
theorem attest_request_site_of_cases (cases : ∀ site, GateCase site) :
    Contracts.Reply.AttestRequestSite := by
  intro h w e inv step hr
  obtain ⟨_, _, reqs, answers, c, _, dec, hc, tid, _⟩ := nsm_reply_facts hr
  obtain ⟨s, d, u, es⟩ := e
  change d = .reply answers at dec
  subst dec
  change (Edge.mk s (.reply answers) u es).call = some c at hc
  have cur : s.external.current = some pid1 := (Files.actor_of_call hc).trans (congrArg some tid)
  have acting : actor s (.reply answers) = some pid1 := cur
  have turn : engineTurn s (.reply answers) = false := by
    simp [engineTurn, acting]
  have post := cases (gateSite h s (.reply answers)) h s w (.reply answers) inv rfl turn rfl
  unfold GatePost at post
  rw [step] at post
  obtain ⟨_, _, _, only⟩ := post
  exact gateSite_parent_of_ne_launch (only reqs) (by decide)

/-- `LoadKeyLink` from `Pid1Ctx` on invariant states and the gate site cases. -/
theorem load_key_link_of_ctx
    (ctxOf : ∀ {h s w}, Invariant installed h s w → Coverage.Pid1Ctx s)
    (cases : ∀ site, GateCase site) {tr : Trace} {last w}
    (inv : Invariant installed tr.edges last w) {i : Nat} {q : Attempt}
    (idx : (monitor installed tr).attempts[i]? = some q) :
    Contracts.Reply.LoadKeyLink tr :=
  Contracts.Reply.load_key_link_of (nsm_reply_site_of_ctx ctxOf)
    (attest_request_site_of_cases cases) inv idx

end ProvableZdr.Gate.Proof.Receive

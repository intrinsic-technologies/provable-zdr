import ProvableZdr.Gate.Proof.Machine.Extra.CallerEdit
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Stores
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1

/-! A returning PID-1 `wait4` either leaves the kernel as it was or reaps a zombie child and
stores into PID 1's own memory. A zombie child has no task, and PID 1's only possible child is
that zombie, so PID 1 is then the only task and the reap rewrites no row. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A handler's result kernel after a returned outcome. The driver sweep that follows a
return is the identity without KVM objects. -/
theorem dispatch_returns {R : KernelData → Prop} {k : KernelData} {nr raw answers cpu result handler v₀}
    (free : ∀ {v}, R v → VM.NoKvm v) (catalogAt : catalog.lookup nr = some handler)
    (body : ∀ {last v}, (handler raw).run {kernel := k, answers, cpu} = .ok (.returns v, last) → R last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) (returned : result.outcome = .returns v₀) :
    R result.kernel := by
  unfold Syscalls.execute at ran
  rw [catalogAt] at ran
  obtain ⟨last, wrapped, finished⟩ := Walk.runOutcome_ok ran
  rw [finished]
  rw [returned] at wrapped
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out, mid, act, tail⟩ := run_bind_ok wrapped
  dsimp only at tail
  split at tail
  · obtain ⟨t, c1, lookup, tail⟩ := run_bind_ok tail
    rw [(run_getCurrentTask lookup).1] at tail
    obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok tail
    have o := (Prod.mk.inj (Except.ok.inj tail)).1
    cases o
    have keep := body act
    change Kvm.releaseUnheld _ mid = .ok (_, _) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (free keep).allKvmReferenced] at sweep
    obtain ⟨rfl, same⟩ := Prod.mk.inj (Except.ok.inj sweep)
    rw [← same] at tail
    exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ keep
  · have o := (Prod.mk.inj (Except.ok.inj tail)).1
    cases o
    exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ body act

namespace Wait4Reply

/-- The caller's row and every other row are the source's; process rows may be reaped or
change their accounting, and stores reach only memory. -/
structure SoleFrame (base k : KernelData) : Prop where
  same : strip k = strip base
  rows : ∀ id, k.task? id = base.task? id
  groups : GroupsKept base k
  exe : ∀ id, (k.space? id).bind (·.executable) = (base.space? id).bind (·.executable)

theorem SoleFrame.refl (k : KernelData) : SoleFrame k k :=
  ⟨rfl, fun _ => rfl, GroupsKept.refl k, fun _ => rfl⟩

theorem SoleFrame.stores {base k u : KernelData} (edits : KernelFrame.StoreEdits k u) :
    SoleFrame base k → SoleFrame base u := by
  induction edits with
  | refl => exact id
  | @page k u sid n copied =>
    intro frame
    have q := Quiet.cow_page k sid n
    simp only [copied, Option.getD_some] at q
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at copied
    obtain ⟨sp, _, ⟨mapping, b⟩, _, eq⟩ := copied
    cases eq
    exact ⟨frame.same, frame.rows, frame.groups, fun i => (q.exe i).trans (frame.exe i)⟩
  | backing _ _ =>
    intro frame
    exact ⟨frame.same, frame.rows, frame.groups, frame.exe⟩
  | trans _ _ ab bc => exact fun frame => bc (ab frame)

/-- Reaping with PID 1 as the only task, outside a wait, rewrites no task row. -/
theorem sole_reap {k : KernelData} {t : Task} (only : ∀ id t, k.task? id = some t → id = pid1)
    (row : k.task? pid1 = some t) (active : ∀ e w, t.phase ≠ .blocked e w)
    (pid parent : ProcessId) (f : Process → Process)
    (pending : ∀ p, (f p).sharedPending = p.sharedPending)
    (actions : ∀ p, (f p).signalActions = p.signalActions) :
    SoleFrame k ((k.reapProcess pid).modifyProcess parent f) := by
  refine ⟨rfl, fun key => ?_, (GroupsKept.reap (GroupsKept.refl k) pid).modify parent f pending actions,
    fun _ => rfl⟩
  change (k.reapProcess pid).tasks[key]? = k.tasks[key]?
  simp only [KernelData.reapProcess, Std.TreeMap.getElem?_map]
  cases hk : k.tasks[key]? with
  | none => rfl
  | some t' =>
    have row' : k.task? key = some t' := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using hk
    obtain rfl := only key t' row'
    obtain rfl := Option.some.inj (row'.symm.trans row)
    simp only [Option.map_some]
    split
    · rename_i ph
      exact (active _ _ ph).elim
    · rfl

private theorem select_member {α : Type} {first : α} {others : List α} {pidOf : α → ProcessId}
    {c m : Context} {x} (run : (selectChild pidOf first others).run c = .ok (x,m)) :
    x ∈ first :: others := by
  unfold selectChild at run
  split at run
  · cases run; exact List.mem_cons_self ..
  · obtain ⟨answer, _, _, body⟩ := run_bind_ok (a := readAnswer) run
    split at body <;> try contradiction
    split at body <;> try contradiction
    rename_i chosen yes
    cases body
    exact List.mem_of_find?_eq_some yes

private def candidates (k : KernelData) (target : WaitTarget) : List (ProcessId × Process) :=
  match target with
  | .any => k.processes.toList
  | .pid wanted => ((k.process? wanted.toProcessId).map (fun p => (wanted.toProcessId,p))).toList
  | .stalePid => []

private theorem candidate_row {k : KernelData} {target p g} (mem : (p,g) ∈ candidates k target) :
    k.process? p = some g := by
  cases target with
  | any =>
    letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨by
      rintro ⟨a⟩ ⟨b⟩ eq
      simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
      exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)⟩
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  | stalePid => cases mem
  | pid wanted =>
    cases row : k.process? wanted.toProcessId <;> simp [candidates, row] at mem
    obtain ⟨rfl, rfl⟩ := mem
    exact row

private theorem write_edits {addr bytes full} {ctx last : Context} {ok : Bool}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (ok, last)) :
    KernelFrame.StoreEdits ctx.kernel last.kernel := by
  rcases ForkHistory.writeUserBytes_effect ran with ⟨_,same⟩ | ⟨_,_,copied,_⟩
  · rw [same]; exact .refl _
  · exact .copy copied

/-- The wait4 scan with its stores kept as edits of memory. -/
inductive Scan (ctx : Context) (target : WaitTarget) (status usage : BitVec 64) :
    Outcome → Context → Prop where
  | unchanged {last} (v) : last.kernel = ctx.kernel → Scan ctx target status usage (.returns v) last
  | parked {out last} : (block (.child target status usage)).run ctx = .ok (out, last) →
      Scan ctx target status usage out last
  | reaped {last} (v) (caller : Task) (id : ProcessId) (g : Process) (account : ResourceUsage) :
      ctx.kernel.currentTask? = some caller → ctx.kernel.process? id = some g →
      ctx.kernel.parentProcess? g = some caller.process → g.exitStatus.isSome = true →
      KernelFrame.StoreEdits ((ctx.kernel.reapProcess id).modifyProcess caller.process
        (fun p => {p with reapedUsage := p.reapedUsage.add account})) last.kernel →
      Scan ctx target status usage (.returns v) last

theorem scan {ctx last : Context} {target status usage out nohang}
    (ran : ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target status usage nohang).run ctx = .ok (out, last)) : Scan ctx target status usage out last := by
  rw [Contracts.Attempt.doWait_def] at ran
  obtain ⟨caller, c, read, tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl, callerRow⟩ := Contracts.Attempt.getCurrentTask_run read
  have body := Transfers.run_get_bind tail
  dsimp only at body
  split at body
  · cases target <;> dsimp only at body <;>
      repeat' first
        | (obtain ⟨rfl, rfl⟩ := Contracts.Attempt.pure_run body; exact .unchanged _ rfl)
        | exact .parked body
        | split at body
  · rename_i first rest scan
    obtain ⟨⟨pid, zombie, code⟩, c1, selected, body⟩ := run_bind_ok body
    have mem := select_member selected
    rw [← scan] at mem
    obtain ⟨⟨id, g⟩, member, statusEq⟩ := List.mem_filterMap.mp mem
    obtain ⟨inside, parent⟩ := List.mem_filter.mp member
    obtain ⟨exitCode, died, eq⟩ := Option.map_eq_some_iff.mp statusEq
    cases eq
    have found := candidate_row (k := c.kernel) (target := target) inside
    obtain ⟨own, _, _, body⟩ := run_bind_ok body
    dsimp only at body
    split at body
    · obtain ⟨_, _, bad, _⟩ := run_bind_ok body; cases bad
    · obtain ⟨_, base, set, body⟩ := run_bind_ok body
      have changed := Contracts.Attempt.setKernel_run set
      have finish {m : Context} {bytes : List UInt8} {v : BitVec 64}
          (before : KernelFrame.StoreEdits base.kernel m.kernel)
          (tail : (if usage != 0 then do
              unless ← writeUserBytes usage bytes (checkFullRange := true) do return .returns Errno.EFAULT.result
              pure (.returns v)
            else pure (.returns v) : SysM Outcome).run m = .ok (out, last)) :
          (∃ value, out = .returns value) ∧ KernelFrame.StoreEdits base.kernel last.kernel := by
        split at tail
        · obtain ⟨ok, _, copy, tail⟩ := run_bind_ok (a := writeUserBytes usage bytes true) tail
          cases ok <;> cases tail <;> exact ⟨⟨_, rfl⟩, before.trans (write_edits copy)⟩
        · cases tail; exact ⟨⟨_, rfl⟩, before⟩
      have result : (∃ value, out = .returns value) ∧ KernelFrame.StoreEdits base.kernel last.kernel := by
        split at body
        · obtain ⟨word, m, statusRun, body⟩ := run_bind_ok body
          have same := (Contracts.Attempt.statusWord_spec statusRun).1
          obtain ⟨ok, _, copied, body⟩ := run_bind_ok body
          have stored := Procs.MemoryFrame.scalar_edits copied
          rw [same] at stored
          split at body
          · cases body; exact ⟨⟨_, rfl⟩, stored⟩
          · exact finish stored body
        · exact finish (.refl _) body
      obtain ⟨⟨v, rfl⟩, frame⟩ := result
      rw [changed] at frame
      exact .reaped v caller id g _ callerRow found (beq_iff_eq.mp parent) (by simp [died]) frame

/-- `wait4` before its scan: an argument error, or the scan of the selected target. -/
theorem execute_scan {c last : Context} {raw : RawArguments} {out : Outcome}
    (run : (Wait4.execute raw).run c = .ok (out, last)) :
    last = c ∨ ∃ target nohang, ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target raw.arg2 raw.arg4 nohang).run c = .ok (out, last) := by
  unfold Wait4.execute at run
  repeat' (try dsimp only at run) <;> (try simp only [pure_bind] at run) <;> first
    | with_reducible exact .inr ⟨_, _, run⟩
    | (obtain ⟨-, rfl⟩ := Contracts.Attempt.pure_run run; exact .inl rfl)
    | (cases run; done)
    | split at run

end Wait4Reply

/-- A returning PID-1 `wait4` keeps every blocked peer's saved ranges: it either changes
nothing, or reaps a zombie child, after which PID 1 is the only task, and stores into its
own memory. -/
theorem wait4_reply_step {h s u w answers es r v} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external 61 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (returned : r.outcome = .returns v)
    (finish : Engine.completeSyscall P s pid1 r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨current,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,procs⟩ := mi.procs
  let R := fun k : KernelData => ∃ grown, KernelFrame.Grows s.external grown ∧ Wait4Reply.SoleFrame grown k ∧
    (k.spaces = grown.spaces ∨ ∀ id t, s.external.task? id = some t → id = pid1)
  have free {k} (held : R k) : VM.NoKvm k := by
    obtain ⟨grown,growth,frame,_⟩ := held
    have grew := CopyGrowth.kernel_after_growth growth
    have files : k.openFiles = s.external.openFiles := by
      have a := congrArg KernelData.openFiles frame.same
      have b := congrArg KernelData.openFiles grew
      exact a.trans b
    have kvm : k.drivers.kvm = s.external.drivers.kvm := by
      have a := congrArg (fun k : KernelData => k.drivers.kvm) frame.same
      have b := congrArg (fun k : KernelData => k.drivers.kvm) grew
      exact a.trans b
    exact ⟨by rw [files]; exact mi.pid1.noKvm.files, by rw [kvm]; exact mi.pid1.noKvm.vms⟩
  have which : catalog.lookup 61 = some (fun a => growingStacks (Wait4.execute a)) := rfl
  have held : R r.kernel := by
    apply dispatch_returns free which _ ran returned
    intro last value body
    refine KernelFrame.stack_retries (Q := fun out k => ∀ v, out = .returns v → R k) ?_ body value rfl
    intro c next out growth run v' isReturn
    subst isReturn
    change KernelFrame.Grows s.external c.kernel at growth
    have grew := CopyGrowth.kernel_after_growth growth
    have taskC (id) : c.kernel.task? id = s.external.task? id := by
      have := congrArg (fun k => k.task? id) grew; exact this
    have procC (id) : c.kernel.process? id = s.external.process? id := by
      have := congrArg (fun k => k.process? id) grew; exact this
    rcases Wait4Reply.execute_scan run with rfl | ⟨target, nohang, scanRun⟩
    · exact ⟨_, growth, .refl _, .inl rfl⟩
    rcases Wait4Reply.scan scanRun with ⟨_, same⟩ | parked | ⟨_, caller, id, g, account, cur, grp, par, dead, edits⟩
    · exact ⟨c.kernel, growth, by rw [same]; exact .refl _, .inl (by rw [same])⟩
    · cases Contracts.Attempt.block_run parked
    · have grpS : s.external.process? id = some g := (procC id).symm.trans grp
      have parS : s.external.parentProcess? g = some caller.process := by
        have := congrArg (fun k => k.parentProcess? g) grew; exact this.symm.trans par
      have other := Procs.WaitCall.nonInit procs.initParent grpS parS
      have gone := ProcessDomain.departed procs.tasks procs.groups grpS dead
      have domain := Procs.domain_of_child_group (id := id.leaderTid) procs
        (fun eq => other (congrArg Tid.toProcessId eq)) grpS
      have only : ∀ key t, s.external.task? key = some t → key = pid1 := by
        intro key t row
        have mem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
        rcases domain.task key mem with me | childKey
        · exact me
        · cases Option.some.inj childKey
          exact (gone mem).elim
      refine ⟨c.kernel, growth, ?_, .inr only⟩
      have callerIs : caller = call.task := by
        have selected : c.kernel.currentTask? = some call.task := by
          have := congrArg KernelData.currentTask? grew
          exact this.trans (by simp only [KernelData.currentTask?, current, Option.bind_some]; exact found)
        exact Option.some.inj (cur.symm.trans selected)
      subst callerIs
      refine (Wait4Reply.sole_reap (k := c.kernel) (fun key t row => only key t ((taskC key).symm.trans row))
        ((taskC pid1).trans found) (fun e w bad => by rw [phase] at bad; cases bad) id _
        (fun p => {p with reapedUsage := p.reapedUsage.add account})
        (fun _ => rfl) (fun _ => rfl)).stores edits
  obtain ⟨grown,growth,frame,spacesOrOnly⟩ := held
  have grew := CopyGrowth.kernel_after_growth growth
  have stripGrown : strip grown = strip s.external := by rw [grew]; rfl
  have taskGrown (id) : grown.task? id = s.external.task? id := by
    have := congrArg (fun k => k.task? id) grew; exact this
  have procGrown (id) : grown.process? id = s.external.process? id := by
    have := congrArg (fun k => k.process? id) grew; exact this
  have groupsGrown : GroupsKept s.external grown :=
    fun pid p hit => ⟨p,(procGrown pid).symm.trans hit,rfl,rfl⟩
  obtain ⟨out,kernel,events⟩ := r
  cases returned
  apply caller_frame_return_at inv stop mi noStart current found phase (TaskEdit.refl _) growth
    (frame.same.trans stripGrown) _ (groupsGrown.trans frame.groups) frame.exe _ finish
  · intro id
    rw [frame.rows id, taskGrown, task?_setTask]
    split
    · rename_i same; subst same; exact found
    · rfl
  · intro id before e w ne seen _
    rcases spacesOrOnly with sp | only
    · exact congrArg (fun m => m.get? before.space) sp
    · exact (ne (only id before seen)).elim

end ProvableZdr.Gate.Proof.Extra.KernelStop

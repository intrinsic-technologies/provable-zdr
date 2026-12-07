import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ProcessLimits
import ProvableZdr.Gate.LinuxLemmas.Deploy

/-! # No process ever records a finite `RLIMIT_CPU` soft limit

`ProcessCpu.of_source`: every process-table entry's limits are `Llama2c.CpuUnlimited`. This
follows the `ProcessLimits` history. The boot gets it from `LinuxLemmas.bootOk_installed_cpuUnlimited`.
An exec image inserts only `RLIMIT_STACK`, and a fork copies its parent's table. lean-x86's
`Prlimit64.execute` throws `.gap cpuLimitGap` before it stores a finite `RLIMIT_CPU`
soft limit, so an accepted `prlimit64` keeps the fact (`CpuWalk.prlimit_cpu_body`, which is
`KernelFrame.prlimit_body` with the branch condition kept). -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

namespace CpuWalk
open ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps
open ProvableZdr.Gate.Proof.Files.WriteActions (KernelKeeps)

private theorem reads {Φ : KernelData → Prop} {α : Type} {op : SysM α} (h : Walk.Reads op) :
    KernelKeeps Φ op := fun held ran => h ran ▸ held

private theorem inspect {Φ : KernelData → Prop} {α : Type} (f : Context → SysM α)
    (body : ∀ c, Φ c.kernel → KernelKeeps Φ (f c)) : KernelKeeps Φ (get >>= f) :=
  fun {ctx _ _} h ran => body ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

/-- `KernelKeeps.branch` with the branch condition passed to each side. -/
private theorem branchH {Φ : KernelData → Prop} (c : Prop) [Decidable c] {α} (yes no : SysM α)
    (left : c → KernelKeeps Φ yes) (right : ¬c → KernelKeeps Φ no) :
    KernelKeeps Φ (if c then yes else no) := by
  split
  · exact left ‹_›
  · exact right ‹_›

/-- A thrown stop ends the run: its continuation is never reached. The do-notation join point
puts the rest of the body after the `throw` of an `if`; this closes it instead of walking it. -/
private theorem stop_bind {Φ : KernelData → Prop} {α β : Type} (err : Stop) (f : α → SysM β) :
    KernelKeeps Φ ((throw err : SysM α) >>= f) := by
  rintro _ _ _ _ ⟨⟩

local macro "cpu_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact task
  | with_reducible exact process
  | with_reducible exact current
  | with_reducible exact reads Walk.Reads.space
  | with_reducible exact reads (Walk.Reads.fault ..)
  | with_reducible apply required
  | with_reducible apply access
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply stop_bind
  | with_reducible refine branchH _ _ _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem return_effect {Φ : KernelData → Prop} {k} (v : BitVec 64) (h : Φ k) :
    KernelKeeps Φ (applyEffect (Effect.returning v k)) :=
  effect (e := Effect.returning v k) h

private theorem put {Φ : KernelData → Prop} {k : KernelData} (h : Φ k) :
    KernelKeeps Φ (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

private theorem counted {Φ : KernelData → Prop}
    (copy : ∀ {v u : KernelData} {addr bytes}, v.copyToUser addr bytes = some u → Φ v → Φ u)
    (addr bytes n) : KernelKeeps Φ (writeUserBytesWithCount addr bytes n) := by
  unfold writeUserBytesWithCount writeUserBytesEnd checkShortCopyFault
  repeat' first
    | (apply put; exact copy (by assumption) (by assumption))
    | with_reducible refine inspect _ (fun _ saved => ?_)
    | with_reducible exact answer
    | cpu_step

private theorem store_pair {Φ : KernelData → Prop} {k} (h : Φ k)
    (copy : ∀ {v u : KernelData} {addr bytes}, v.copyToUser addr bytes = some u → Φ v → Φ u) (addr pair n) :
    KernelKeeps Φ (Prlimit64.storePair k addr pair n) := by
  unfold Prlimit64.storePair
  refine seq (put h) (fun _ => ?_)
  repeat' first
    | with_reducible apply counted copy
    | cpu_step

set_option maxHeartbeats 1600000 in
/-- `KernelFrame.prlimit_body`, where a stored limit passed the `cpuLimitGap` check. -/
theorem prlimit_cpu_body {Φ : KernelData → Prop}
    (copy : ∀ {v u : KernelData} {addr bytes}, v.copyToUser addr bytes = some u → Φ v → Φ u)
    (set_limit : ∀ (v : KernelData) pid resource (limit : ResourceLimit),
      ¬((resource == RLIMIT_CPU && (some limit).any (·.soft != RLIM_INFINITY)) = true) → Φ v →
      Φ (v.modifyProcess pid fun p => {p with limits := p.limits.insert resource limit}))
    (args : Prlimit64.Arguments) : KernelKeeps Φ (Prlimit64.execute args) := by
  have set_eq : ∀ (v : KernelData) pid resource (limit : ResourceLimit) (n : Option ResourceLimit),
      n = some limit → ¬((resource == RLIMIT_CPU && n.any (·.soft != RLIM_INFINITY)) = true) → Φ v →
      Φ (v.modifyProcess pid fun p => {p with limits := p.limits.insert resource limit}) := by
    rintro v pid resource limit n rfl
    exact set_limit v pid resource limit
  unfold Prlimit64.execute
  repeat' first
    | (apply return_effect; first | assumption | (apply set_limit <;> assumption) |
        (apply set_eq <;> assumption))
    | (apply store_pair <;> first | exact copy | assumption | (apply set_limit <;> assumption) |
        (apply set_eq <;> assumption))
    | with_reducible exact reads (KernelFrame.prlimit_choice_reads ..)
    | with_reducible refine inspect _ (fun _ saved => ?_)
    | cpu_step

end CpuWalk

open Sub.KfFields.ExecLimits KernelFrame Walk Installs

/-- Every process-table entry has no finite `RLIMIT_CPU` soft limit. -/
def ProcessCpu (k : KernelData) : Prop :=
  ∀ pid p, k.process? pid = some p → Llama2c.CpuUnlimited p.limits

namespace ProcessCpu

private theorem back {k u pid} (old : ProcessCpu k) (kept : Back pid k u) {p}
    (found : u.process? pid = some p) : Llama2c.CpuUnlimited p.limits := by
  obtain ⟨q, before, same⟩ := Option.map_eq_some_iff.mp (kept p.limits (by simp [found]))
  exact same ▸ old pid q before

private theorem insertCpu {table : ResourceLimits} (old : Llama2c.CpuUnlimited table) {resource : Nat}
    {limit : ResourceLimit} (cpu : resource = RLIMIT_CPU → limit.soft = RLIM_INFINITY) :
    Llama2c.CpuUnlimited (table.insert resource limit) := by
  intro l found
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i equal
    cases found
    exact cpu (Std.LawfulEqOrd.eq_of_compare equal)
  · exact old l (by rw [Std.TreeMap.get?_eq_getElem?]; exact found)

private theorem cpu_of_check {resource : Nat} {limit : ResourceLimit}
    (cpu : ¬((resource == RLIMIT_CPU && (some limit).any (·.soft != RLIM_INFINITY)) = true)) :
    resource = RLIMIT_CPU → limit.soft = RLIM_INFINITY := by
  rintro rfl
  simpa using cpu

private theorem set {k : KernelData} (old : ProcessCpu k) (id resource limit)
    (cpu : resource = RLIMIT_CPU → limit.soft = RLIM_INFINITY) :
    ProcessCpu (k.modifyProcess id fun p => {p with limits := p.limits.insert resource limit}) := by
  intro pid p found
  rw [Procs.process?_modifyProcess] at found
  split at found
  · obtain ⟨q, slot, rfl⟩ := Option.map_eq_some_iff.mp found
    exact insertCpu (old _ _ slot) cpu
  · exact old _ _ found

private theorem tables {k u : KernelData} (old : ProcessCpu k) (eq : u.processes = k.processes) :
    ProcessCpu u := fun _ _ row => back old (.tables eq) row

private theorem prlimit {k raw answers cpu r} (old : ProcessCpu k)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) : ProcessCpu r.kernel := by
  have h := @dispatch_rel (R := ProcessCpu) (k := k) (nr := 302) (raw := raw)
    (answers := answers) (cpu := cpu) (result := r)
    (handler := Handler.returning fun a => growingStacks (Prlimit64.execute (.decode a)))
    (post := fun _ => True)
  apply (h rfl ?_ (fun before q => tables before q.processes) ran).1
  intro last out accepted
  obtain ⟨_, body, _⟩ := returning_run accepted
  refine ⟨?_, trivial⟩
  apply stack_retries (Q := fun _ v => ProcessCpu v) _ body
  intro c last value grown accepted
  exact CpuWalk.prlimit_cpu_body (Φ := ProcessCpu) (fun copied h => tables h (Quiet.copy copied).processes)
    (fun _ pid resource limit check h => set h pid resource limit (cpu_of_check check)) _
    (tables old grown.quiet.processes) accepted

private theorem committed {s : KernelState} {tid r answers ip sp} (mi : MachineInv s)
    (old : ProcessCpu s.external) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .executes ip sp) {p} (found : r.kernel.process? tid.toProcessId = some p) :
    Llama2c.CpuUnlimited p.limits := by
  obtain ⟨v, before, taskEq, rows⟩ := Sub.ExecIsolation.exec_read mi call nr ran out
    (S := ProcessCpu) old (fun h _ _ => by unfold StackGrowth.grow; split <;> exact tables h rfl)
  have procAt : v.kernel.process? v.task.process = some v.process := by
    simpa only [KernelData.currentProcess?, KernelData.currentTask?, rows.current,
      Option.bind_some, rows.found] using rows.process
  have leader := mi.procs.choose_spec.leaders tid call.task (pendingSyscall_lookup call).2.1
  have groupId : v.fresh.process = tid.toProcessId := by
    have owner : v.fresh.process = call.task.process := by
      rw [rows.fresh,Sub.ExecIsolation.ExecRead.cleared,taskEq]; rfl
    exact owner.trans leader
  have group := rows.group
  rw [groupId, found] at group
  cases Option.some.inj group
  rw [rows.limits, rows.proc_limits]
  exact insertCpu (before _ _ procAt) (fun stack => absurd stack (by decide))

private theorem fork {s : KernelState} {args answers r} (mi : MachineInv s)
    (old : ProcessCpu s.external) (selected : s.external.current = some pid1)
    (ran : Syscalls.execute s.external 57 args answers (Engine.cpuInfo P) = .ok r) :
    ProcessCpu r.kernel := by
  obtain ⟨_, value, last, raw, eq, out⟩ := ForkRows.result_raw mi selected ran
  rcases fork_result_bounds _ _ _ raw with neg | ⟨lo, hi⟩
  · rw [eq, fork_nonpositive_keeps_kernel selected (Int.le_of_lt neg) raw]
    exact old
  · obtain ⟨rest, packet, fresh⟩ := fork_answer_of_positive selected (by omega) raw
    obtain ⟨task, entry, g, sp, ft, fs, cur, ph, group, vm, tab, context, drivers⟩ := fork_success_lookups raw
    obtain ⟨child, newGroup, fields⟩ := Procs.fork_allocation_rows selected cur ph group vm tab context
      drivers packet (show 1 < value.toInt.toNat by omega) (show value.toInt.toNat < pidMaxLimit by omega) fresh raw
    have copied := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
      ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits.allocated_limits) selected cur ph group vm tab context
      drivers packet (show 1 < value.toInt.toNat by omega) (show value.toInt.toNat < pidMaxLimit by omega) fresh raw
    have parent : s.external.process? task.process = some g := by
      simpa only [KernelData.currentProcess?, cur, Option.bind_some] using group
    rw [eq]
    intro pid p row
    by_cases same : pid = (⟨value.toInt.toNat⟩ : Tid).toProcessId
    · subst pid
      rw [row, Option.map_some] at copied
      exact Option.some.inj copied ▸ old _ _ parent
    · simp only [KernelData.process?, fields.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at row
      split at row
      · rename_i equal
        exact (same (Std.LawfulEqOrd.eq_of_compare equal).symm).elim
      · exact old _ _ row

private theorem reply {h s w u answers es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ProcessCpu s.external) (step : Engine.step P s (.reply answers) = .next u es) :
    ProcessCpu u.external := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    suffices raw : ProcessCpu r.kernel from fun _ _ row => back raw (.stored stored) row
    by_cases root : tid = pid1
    · subst tid
      by_cases nr : Engine.syscallNumber call.entry.context = 57
      · exact fork mi old call.selected (nr ▸ ran)
      · exact fun _ _ row => back old (parent _ inv mi call ran (fun yes => (nr yes).elim)) row
    · by_cases setter : Engine.syscallNumber call.entry.context = 302
      · exact prlimit old (setter ▸ ran)
      · intro pid p row
        by_cases installs : Engine.syscallNumber call.entry.context = 59 ∧
            (∃ ip sp, r.outcome = .executes ip sp) ∧ pid = tid.toProcessId
        · obtain ⟨nr, ⟨ip, sp, out⟩, rfl⟩ := installs
          exact committed mi old call nr ran out row
        · exact back old (child_raw _ mi call root ran (fun n => (setter n).elim)
            (fun n ip sp out eq => installs ⟨n, ⟨ip, sp, out⟩, eq⟩)) row
  | @start _ _ _ _ _ _ _ _ _ _ _ _ _ _ groups stored _ _ =>
    exact fun _ _ row => back old ((Back.tables groups).trans (.stored stored)) row
  | @exit _ _ _ _ cur row phase ran done_ _ _ _ _ _ _ _ =>
    exact fun _ _ lookup => back old (exit_reply _ mi cur row phase ran done_) lookup

private theorem history {h s} (reach : Reached installed h s)
    (archive : ∀ e ∈ h, ∃ pre w, Invariant installed pre e.before w ∧ MachineInv e.before) :
    ProcessCpu s.external := by
  induction reach with
  | boot ok loaded =>
    intro pid p row
    have domain := (ProcessDomain.boot loaded).group pid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))
    rcases domain with rfl | nope
    · rw [Sub.KfFields.ExecLimits.boot loaded row]; exact LinuxLemmas.bootOk_installed_cpuUnlimited ok
    · contradiction
  | @snoc pre s d u es earlier step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨_,_,inv,mi⟩ := archive e (by simp [e])
    have old := ih (fun a mem => archive a (List.mem_append_left _ mem))
    by_cases replying : ∃ answers, d = .reply answers
    · obtain ⟨a,rfl⟩ := replying
      exact reply inv mi old step
    · exact fun _ _ row => back old (other_step mi _ step (fun a eq => replying ⟨a,eq⟩)) row

theorem of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ProcessCpu s.external := by
  apply history inv.reached
  intro e mem
  obtain ⟨n, idx⟩ := List.getElem?_of_mem mem
  obtain ⟨_, prior⟩ := inv.prefix n e idx
  exact ⟨_, _, prior, src.prefixMachine e mem⟩

end ProcessCpu
end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases

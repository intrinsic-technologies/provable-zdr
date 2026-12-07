import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Resources
import ProvableZdr.Gate.Proof.Machine.KernelFrame.WriterLimits
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecImage

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open Sub.KfFields.ExecLimits KernelFrame Walk Installs

/-- Every process table entry still records all sixteen limit pairs. -/
def ProcessLimits (k : KernelData) : Prop :=
  ∀ pid p, k.process? pid = some p → p.limits.isComplete = true

namespace ProcessLimits

private theorem back {k u pid} (old : ProcessLimits k) (kept : Back pid k u) {p}
    (found : u.process? pid = some p) : p.limits.isComplete = true := by
  obtain ⟨q, before, same⟩ := Option.map_eq_some_iff.mp (kept p.limits (by simp [found]))
  exact same ▸ old pid q before

private theorem insertLimit {table : ResourceLimits} (complete : table.isComplete = true)
    (resource limit) : ResourceLimits.isComplete (table.insert resource limit) = true := by
  apply List.all_eq_true.mpr
  intro key member
  have prior := List.all_eq_true.mp complete key member
  exact Std.TreeMap.mem_iff_contains.mp (Std.TreeMap.mem_insert.mpr
    (Or.inr (Std.TreeMap.mem_iff_contains.mpr prior)))

private theorem set {k : KernelData} (old : ProcessLimits k) (id resource limit) :
    ProcessLimits (k.modifyProcess id fun p => {p with limits := p.limits.insert resource limit}) := by
  intro pid p found
  rw [Procs.process?_modifyProcess] at found
  split at found
  · obtain ⟨q, slot, rfl⟩ := Option.map_eq_some_iff.mp found
    exact insertLimit (old _ _ slot) _ _
  · exact old _ _ found

private theorem tables {k u : KernelData} (old : ProcessLimits k) (eq : u.processes = k.processes) :
    ProcessLimits u := fun _ _ row => back old (.tables eq) row

private theorem prlimit {k raw answers cpu r} (old : ProcessLimits k)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) : ProcessLimits r.kernel := by
  have h := @dispatch_rel (R := ProcessLimits) (k := k) (nr := 302) (raw := raw)
    (answers := answers) (cpu := cpu) (result := r)
    (handler := Handler.returning fun a => growingStacks (Prlimit64.execute (.decode a)))
    (post := fun _ => True)
  apply (h rfl ?_ (fun before q => tables before q.processes) ran).1
  intro last out accepted
  obtain ⟨_, body, _⟩ := returning_run accepted
  refine ⟨?_, trivial⟩
  apply stack_retries (Q := fun _ v => ProcessLimits v) _ body
  intro c last value grown accepted
  exact prlimit_body (Φ := ProcessLimits) (fun copied h => tables h (Quiet.copy copied).processes)
    (fun _ pid resource limit h => set h pid resource limit) _ (tables old grown.quiet.processes) accepted

private theorem committed {s : KernelState} {tid r answers ip sp} (mi : MachineInv s)
    (old : ProcessLimits s.external) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .executes ip sp) {p} (found : r.kernel.process? tid.toProcessId = some p) :
    p.limits.isComplete = true := by
  obtain ⟨v, before, taskEq, rows⟩ := Sub.ExecIsolation.exec_read mi call nr ran out
    (S := ProcessLimits) old (fun h _ _ => by unfold StackGrowth.grow; split <;> exact tables h rfl)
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
  exact insertLimit (before _ _ procAt) _ _

private theorem fork {s : KernelState} {args answers r} (mi : MachineInv s)
    (old : ProcessLimits s.external) (selected : s.external.current = some pid1)
    (ran : Syscalls.execute s.external 57 args answers (Engine.cpuInfo P) = .ok r) :
    ProcessLimits r.kernel := by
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
    (old : ProcessLimits s.external) (step : Engine.step P s (.reply answers) = .next u es) :
    ProcessLimits u.external := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    suffices raw : ProcessLimits r.kernel from fun _ _ row => back raw (.stored stored) row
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
    ProcessLimits s.external := by
  induction reach with
  | boot ok loaded =>
    intro pid p row
    have domain := (ProcessDomain.boot loaded).group pid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))
    rcases domain with rfl | nope
    · rw [Sub.KfFields.ExecLimits.boot loaded row]; exact (boot_resources ok).1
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
    ProcessLimits s.external := by
  apply history inv.reached
  intro e mem
  obtain ⟨n, idx⟩ := List.getElem?_of_mem mem
  obtain ⟨_, prior⟩ := inv.prefix n e idx
  exact ⟨_, _, prior, src.prefixMachine e mem⟩

end ProcessLimits
end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases

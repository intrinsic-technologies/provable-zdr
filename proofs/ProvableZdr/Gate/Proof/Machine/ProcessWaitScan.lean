import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.Procs.WaitCall
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Transfers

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

/-- Both the initial wait4 and its retry run this scan. When a zombie is collected,
the subsequent status and usage stores may change memory even on an error return. -/
inductive Scan (ctx : Context) (target : WaitTarget) (status usage : BitVec 64) :
    Outcome → Context → Prop where
  | unchanged {last} (v) : last.kernel = ctx.kernel → Scan ctx target status usage (.returns v) last
  | parked {out last} : (block (.child target status usage)).run ctx = .ok (out, last) →
      Scan ctx target status usage out last
  | reaped {last} (v) (caller : Task) (id : ProcessId) (g : Process) (account : ResourceUsage) :
      ctx.kernel.currentTask? = some caller → ctx.kernel.process? id = some g →
      ctx.kernel.parentProcess? g = some caller.process → g.exitStatus.isSome = true →
      MemoryFrame ((ctx.kernel.reapProcess id).modifyProcess caller.process
        (fun p => {p with reapedUsage := p.reapedUsage.add account})) last.kernel →
      Scan ctx target status usage (.returns v) last

/-- Eliminate the wait scan with the caller's choice of memory relation.
Only the status-word store and the optional usage copy follow child reaping. -/
theorem scan_with {ctx last : Context} {target status usage out nohang}
    {R : KernelData → KernelData → Prop} {Q : Outcome → Context → Prop}
    (refl : ∀ k, R k k)
    (usageWrite : ∀ {k c u bytes value}, R k c.kernel →
      (writeUserBytes usage bytes true).run c = .ok (value,u) → R k u.kernel)
    (statusWrite : ∀ {c u word value}, (writeUser32 status word).run c = .ok (value,u) → R c.kernel u.kernel)
    (unchanged : ∀ {u} v, u.kernel = ctx.kernel → Q (.returns v) u)
    (parked : ∀ {u o}, (block (.child target status usage)).run ctx = .ok (o,u) → Q o u)
    (reaped : ∀ {u} v (caller : Task) (id : ProcessId) (g : Process) (account : ResourceUsage),
      ctx.kernel.currentTask? = some caller → ctx.kernel.process? id = some g →
      ctx.kernel.parentProcess? g = some caller.process → g.exitStatus.isSome = true →
      R ((ctx.kernel.reapProcess id).modifyProcess caller.process
        (fun p => {p with reapedUsage := p.reapedUsage.add account})) u.kernel → Q (.returns v) u)
    (ran : ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target status usage nohang).run ctx = .ok (out, last)) : Q out last := by
  rw [Contracts.Attempt.doWait_def] at ran
  obtain ⟨caller, c, read, tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl, callerRow⟩ := Contracts.Attempt.getCurrentTask_run read
  have body := run_get_bind tail
  dsimp only at body
  split at body
  · cases target <;> dsimp only at body <;>
      repeat' first
        | (obtain ⟨rfl, rfl⟩ := Contracts.Attempt.pure_run body; exact unchanged _ rfl)
        | exact parked body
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
          (before : R base.kernel m.kernel)
          (tail : (if usage != 0 then do
              unless ← writeUserBytes usage bytes (checkFullRange := true) do return .returns Errno.EFAULT.result
              pure (.returns v)
            else pure (.returns v) : SysM Outcome).run m = .ok (out, last)) :
          (∃ value, out = .returns value) ∧ R base.kernel last.kernel := by
        split at tail
        · obtain ⟨ok, _, copy, tail⟩ := run_bind_ok (a := writeUserBytes usage bytes true) tail
          cases ok <;> cases tail <;> exact ⟨⟨_, rfl⟩, usageWrite before copy⟩
        · cases tail; exact ⟨⟨_, rfl⟩, before⟩
      have result : (∃ value, out = .returns value) ∧ R base.kernel last.kernel := by
        split at body
        · obtain ⟨word, m, statusRun, body⟩ := run_bind_ok body
          have same := (Contracts.Attempt.statusWord_spec statusRun).1
          obtain ⟨ok, _, copied, body⟩ := run_bind_ok body
          have stored := statusWrite copied
          rw [same] at stored
          split at body
          · cases body; exact ⟨⟨_, rfl⟩, stored⟩
          · exact finish stored body
        · exact finish (refl _) body
      obtain ⟨⟨v, rfl⟩, frame⟩ := result
      rw [changed] at frame
      exact reaped v caller id g _ callerRow found (beq_iff_eq.mp parent) (by simp [died]) frame

theorem scan {ctx last : Context} {target status usage out nohang}
    (ran : ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target status usage nohang).run ctx = .ok (out, last)) : Scan ctx target status usage out last := by
  exact scan_with MemoryFrame.refl (fun before copy => before.trans (MemoryFrame.write copy))
    (fun written => MemoryFrame.scalar written) Scan.unchanged (fun blocked => .parked blocked)
    (fun v caller id g account => Scan.reaped v caller id g account) ran

theorem nonInit {k : KernelData} {pid g caller} (init : InitParent k)
    (found : k.process? pid = some g) (parent : k.parentProcess? g = some caller) :
    pid ≠ .namespaceInit := by
  rintro rfl
  simp [KernelData.parentProcess?, init g found] at parent

end ProvableZdr.Gate.Proof.Procs.WaitCall

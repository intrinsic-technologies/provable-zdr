import ProvableZdr.Llama2c.Calls.DataBudget
import ProvableZdr.Llama2c.Launch.Safety

namespace ProvableZdr.Llama2c.Calls.DataBudget
open X86 X86.Machine LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec.Llama2c

/-- The process actually selected by the current task holds the release's data limit. -/
def HasLimit (m : KernelData) : Prop :=
  ∃ proc, m.currentProcess?=some proc ∧ ∃ limit, proc.limits[RLIMIT_DATA]?=some limit ∧ limit.soft.toNat=dataLimit

theorem limitAtLaunch {s tid launch input body sys user tty ckpt tok}
    (h : L2LaunchFor elfBytes s tid launch input body sys user tty ckpt tok) : HasLimit s.external := by
  have resource := h.limits.2.2
  obtain ⟨program,choice,_,_,loaded⟩ := h.loaded
  obtain ⟨interpreter,rfl⟩ := load_eq_build program input launch choice tid loaded
  obtain ⟨task,found,_,_,process,_⟩ := build_task program input launch choice tid interpreter
  let group : Process := {Process.afterExec launch.keptLimits launch.inherited.ignoredSignals with
    externalParent := launch.inherited.parentTgid.map .pid, childSubreaper := launch.inherited.childSubreaper,
    unkillableCleared := launch.inherited.unkillableCleared && tid.toProcessId == ProcessId.namespaceInit}
  have current : (Loader.build Spec.P program input launch choice tid interpreter).external.currentProcess?=
      some group := by
    unfold KernelData.currentProcess? KernelData.currentTask?
    rw [build_current,Option.bind_some,found,Option.bind_some,process]
    change ((∅ : Std.TreeMap ProcessId Process).insert tid.toProcessId group).get? tid.toProcessId=some group
    rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self]
  refine ⟨group,current,?_⟩
  change (launch.inherited.limits.get? RLIMIT_DATA).map (fun limit => limit.soft.toNat) = some dataLimit at resource
  cases lim : launch.inherited.limits.get? RLIMIT_DATA with
  | none => rw [lim] at resource; contradiction
  | some val =>
    rw [lim,Option.map_some] at resource
    refine ⟨val,?_,Option.some.inj resource⟩
    change launch.keptLimits[RLIMIT_DATA]?=some val
    rw [Std.TreeMap.get?_eq_getElem?] at lim
    unfold Loader.Launch.keptLimits
    split
    · rw [Std.TreeMap.getElem?_insert]; exact lim
    · exact lim

theorem HasLimit.process {m} (h : HasLimit m) : ∃ proc, m.currentProcess?=some proc := by
  obtain ⟨p,found,_⟩ := h; exact ⟨p,found⟩

theorem HasLimit.lower {m} (h : HasLimit m) {proc lim}
    (current : m.currentProcess?=some proc) (found : proc.limits[RLIMIT_DATA]?=some lim) : dataLimit≤lim.soft.toNat := by
  obtain ⟨p,hp,l,hl,value⟩ := h
  have pEq := Option.some.inj (hp.symm.trans current)
  subst proc
  have lEq := Option.some.inj (hl.symm.trans found)
  subst lim
  exact Nat.le_of_eq value.symm

/-- Heap syscalls may change task phase and expire timers. R9 still keeps
    the current process, hence both HeapSys.process and the soft limit. -/
theorem HasLimit.afterHeap {c m n H depth} (h : HasLimit m) (frame : Mallocng.HeapFrame c m n H depth) : HasLimit n := by
  unfold HasLimit at *
  rw [frame.kernel.currentProcess]
  exact h

theorem HasLimit.afterWrites {m n W} (h : HasLimit m) (frame : KeptBytes m n W) : HasLimit n := by
  obtain ⟨_,eq⟩ := frame.eq
  rw [eq]; exact h

end ProvableZdr.Llama2c.Calls.DataBudget

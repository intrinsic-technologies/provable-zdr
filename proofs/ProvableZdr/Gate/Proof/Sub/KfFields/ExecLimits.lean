import Std.Data.DTreeMap.Internal.Model
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs
open Std.DTreeMap.Internal

/-- Reinstalling an existing pair leaves the concrete resource-limit tree
unchanged. This gives literal equality of the maps used by the two loaders. -/
private theorem same_insert_tree (t : Impl Nat (fun _ => ResourceLimit)) (balanced : t.Balanced)
    (k : Nat) (v : ResourceLimit) (found : Impl.Const.get? t k = some v) :
    (t.insert k v balanced).impl = t := by
  induction t with
  | leaf => cases found
  | inner sz key val l r left right =>
    cases cmp : compare k key with
    | eq =>
      have id : k = key := Std.LawfulEqOrd.eq_of_compare cmp
      subst key
      simp only [Impl.Const.get?,cmp,Option.some.injEq] at found
      cases found
      simp only [Impl.insert,cmp]
    | lt =>
      simp only [Impl.Const.get?,cmp] at found
      have sub := left balanced.left found
      simp only [Impl.insert,cmp]
      generalize eq : l.insert k v balanced.left = rec_
      cases rec_ with
      | mk d hb hl hh =>
        rw [eq] at sub
        change d = l at sub
        subst d
        exact Impl.balanceL_eq_balance.trans (Impl.balance_eq_inner balanced)
    | gt =>
      simp only [Impl.Const.get?,cmp] at found
      have sub := right balanced.right found
      simp only [Impl.insert,cmp]
      generalize eq : r.insert k v balanced.right = rec_
      cases rec_ with
      | mk d hb hl hh =>
        rw [eq] at sub
        change d = r at sub
        subst d
        exact Impl.balanceR_eq_balance.trans (Impl.balance_eq_inner balanced)

private theorem insert_same {limits : ResourceLimits} {k v} (found : limits.get? k = some v) :
    limits.insert k v = limits := by
  obtain ⟨⟨tree,wf⟩⟩ := limits
  exact congrArg Std.TreeMap.mk (Std.DTreeMap.mk.injEq _ _ _ _ |>.mpr (same_insert_tree tree wf.balanced k v found))

theorem kept_of_nonsecure (l : Loader.Launch) (secure : l.secure = false) :
    l.keptLimits = l.inherited.limits := by
  cases row : l.inherited.limits[RLIMIT_STACK]? with
  | none =>
    simp [Loader.Launch.keptLimits,Loader.Launch.keptStackLimit,ResourceLimits.limit,row,Recorded.ofOption,Recorded.map,Recorded.toOption]
  | some lim =>
    have same : ({lim with soft := BitVec.ofNat 64 lim.soft.toNat} : ResourceLimit) = lim := by cases lim; simp
    simpa [Loader.Launch.keptLimits,Loader.Launch.keptStackLimit,Loader.Launch.execStackLimit,secure,
      Loader.Launch.stackLimit,Loader.Launch.stackLimit?,ResourceLimits.limit,row,same,Recorded.ofOption,Recorded.map,Recorded.toOption] using insert_same (show l.inherited.limits.get? RLIMIT_STACK = some lim from row)

theorem boot {b s p} (loaded : sBoot installed gateElf b = some s)
    (process : s.external.process? .namespaceInit = some p) : p.limits = b.limits := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  change (Loader.loadInit _ _ _ _ _ _ _).toOption = some s at loaded
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  cases Option.some.inj process
  exact kept_of_nonsecure _ rfl

open LinuxUser.Syscalls

private theorem allocated_limits {c out : Context} {v : BitVec 64} {owner task entry group parent files fs n rest}
    (current : c.kernel.current = some owner) (caller : c.kernel.currentTask? = some task)
    (pending : task.phase = .syscall entry) (process : c.kernel.currentProcess? = some group)
    (space : c.kernel.currentSpace? = some parent) (table : c.kernel.currentFileTable? = some files)
    (context : c.kernel.currentFsContext? = some fs)
    (drivers : c.kernel.driverLeavesUnspecified .fork = false)
    (answers : c.answers = .value n :: rest) (lo : 1 < n) (hi : n < pidMaxLimit)
    (fresh : c.kernel.pidInUse ⟨n⟩ = false)
    (ran : Fork.execute.run c = .ok (v,out)) :
    (out.kernel.process? (⟨n⟩ : Tid).toProcessId).map Process.limits = some group.limits := by
  -- lean-x86: the allocation rows (`Procs.fork_allocation_rows`) read the clone's choice.
  obtain ⟨child, childGroup, rows⟩ := Procs.fork_allocation_rows current caller pending process space
    table context drivers answers lo hi fresh ran
  have at_ : out.kernel.process? (⟨n⟩ : Tid).toProcessId = some childGroup := by
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert_self]
  rw [at_]
  exact congrArg some rows.limits

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits

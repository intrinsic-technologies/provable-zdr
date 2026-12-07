import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerStore

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A copy-on-write repair installs a physical backing page. Any later mapping
with missing backing is exactly the pre-existing mapping at that address. -/
private theorem missing {k u : KernelData} {id n sid addr m} (cow : k.copyFilePage id n = some u)
    (hit : u.mappingAt? sid addr = some m) (hole : m.backing = none) : k.mappingAt? sid addr = some m := by
  unfold KernelData.copyFilePage at cow
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cow
  obtain ⟨sp,vm,⟨copy,b⟩,fixed,rfl⟩ := cow
  unfold KernelData.mappingAt? at hit ⊢
  by_cases same : id = sid
  · subst id
    rw [LinuxUserProofs.Execution.modifySpace_self] at hit
    change ((k.space? sid).map _).bind _ = _ at hit
    rw [vm,Option.map_some,Option.bind_some] at hit
    rw [vm,Option.bind_some]
    by_cases page : addr / BackingStore.pageSize = n
    · have resident : copy.backing ≠ none := by
        unfold AddressSpace.copyFilePage at fixed
        repeat' split at fixed
        all_goals cases fixed
        exact nofun
      change ((sp.setPage n (.ofMapping copy)).mapping? (addr / BackingStore.pageSize)) = _ at hit
      rw [page] at hit
      unfold AddressSpace.mapping? at hit
      simp only [AddressSpace.setPage,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,
        Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨data,atData,reg,_,rfl⟩ := hit
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp atData
      exact (resident hole).elim
    · simp only [AddressSpace.mappingAt?,AddressSpace.mapping?,AddressSpace.setPage,
        Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify] at hit ⊢
      rw [ite_eq_right (by simpa using Ne.symm page)] at hit
      exact hit
  · rw [TwoProcessFrame.modifySpace_peer _ same _] at hit
    exact hit

private theorem keepRanges {k u t ac bs completed left} (edits : KernelFrame.StoreEdits k u)
    (checked : copyRanges k t ac bs completed left) : copyRanges u t ac bs completed left := by
  induction edits with
  | refl => exact checked
  | page cow =>
    apply copyRanges_of_mapping checked
    intro b mem i bound m hit allow gap
    have absent := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gap).1).1
    refine ⟨m,missing cow hit absent,allow,?_⟩
    cases Procs.MemoryFrame.page cow
    exact gap
  | backing _ _ =>
    exact copyRanges_of_mapping checked (fun _ _ _ _ m hit allow gap => ⟨m,hit,allow,gap⟩)
  | trans _ _ first second => exact second (first checked)

theorem waitArgs_stores {s : KernelState} {k u id t e w} (edits : KernelFrame.StoreEdits k u)
    (checked : waitArgs {s with external := k} id t e w) : waitArgs {s with external := u} id t e w := by
  cases w <;> first | exact checked | exact keepRanges edits checked | skip
  case socket sw =>
    cases sw <;> first | exact checked | skip
    rename_i vs
    cases vs <;> first
        | exact checked
        | exact keepRanges edits checked
        | exact ⟨keepRanges edits checked.1,checked.2⟩

theorem storeQuiet {k u : KernelData} (edits : KernelFrame.StoreEdits k u) : Quiet k u := by
  induction edits with
  | refl => exact .refl _
  | @page k u id n copied => simpa only [copied,Option.getD_some] using Quiet.cow_page k id n
  | backing _ _ => exact .backing _ _
  | trans _ _ first second => exact first.trans second

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies

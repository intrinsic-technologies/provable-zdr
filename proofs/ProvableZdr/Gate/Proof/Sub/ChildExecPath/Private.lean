import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentSpace
import ProvableZdr.Gate.Proof.Sub.KfFields.TailFork
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkStore

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack KernelFrame.ForkCopy

/-- The physical backing of every mapped child page stays outside the parent's
address space and the filesystem. This includes code, data, and the stack. -/
def PrivateMappings (s : KernelState) (tid : Tid) : Prop :=
  ∀ t, s.external.task? tid = some t → ∀ sp, s.external.space? t.space = some sp →
    ∀ a m pb, sp.mappingAt? a = some m → m.backing = some pb → ChildPage s.external pb

private theorem raw_of_mapped {sp : AddressSpace} {a m pb}
    (mapped : sp.mappingAt? a = some m) (back : m.backing = some pb) :
    (sp.pages[a/BackingStore.pageSize]?).bind (·.backing) = some pb := by
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at mapped
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at mapped
  obtain ⟨data,pte,⟨start,r⟩,_,rfl⟩ := mapped
  change (sp.pages.get? (a/BackingStore.pageSize)).bind _ = _
  rw [pte,Option.bind_some]
  exact back

theorem private_at_fork {h s w u es answers tid args} (inv : Invariant installed h s w)
    (mi : MachineInv s) (valid : ParentBssValid s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) : PrivateMappings u tid := by
  obtain ⟨parent,sp,born,parentRow,parentVm,childRow,childVm,storage,rows⟩ :=
    KernelFrame.fork_storage_rows inv mi step seen above
  rw [valid.pid1Space _ parentRow] at parentVm
  intro t found vm space a m pb mapped back
  cases Option.some.inj (childRow.symm.trans found)
  cases Option.some.inj (space.symm.trans childVm)
  have resident := raw_of_mapped mapped back
  have fresh : s.external.backing.nextPage ≤ pb := by
    apply Nat.le_of_not_gt
    intro low
    have old := KfFields.TailAliases.fork_cache_origin low mapped back
    exact KernelFrame.fork_child_omits_parent_page inv mi valid step seen above parentVm old back
      _ childRow _ childVm _ resident
  refine ⟨fun v now q hit => ?_,fun file => ?_,?_⟩
  · exact (Nat.not_le_of_lt (mi.peerPages.2.parent v (rows.space.symm.trans now) q pb hit)) fresh
  · rw [rows.files] at file
    exact Nat.not_le_of_lt (mi.peerPages.2.files pb file) fresh
  · rw [storage]
    exact duplicate_pages_below_cursor _ _ (valid.allocated sp parentVm) _ pb resident

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

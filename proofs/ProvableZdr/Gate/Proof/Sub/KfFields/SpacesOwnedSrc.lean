import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedStep
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedDevices
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedGroup
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedExec
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedIO
import ProvableZdr.Gate.Proof.Machine.Carried
import LinuxUserProofs.VM.SyscallCommon

/-! # Every resident page of every address space is allocated

`SpacesOwned` is a carried fact: it holds at boot (`owned_boot`) and every accepted step keeps
it (`spacesOwned_step`, the `ModelOwned*` case split on the owner fact without the inode-7
premise). `PageAlloc` bounds space zero and the space of every non-init task by the backing
cursor, so together they bound every space (`spaces_pages_below_of_source`). This file stays
below `Machine/HistoryInduction`; `SpacesOwned.lean` adds the global `spaces_pages_below`. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Spaces
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

/-- Every accepted step keeps each address space space zero or the space of a live non-init
task. The induction supplies the source ownership. -/
theorem spacesOwned_step {h s w u d es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : SpacesOwned s.external) (step : Engine.step P s d = .next u es) : SpacesOwned u.external := by
  apply spacesOwned_step_of_handlers inv mi old _ step
  intro tid answers r call _ fork pause raw
  have listed := KernelFrame.pending_census mi call
  by_cases memory : (Engine.syscallNumber call.entry.context).toNat ∈ [9,10,11,12]
  · exact MapCall.dispatch inv mi old call memory raw
  by_cases admin : (Engine.syscallNumber call.entry.context).toNat ∈ [3,8,33,42,61,117,119,158,218,228,230,302,318]
  · exact OwnedAdmin.dispatch mi old call admin raw
  by_cases devices : (Engine.syscallNumber call.entry.context).toNat ∈ [2,16,41,62,293]
  · exact OwnedDevices.dispatch inv mi old call devices raw
  by_cases io : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20]
  · exact OwnedIO.dispatch mi old call io raw
  have terminal : (Engine.syscallNumber call.entry.context).toNat ∈ [34,57,59,231] :=
    (show ∀ n ∈ childReplyNumbers, n ∉ [9,10,11,12] → n ∉ [3,8,33,42,61,117,119,158,218,228,230,302,318] →
      n ∉ [2,16,41,62,293] → n ∉ [0,1,19,20] → n ∈ [34,57,59,231] by decide)
      _ listed memory admin devices io
  simp only [List.mem_cons,List.not_mem_nil,or_false] at terminal
  rcases terminal with n | n | n | n
  · exact (pause (BitVec.eq_of_toNat_eq n)).elim
  · exact (fork (BitVec.eq_of_toNat_eq n)).elim
  · exact OwnedExec.dispatch inv mi old call (BitVec.eq_of_toNat_eq n) raw
  · exact OwnedGroup.dispatch inv mi old call (BitVec.eq_of_toNat_eq n) raw

/-- Every address space of a reached state is space zero or the space of a live non-init task. -/
theorem spacesOwned_carried {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SpacesOwned s.external :=
  SourceFacts.carried (X := fun _ s => SpacesOwned s.external)
    (fun _ loaded => owned_boot loaded)
    (fun inv src old accepted => spacesOwned_step inv src.machine old accepted) inv src

/-- An owned space with the page-allocation bound has every resident page below the cursor. -/
theorem pages_below_of_owned {k : KernelData} (owned : SpacesOwned k) (alloc : PageAlloc k) :
    ∀ sid sp, k.space? sid = some sp → ∀ a p, VM.backingPage sp a = some p → p < k.backing.nextPage := by
  intro sid sp found a p atByte
  obtain ⟨data, cell, back⟩ := VM.backingPage_page atByte
  have page : (sp.pages[a / BackingStore.pageSize]?).bind (·.backing) = some p := by
    simp only [←Std.TreeMap.get?_eq_getElem?, cell, Option.bind_some, back]
  rcases owned sid sp found with rfl | ⟨tid, t, other, row, rfl, _⟩
  · exact alloc.parent sp found _ p page
  · exact (alloc.peers tid t other row).2 sp found _ p page

/-- Every resident page of every address space at an edge source lies below the backing cursor. -/
theorem spaces_pages_below_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ sid sp, s.external.space? sid = some sp → ∀ a p, VM.backingPage sp a = some p →
      p < s.external.backing.nextPage :=
  pages_below_of_owned (spacesOwned_carried inv src) src.machine.peerPages.2

end ProvableZdr.Gate.Proof.Sub.KfFields.Spaces

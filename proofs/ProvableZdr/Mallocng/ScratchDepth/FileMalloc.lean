import ProvableZdr.Mallocng.ScratchDepth.DedicatedContract
import ProvableZdr.Mallocng.ScratchDepth.GroupedRoutes

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open Malloc Malloc.Public

abbrev fileMallocSpec (Rule : KernelState × Decision → Prop) :=
  mallocBranchSpec 720 (fun _ n => n=1264) Rule

/-- A 1,264-byte FILE selects class 21. Its odd class prevents promotion.
The group size excludes a recursive parent call for every use count. -/
theorem file_parent_excluded {c s rs t} (size : request c=1264) (site : Parent101 c s rs t) : False := by
  cases site with
  | mk _ h nested _ _ _ _ _ _ _ _ _ =>
    have chosen := h.input.chosen
    rw [size] at chosen
    have base : AllocSlot.parentClass ((1264+3)/16) = 21 := by decide
    simp only [ChosenClass,base] at chosen
    rcases chosen with rfl | ⟨_,_,even,_⟩
    · exact (Nat.not_le_of_lt (file_group_must_map _)) nested
    · contradiction

/-- At the exported malloc entry a 1,264-byte FILE allocation has a 720-byte
return frame, including first allocation from a cold heap and kernel refusals. -/
theorem public_malloc_file_scratch_le (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "malloc" (fileMallocSpec Rule) := by
  apply public_malloc_branch_at_depth
  have metas := refined (refined AM.am_satisfies_sites amDF) am_frame
  obtain ⟨a,slot⟩ := grouped_routes publicMetaRoom.slot metas
  intro limit
  refine ⟨560+256+a+272,?_⟩
  intro c args m _ pre s
  obtain ⟨rfl,rfl⟩ := pre.1.holds
  refine ⟨_,enter c s,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid task α obs acc
  rcases entry_cases_at_depth (depth:=720) (Rule:=Rule) (by decide) (by decide) pre.1 promote with
    ⟨o,run,post⟩ | ⟨t,path,case⟩
  · have tail := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S:=fileMallocSpec Rule) (L:=L)
      (s:=s) (tid:=tid) (obs:=obs) (acc:=acc) run rfl (fun hi => hi.enterFn (enter c []))
      post (malloc_expiry_at_depth 720 Rule c [])
    simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
    exact tail.mono (by omega)
  · obtain ⟨n,hn,steps⟩ := path
    have size : request c=1264 := pre.2.1
    rcases case with dedicated | play
    · cases dedicated with
      | entry large _ _ _ => rw [size] at large; exact False.elim ((by decide : ¬ mmapThreshold≤1264) large)
    · cases play with
      | entry small chosen regs =>
        have tail := slot pre.1 (L:=L) (s:=s) (.entry small chosen regs) task obs acc _ 272 (by
          intro zs u finish
          rcases finish with done | parent
          · exact footer_game_at_depth (by decide) (by decide) pre.1 pre.2.2 done obs acc
          · exact False.elim (file_parent_excluded size parent))
        simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
        exact (CallsInvariant.steps (fun hi => hi.enterFn (enter c s)) (steps.append s) tail).mono (by omega)

end ProvableZdr.Mallocng.ScratchDepth

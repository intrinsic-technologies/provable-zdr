import ProvableZdr.Mallocng.Public.DedicatedAssembly
import ProvableZdr.Mallocng.Public.Entry
import ProvableZdr.Mallocng.ScratchDepth.MallocPublic

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open Malloc Malloc.Public

abbrev dedicatedMallocSpec (Rule : KernelState × Decision → Prop) :=
  mallocBranchSpec dedicatedDepth (fun _ n => mmapThreshold ≤ n) Rule

/-- Use the dedicated path on every large request, including immediate oversize
rejections, mmap refusals and cleanup after an unsuccessful metadata call. -/
theorem public_dedicated_of_meta (promotion : Promote)
    (room : ∀ c, HeapPre c c.call.args c.call.mem → DedicatedRoomAt c)
    (metas : SatisfiesCalls image "__malloc_alloc_meta" metaCallerSpec)
    (Rule : KernelState × Decision → Prop) : SatisfiesCalls image "malloc" (dedicatedMallocSpec Rule) := by
  apply public_malloc_branch_at_depth
  obtain ⟨d,edge⟩ := dedicated_edge_at_depth room metas
  intro limit
  refine ⟨560 + 256 + d + 272,?_⟩
  intro c args m _ pre s
  obtain ⟨rfl,rfl⟩ := pre.1.holds
  refine ⟨_,enter c s,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid task α obs acc
  rcases entry_cases_at_depth (depth := dedicatedDepth) (Rule := Rule) (by decide) (by decide) pre.1 promotion with
    ⟨o,run,post⟩ | ⟨t,path,case⟩
  · have tail := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := dedicatedMallocSpec Rule) (L := L)
      (s := s) (tid := tid) (obs := obs) (acc := acc) run rfl (fun hi => hi.enterFn (enter c []))
      post (malloc_expiry_at_depth dedicatedDepth Rule c [])
    simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
    exact tail.mono (by omega)
  · obtain ⟨n,hn,steps⟩ := path
    rcases case with site | site
    · cases site with
      | entry large bounded arg regs =>
        have tail := edge pre.1 (L := L) (s := s) (.entry large bounded arg regs) task obs acc _ 272
          (fun _ _ finish => footer_game_at_depth (by decide) (by decide) pre.1 pre.2.2 finish obs acc)
        simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
        exact (CallsInvariant.steps (fun hi => hi.enterFn (enter c s)) (steps.append s) tail).mono (by omega)
    · cases site with
      | entry small _ _ => exact False.elim ((Nat.not_lt_of_ge pre.2.1) small)

end ProvableZdr.Mallocng.ScratchDepth

import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseCore
import ProvableZdr.Gate.Proof.Sub.Kept.SessionErrCore

/-! # Descriptor stores grouped by their source-facts proofs

The session-pointer rows cover 93 of the 182 loose stores. The reap-error row covers
`0x4039a1`. The four remaining groups contain 9 exit-wipe stores, 55 main-loop stores,
17 phase-loop stores and 7 library stores. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate

def wipeStorePCs : List Nat :=
  [0x4013c0, 0x4013d0, 0x4013d3, 0x4013d7, 0x4013db, 0x4013df, 0x4013e3, 0x4013e7, 0x4013eb]

def mainLoopPCs : List Nat :=
  [0x400699, 0x400dda, 0x400df2, 0x400df5, 0x400df9, 0x400dfd, 0x400e01, 0x400e05, 0x400e09,
   0x400e0d, 0x400eef, 0x400f07, 0x400f0a, 0x400f0e, 0x400f12, 0x400f16, 0x400f1a, 0x400f1e,
   0x400f22, 0x40101c, 0x401034, 0x401037, 0x40103b, 0x40103f, 0x401043, 0x401047, 0x40104b,
   0x40104f, 0x401091, 0x401094, 0x401098, 0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac,
   0x4010b0, 0x4010b4, 0x4010b8, 0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0,
   0x4010d4, 0x4010d8, 0x4010ff, 0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a,
   0x40112e, 0x401132]

def phaseLoopPCs : List Nat :=
  [0x401270, 0x401280, 0x401283, 0x401287, 0x40128b, 0x40128f, 0x401293, 0x401297, 0x40129b,
   0x4030a5, 0x4030aa, 0x4030af, 0x4030b4, 0x4030b9, 0x4030be, 0x4030c3, 0x4030c8, 0x403a1a]

def libStorePCs : List Nat := [0x406704, 0x406709, 0x40670f, 0x406807, 0x406813, 0x40681c, 0x400487]

def fdMainPCs : List Nat := mainLoopPCs.filter fun pc => pc != 0x400699

def fdPhasePCs : List Nat := phaseLoopPCs.filter fun pc => pc != 0x403a1a

def fdLibPCs : List Nat := [0x406704, 0x406709, 0x40670f, 0x406807, 0x406813, 0x40681c, 0x40042e]

/-- Every loose store is in one of the five groups. -/
theorem loose_groups : slotLoosePCs.all (fun pc => rbxStorePCs.contains pc || wipeStorePCs.contains pc ||
    mainLoopPCs.contains pc || phaseLoopPCs.contains pc || libStorePCs.contains pc) = true := by
  decide +kernel

/-- Every loose descriptor store is in one of the six groups. -/
theorem fd_groups : fdLoosePCs.all (fun pc => fdRbxStorePCs.contains pc || wipeStorePCs.contains pc ||
    fdMainPCs.contains pc || fdPhasePCs.contains pc || fdLibPCs.contains pc || pc == 0x4039a1) = true := by
  decide +kernel

/-- The exit-wipe, main, phase and library loop proofs complete the descriptor-store census. -/
theorem fdLooseStores_src_of_groups
    (wipe : ∀ pc ∈ wipeStorePCs, FdStoreKeepsS pc)
    (main : ∀ pc ∈ fdMainPCs, FdStoreKeepsS pc)
    (phase : ∀ pc ∈ fdPhasePCs, FdStoreKeepsS pc)
    (lib : ∀ pc ∈ fdLibPCs, FdStoreKeepsS pc) : FdLooseStoresS := by
  intro pc mem
  show FdStoreKeepsS pc
  have group := List.all_eq_true.mp fd_groups pc mem
  simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at group
  rcases group with ((((rbx | w) | m) | p) | l) | rfl
  · exact @fd_rbx_stores_keepS pc rbx
  · exact @wipe pc w
  · exact @main pc m
  · exact @phase pc p
  · exact @lib pc l
  · exact @Session.fd_4039a1S

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose

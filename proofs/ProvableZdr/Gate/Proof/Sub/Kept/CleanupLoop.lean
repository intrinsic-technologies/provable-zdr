import ProvableZdr.Gate.Proof.Sub.Kept.CleanupRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.TailKeeps

/-! # The fd loop of `Request::cleanup`: induction, store, and the library stores

`loop_inv` is the induction over the history (the CALL's return point `0x4004cc` reads the
walk's archive). `store487_rax` reads
`rax ∈ [0x451080, 0x451094]` off the walk at `movl $-1,(%rax)` (`0x400487`), so the store writes
inside the pipe pair `[0x451080, 0x451098)` (`cleanup_400487`).

`libStores_keep`: the seven library stores keep the child slot bytes (`SlotLoose.StoreKeeps`).
`libStores_keepFd`: all but `0x400487` (a pipe writer) keep the BSS descriptor bytes, and so does
`movq $0,0x18(%rbp)` at `0x40042e` (`cleanup_40042e`, `CleanupRows`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.LibStores
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept
open Pid1Entries.Phase (ctxOf here_of anchor_step pc_of_at)
open Pid1Entries.Tail (rv rv_add effectAt taken4 taken5 eq_zero_iff sub_eq_zero_iff)

/-! ### The store at `0x400487` -/

/-- `movl $-1,(%rax)` at `0x400487` writes inside `[0x451080, 0x451098)`. -/
theorem cleanup_400487 : StoreKeepsQ (fun a => a < 0x451080 ∨ 0x451098 ≤ a) 0x400487 := by
  exact fun inv _ _ => cleanup_400487S inv inv.sourceFacts

/-! ### The library stores -/

/-- The seven library stores keep the child slot bytes (`ACTIVE`, `[0x451098, 0x4510a0)`). -/
theorem libStores_keep : ∀ pc ∈ libStorePCs, SlotLoose.StoreKeeps pc := by
  exact fun pc mem {h s w i u es} inv _ _ => libStores_keepS pc mem inv inv.sourceFacts

/-- The same, with `0x40042e` (`Request::cleanup`'s `movq $0,0x18(%rbp)`) added. -/
theorem libStores_keepFd' :
    ∀ pc ∈ 0x40042e :: libStorePCs, pc ≠ 0x400487 → StoreKeepsQ BssFdAddress pc :=
  fun pc mem ne {h s w i u es} inv _ _ => libStores_keepFdS' pc mem ne inv inv.sourceFacts

end ProvableZdr.Gate.Proof.Sub.Kept.LibStores

import ProvableZdr.Mallocng.AllocSlot.MapSizeTests
import ProvableZdr.Llama2c.Img.Evals185

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

private def Choice (v w : Regs) : Prop :=
  (word w 10 = word v 10 ∧ word w 3 = word v 3) ∨
  (word w 10 = mapRound (word v 7) 20 ∧ word w 3 = 1 ∧
    ((mapRound (word v 7) 20).toNat < (word v 13 + 16).toNat ∨ 16384 ≤ (mapRound (word v 7) 20).toNat))

private theorem Choice.before {v w z} (c : Choice w z) (k : MapPlanKeeps v w)
    (group : word w 10 = word v 10) (count : word w 3 = word v 3) : Choice v z := by
  simpa only [Choice, k.request, k.stride, group, count] using c

private abbrev Reaches (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) (n : Nat) : Prop :=
  ∃ w, StepsLe image n (blk b body v m s) (blk 65 Fn.alloc_slot.b65 w m s) ∧ Choice v w ∧ MapPlanKeeps v w

private theorem oneSlot (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (size : word v 0 = mapRound (word v 7) 20)
    (cause : (word v 0).toNat < (word v 13 + 16).toNat ∨ 16384 ≤ (word v 0).toNat) :
    Reaches 64 Fn.alloc_slot.b64 v m s 8 := by
  obtain ⟨w, step, len, count, keep⟩ := b64_oneSlot v m s
  exact ⟨w, StepsLe.blockAt func_alloc_slot step (by decide), .inr ⟨len.trans size, count, size ▸ cause⟩, keep⟩

private theorem usageChoice (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (size : word v 0 = mapRound (word v 7) 20) (large : 16384 ≤ (word v 0).toNat) :
    Reaches 63 Fn.alloc_slot.b63 v m s 16 := by
  obtain ⟨w, path, one, len, count, keep⟩ := b63_usageTest v m s
  rcases path with done | step
  · exact ⟨w, StepsLe.blockAt func_alloc_slot done (by decide), .inl ⟨len,count⟩, keep⟩
  · obtain ⟨x, rest, choice, kept⟩ := oneSlot w m s (by rw [one, keep.request, size]) (.inr (one ▸ large))
    exact ⟨x, (StepsLe.blockAt (n:=8) func_alloc_slot step (by decide)).trans rest, choice.before keep len count, keep.trans kept⟩

private theorem pageChoice (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (size : word v 0 = mapRound (word v 7) 20) : Reaches 62 Fn.alloc_slot.b62 v m s 24 := by
  obtain ⟨w, path, one, len, count, keep⟩ := b62_fourPages v m s
  rcases path with done | ⟨step, large⟩
  · exact ⟨w, StepsLe.blockAt func_alloc_slot done (by decide), .inl ⟨len,count⟩, keep⟩
  · obtain ⟨x, rest, choice, kept⟩ := usageChoice w m s (by rw [one, keep.request, size]) (one ▸ large)
    exact ⟨x, (StepsLe.blockAt (n:=8) func_alloc_slot step (by decide)).trans rest, choice.before keep len count, keep.trans kept⟩

private theorem individualChoice (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    Reaches 61 Fn.alloc_slot.b61 v m s 40 := by
  obtain ⟨w, path, one, len, count, keep⟩ := b61_individual v m s
  have size : word w 0 = mapRound (word w 7) 20 := by rw [keep.request, one]
  rcases path with ⟨step, short⟩ | step
  · obtain ⟨x, rest, choice, kept⟩ := oneSlot w m s size (.inl (by rw [one, keep.stride]; exact short))
    exact ⟨x, ((StepsLe.blockAt (n:=16) func_alloc_slot step (by decide)).trans rest).mono (by decide), choice.before keep len count, keep.trans kept⟩
  · obtain ⟨x, rest, choice, kept⟩ := pageChoice w m s size
    exact ⟨x, (StepsLe.blockAt (n:=16) func_alloc_slot step (by decide)).trans rest, choice.before keep len count, keep.trans kept⟩

private theorem countChoice (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    Reaches 60 Fn.alloc_slot.b60 v m s 48 := by
  obtain ⟨w, path, len, count, keep⟩ := b60_mapCount v m s
  split at path
  · exact ⟨w, StepsLe.blockAt func_alloc_slot path (by decide), .inl ⟨len,count⟩, keep⟩
  · obtain ⟨x, rest, choice, kept⟩ := individualChoice w m s
    exact ⟨x, (StepsLe.blockAt (n:=8) func_alloc_slot path (by decide)).trans rest, choice.before keep len count, keep.trans kept⟩

/-- From the rounded group-size computation through both individual-size
tests to the call block, retaining the callee saves and the original request. -/
theorem group_map_choice (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 64 (blk 59 Fn.alloc_slot.b59 v m s) (blk 65 Fn.alloc_slot.b65 w m s) ∧ MapPlanKeeps v w ∧
      ((word w 10 = mapRound (word v 2 * word v 13) 16 ∧ word w 3 = word v 3) ∨
       (word w 10 = mapRound (word v 7) 20 ∧ word w 3 = 1 ∧
        ((mapRound (word v 7) 20).toNat < (word v 13 + 16).toNat ∨ 16384 ≤ (mapRound (word v 7) 20).toNat))) := by
  obtain ⟨w, path, len, count, keep⟩ := b59_mapSize v m s
  split at path
  · exact ⟨w, StepsLe.blockAt func_alloc_slot path (by decide), keep, .inl ⟨len, count⟩⟩
  · obtain ⟨x, rest, choice, kept⟩ := countChoice w m s
    exact ⟨x, (StepsLe.blockAt (n:=16) func_alloc_slot path (by decide)).trans rest, keep.trans kept,
      by simpa only [Choice, keep.request, keep.stride, len, count] using choice⟩

/-- The odd-class count reduction constructs a two-slot mapping and jumps
straight into the individual-size tests, bypassing the common multiply. -/
theorem two_map_choice (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 56 (blk 91 Fn.alloc_slot.b91 v m s) (blk 65 Fn.alloc_slot.b65 w m s) ∧ MapPlanKeeps v w ∧
      ((word w 10 = mapRound (word v 13 + word v 13) 16 ∧ word w 3 = 2) ∨
       (word w 10 = mapRound (word v 7) 20 ∧ word w 3 = 1 ∧
        ((mapRound (word v 7) 20).toNat < (word v 13 + 16).toNat ∨ 16384 ≤ (mapRound (word v 7) 20).toNat))) := by
  have first : ∃ u, (blk 91 Fn.alloc_slot.b91 v m s).blockStep image = .next (blk 61 Fn.alloc_slot.b61 u m s) ∧
      word u 10 = mapRound (word v 13 + word v 13) 16 ∧ word u 3 = 2 ∧ MapPlanKeeps v u := by
    rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b91_eval]
    exact ⟨_, mapLocal foundPlan61 _ _ _ _, (BitVec.setWidth_eq _).trans (groupMapRound (word v 13 + word v 13)), rfl, rfl⟩
  obtain ⟨u, step, len, count, firstKeep⟩ := first
  obtain ⟨w, rest, choice, lastKeep⟩ := individualChoice u m s
  exact ⟨w, (StepsLe.blockAt (n:=16) func_alloc_slot step (by decide)).trans rest, firstKeep.trans lastKeep,
    by simpa only [Choice, firstKeep.request, firstKeep.stride, len, count] using choice⟩

end ProvableZdr.Mallocng.AllocSlot

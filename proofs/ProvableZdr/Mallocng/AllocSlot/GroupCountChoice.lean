import ProvableZdr.Mallocng.AllocSlot.MapPageCount
import ProvableZdr.Mallocng.MemRelease
import ProvableZdr.Llama2c.Img.Evals179
import ProvableZdr.Llama2c.Img.Evals180
import ProvableZdr.Llama2c.Img.Evals184
import ProvableZdr.Llama2c.Img.Evals185

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img
open LinuxUserProofs
open ProvableZdr.Llama2c (Regs StepsLe word)

private theorem optionBlock56 : (Fn.alloc_slot.ir place_alloc_slot).blocks 56 = some (Fn.alloc_slot.b56 place_alloc_slot) := rfl

private theorem optionBlock57 : (Fn.alloc_slot.ir place_alloc_slot).blocks 57 = some (Fn.alloc_slot.b57 place_alloc_slot) := rfl

private theorem optionBlock58 : (Fn.alloc_slot.ir place_alloc_slot).blocks 58 = some (Fn.alloc_slot.b58 place_alloc_slot) := rfl

private theorem optionBlock59 : (Fn.alloc_slot.ir place_alloc_slot).blocks 59 = some (Fn.alloc_slot.b59 place_alloc_slot) := rfl

private theorem optionBlock82 : (Fn.alloc_slot.ir place_alloc_slot).blocks 82 = some (Fn.alloc_slot.b82 place_alloc_slot) := rfl

private theorem optionBlock83 : (Fn.alloc_slot.ir place_alloc_slot).blocks 83 = some (Fn.alloc_slot.b83 place_alloc_slot) := rfl

private theorem optionBlock84 : (Fn.alloc_slot.ir place_alloc_slot).blocks 84 = some (Fn.alloc_slot.b84 place_alloc_slot) := rfl

private theorem optionBlock85 : (Fn.alloc_slot.ir place_alloc_slot).blocks 85 = some (Fn.alloc_slot.b85 place_alloc_slot) := rfl

private theorem optionBlock86 : (Fn.alloc_slot.ir place_alloc_slot).blocks 86 = some (Fn.alloc_slot.b86 place_alloc_slot) := rfl

private theorem optionBlock88 : (Fn.alloc_slot.ir place_alloc_slot).blocks 88 = some (Fn.alloc_slot.b88 place_alloc_slot) := rfl

private theorem optionBlock89 : (Fn.alloc_slot.ir place_alloc_slot).blocks 89 = some (Fn.alloc_slot.b89 place_alloc_slot) := rfl

private theorem optionBlock90 : (Fn.alloc_slot.ir place_alloc_slot).blocks 90 = some (Fn.alloc_slot.b90 place_alloc_slot) := rfl

private theorem optionBlock91 : (Fn.alloc_slot.ir place_alloc_slot).blocks 91 = some (Fn.alloc_slot.b91 place_alloc_slot) := rfl

private theorem optionBlock92 : (Fn.alloc_slot.ir place_alloc_slot).blocks 92 = some (Fn.alloc_slot.b92 place_alloc_slot) := rfl

private theorem optionBlock93 : (Fn.alloc_slot.ir place_alloc_slot).blocks 93 = some (Fn.alloc_slot.b93 place_alloc_slot) := rfl

private theorem optionBlock94 : (Fn.alloc_slot.ir place_alloc_slot).blocks 94 = some (Fn.alloc_slot.b94 place_alloc_slot) := rfl

private theorem optionBlock95 : (Fn.alloc_slot.ir place_alloc_slot).blocks 95 = some (Fn.alloc_slot.b95 place_alloc_slot) := rfl

/-- Local count-selection edges preserve the selected count and the
allocator frame. The usage and comparison registers can change. -/
private def CountEdge (from_ to_ : Nat) (start finish : Placement → Body KernelData)
    (v : Regs) (m : KernelData) (s : List (Frame KernelData)) : Prop :=
  ∃ w, (blk from_ start v m s).blockStep image = .next (blk to_ finish w m s) ∧
    word w 3 = word v 3 ∧ MapPlanKeeps v w

private theorem edgeOfEval {b k : Nat} {start finish : Placement → Body KernelData}
    {v w : Regs} {m : KernelData} {s : List (Frame KernelData)}
    (out : (start place_alloc_slot).eval (dialect image.code) v m = .jump ⟨.local k, w, m⟩)
    (found : (Fn.alloc_slot.ir place_alloc_slot).blocks k = some (finish place_alloc_slot))
    (count : word w 3 = word v 3) (keep : MapPlanKeeps v w) : CountEdge b k start finish v m s := by
  refine ⟨w, ?_, count, keep⟩
  rw [Thread.blockStep_enter func_alloc_slot, out]
  exact mapLocal found _ _ _ _

private theorem countEdge55 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 55 82 Fn.alloc_slot.b55 Fn.alloc_slot.b82 v m s ∨
    CountEdge 55 56 Fn.alloc_slot.b55 Fn.alloc_slot.b56 v m s := by
  have out := Fn.alloc_slot.b55_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock82 rfl rfl
  · right
    exact edgeOfEval out optionBlock56 rfl rfl

private theorem countEdge57 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 57 84 Fn.alloc_slot.b57 Fn.alloc_slot.b84 v m s ∨
    CountEdge 57 58 Fn.alloc_slot.b57 Fn.alloc_slot.b58 v m s := by
  have out := Fn.alloc_slot.b57_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock84 rfl rfl
  · right
    exact edgeOfEval out optionBlock58 rfl rfl

private theorem countEdge82 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 82 57 Fn.alloc_slot.b82 Fn.alloc_slot.b57 v m s ∨
    CountEdge 82 83 Fn.alloc_slot.b82 Fn.alloc_slot.b83 v m s := by
  have out := Fn.alloc_slot.b82_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock57 rfl rfl
  · right
    exact edgeOfEval out optionBlock83 rfl rfl

private theorem countEdge83 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 83 58 Fn.alloc_slot.b83 Fn.alloc_slot.b58 v m s := by
  have out := Fn.alloc_slot.b83_eval image.code m place_alloc_slot v
  exact edgeOfEval out optionBlock58 rfl rfl

private theorem countEdge84 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 84 92 Fn.alloc_slot.b84 Fn.alloc_slot.b92 v m s ∨
    CountEdge 84 85 Fn.alloc_slot.b84 Fn.alloc_slot.b85 v m s := by
  have out := Fn.alloc_slot.b84_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock92 rfl rfl
  · right
    exact edgeOfEval out optionBlock85 rfl rfl

private theorem countEdge85 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 85 94 Fn.alloc_slot.b85 Fn.alloc_slot.b94 v m s ∨
    CountEdge 85 86 Fn.alloc_slot.b85 Fn.alloc_slot.b86 v m s := by
  have out := Fn.alloc_slot.b85_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock94 rfl rfl
  · right
    exact edgeOfEval out optionBlock86 rfl rfl

private theorem countEdge87 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 87 58 Fn.alloc_slot.b87 Fn.alloc_slot.b58 v m s ∨
    CountEdge 87 88 Fn.alloc_slot.b87 Fn.alloc_slot.b88 v m s := by
  have out := Fn.alloc_slot.b87_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock58 rfl rfl
  · right
    exact edgeOfEval out optionBlock88 rfl rfl

private theorem countEdge88 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 88 58 Fn.alloc_slot.b88 Fn.alloc_slot.b58 v m s ∨
    CountEdge 88 89 Fn.alloc_slot.b88 Fn.alloc_slot.b89 v m s := by
  have out := Fn.alloc_slot.b88_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock58 rfl rfl
  · right
    exact edgeOfEval out optionBlock89 rfl rfl

private theorem countEdge89 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 89 58 Fn.alloc_slot.b89 Fn.alloc_slot.b58 v m s ∨
    CountEdge 89 90 Fn.alloc_slot.b89 Fn.alloc_slot.b90 v m s := by
  have out := Fn.alloc_slot.b89_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock58 rfl rfl
  · right
    exact edgeOfEval out optionBlock90 rfl rfl

private theorem countEdge90 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 90 58 Fn.alloc_slot.b90 Fn.alloc_slot.b58 v m s ∨
    CountEdge 90 91 Fn.alloc_slot.b90 Fn.alloc_slot.b91 v m s := by
  have out := Fn.alloc_slot.b90_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock58 rfl rfl
  · right
    exact edgeOfEval out optionBlock91 rfl rfl

private theorem countEdge92 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 92 86 Fn.alloc_slot.b92 Fn.alloc_slot.b86 v m s ∨
    CountEdge 92 93 Fn.alloc_slot.b92 Fn.alloc_slot.b93 v m s := by
  have out := Fn.alloc_slot.b92_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock86 rfl rfl
  · right
    exact edgeOfEval out optionBlock93 rfl rfl

private theorem countEdge93 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 93 58 Fn.alloc_slot.b93 Fn.alloc_slot.b58 v m s := by
  have out := Fn.alloc_slot.b93_eval image.code m place_alloc_slot v
  exact edgeOfEval out optionBlock58 rfl rfl

private theorem countEdge94 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    CountEdge 94 58 Fn.alloc_slot.b94 Fn.alloc_slot.b58 v m s ∨
    CountEdge 94 95 Fn.alloc_slot.b94 Fn.alloc_slot.b95 v m s := by
  have out := Fn.alloc_slot.b94_eval image.code m place_alloc_slot v
  split at out
  · left
    exact edgeOfEval out optionBlock58 rfl rfl
  · right
    exact edgeOfEval out optionBlock95 rfl rfl


private def nextUsage (v : Regs) : BitVec 64 :=
  word v 15 + (cbwSpec 64 ((word v 12 + 1).setWidth 32) <<< 3) + 464

private theorem countEdge56 (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (read : Readable m (nextUsage v) 8) :
    CountEdge 56 58 Fn.alloc_slot.b56 Fn.alloc_slot.b58 v m s ∨
    CountEdge 56 57 Fn.alloc_slot.b56 Fn.alloc_slot.b57 v m s := by
  have out := Fn.alloc_slot.b56_eval image.code m place_alloc_slot v
  unfold nextUsage word at read
  rw [ite_eq_left read] at out
  split at out
  · exact .inl (edgeOfEval out optionBlock58 rfl rfl)
  · exact .inr (edgeOfEval out optionBlock57 rfl rfl)

private def CountReady (sc usage n : Nat) (v : Regs) (m : KernelData) : Prop :=
  word v 3 = BitVec.ofNat 64 (groupCount sc usage) ∧ word v 13 = BitVec.ofNat 64 (16 * sizeClass sc) ∧
  word v 7 = BitVec.ofNat 64 n ∧ Readable m (nextUsage v) 8

private theorem CountReady.after {sc usage n v w m} (ready : CountReady sc usage n v m) (keep : MapPlanKeeps v w)
    (count : word w 3 = word v 3) : CountReady sc usage n w m := by
  have cls : word w 12 = word v 12 := congrArg (fun xs => Value.get 64 (List.getD xs 3 v[12])) keep
  have ctx : word w 15 = word v 15 := congrArg (fun xs => Value.get 64 (List.getD xs 6 v[15])) keep
  exact ⟨count.trans ready.1, keep.stride.trans ready.2.1, keep.request.trans ready.2.2.1,
    by simpa only [nextUsage, cls, ctx] using ready.2.2.2⟩

private def CountGoal (sc usage n b : Nat) (body : Placement → Body KernelData) (fuel : Nat) : Prop :=
  ∀ v m s, CountReady sc usage n v m →
    ∃ w planned, StepsLe image fuel (blk b body v m s) (blk 65 Fn.alloc_slot.b65 w m s) ∧ MapPlanKeeps v w ∧
      (planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5) ∧ ChosenMapPages sc planned n w

private theorem CountEdge.run {sc usage n b k start finish v m s} {tail fuel : Nat}
    (edge : CountEdge b k start finish v m s) (ready : CountReady sc usage n v m)
    (cont : CountGoal sc usage n k finish tail) (short : max 1 ((Fn.alloc_slot.ir place_alloc_slot).counts b).length ≤ 12)
    (bound : 12 + tail ≤ fuel) :
    ∃ w planned, StepsLe image fuel (blk b start v m s) (blk 65 Fn.alloc_slot.b65 w m s) ∧ MapPlanKeeps v w ∧
      (planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5) ∧ ChosenMapPages sc planned n w := by
  obtain ⟨u, step, count, k1⟩ := edge
  obtain ⟨w, planned, path, k2, chosen, fit⟩ := cont u m s (ready.after k1 count)
  exact ⟨w, planned, ((StepsLe.blockAt func_alloc_slot step short).trans path).mono bound, k1.trans k2, chosen, fit⟩

private theorem finish58 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 58 Fn.alloc_slot.b58 80 := by
  intro v m s ready
  have first : ∃ u, (blk 58 Fn.alloc_slot.b58 v m s).blockStep image = .next (blk 59 Fn.alloc_slot.b59 u m s) ∧
    word u 2 = BitVec.ofNat 64 (groupCount sc usage) ∧ word u 3 = BitVec.ofNat 64 (groupCount sc usage) ∧ MapPlanKeeps v u := by
    rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b58_eval]
    have ext : ∀ k, k < 33 → ((BitVec.ofNat 64 k).setWidth 32).signExtend 64 = BitVec.ofNat 64 k := by decide
    have cap := (groupCount_facts sc usage cls).2.1
    exact ⟨_, mapLocal optionBlock59 _ _ _ _, (BitVec.setWidth_eq _).trans (by
      change ((word v 3).setWidth 32).signExtend 64 = _
      rw [ready.1]; exact ext _ (by omega)), ready.1, rfl⟩
  obtain ⟨u, step, mul, count, keep⟩ := first
  have chosen : (groupCount sc usage) = groupCount sc usage ∨ (groupCount sc usage) = 2 ∨ (groupCount sc usage) = 3 ∨ (groupCount sc usage) = 5 := .inl rfl
  obtain ⟨w, path, last, fit⟩ := group_map_pages u m s sc usage (groupCount sc usage) n cls small chosen mul count
    (keep.stride.trans ready.2.1) (keep.request.trans ready.2.2.1)
  exact ⟨w, (groupCount sc usage), (StepsLe.blockAt (n:=16) func_alloc_slot step (by decide)).trans path, keep.trans last, chosen, fit⟩

private theorem finish86 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 86 Fn.alloc_slot.b86 80 := by
  intro v m s ready
  have first : ∃ u, (blk 86 Fn.alloc_slot.b86 v m s).blockStep image = .next (blk 59 Fn.alloc_slot.b59 u m s) ∧
    word u 2 = BitVec.ofNat 64 3 ∧ word u 3 = BitVec.ofNat 64 3 ∧ MapPlanKeeps v u := by
    rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b86_eval]
    exact ⟨_, mapLocal optionBlock59 _ _ _ _, rfl, rfl, rfl⟩
  obtain ⟨u, step, mul, count, keep⟩ := first
  have chosen : 3 = groupCount sc usage ∨ 3 = 2 ∨ 3 = 3 ∨ 3 = 5 := .inr (.inr (.inl rfl))
  obtain ⟨w, path, last, fit⟩ := group_map_pages u m s sc usage 3 n cls small chosen mul count
    (keep.stride.trans ready.2.1) (keep.request.trans ready.2.2.1)
  exact ⟨w, 3, (StepsLe.blockAt (n:=16) func_alloc_slot step (by decide)).trans path, keep.trans last, chosen, fit⟩

private theorem finish95 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 95 Fn.alloc_slot.b95 80 := by
  intro v m s ready
  have first : ∃ u, (blk 95 Fn.alloc_slot.b95 v m s).blockStep image = .next (blk 59 Fn.alloc_slot.b59 u m s) ∧
    word u 2 = BitVec.ofNat 64 5 ∧ word u 3 = BitVec.ofNat 64 5 ∧ MapPlanKeeps v u := by
    rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b95_eval]
    exact ⟨_, mapLocal optionBlock59 _ _ _ _, rfl, rfl, rfl⟩
  obtain ⟨u, step, mul, count, keep⟩ := first
  have chosen : 5 = groupCount sc usage ∨ 5 = 2 ∨ 5 = 3 ∨ 5 = 5 := .inr (.inr (.inr rfl))
  obtain ⟨w, path, last, fit⟩ := group_map_pages u m s sc usage 5 n cls small chosen mul count
    (keep.stride.trans ready.2.1) (keep.request.trans ready.2.2.1)
  exact ⟨w, 5, (StepsLe.blockAt (n:=16) func_alloc_slot step (by decide)).trans path, keep.trans last, chosen, fit⟩

private theorem finish91 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 91 Fn.alloc_slot.b91 56 := by
  intro v m s ready
  obtain ⟨w, path, keep, fit⟩ := two_map_pages v m s sc n cls small ready.2.1 ready.2.2.1
  exact ⟨w, 2, path, keep, .inr (.inl rfl), fit⟩

private theorem finish83 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 83 Fn.alloc_slot.b83 92 := by
  intro v m s ready
  exact (countEdge83 v m s).run ready (finish58 cls small) (by decide) (by decide)

private theorem finish90 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 90 Fn.alloc_slot.b90 92 := by
  intro v m s ready
  rcases countEdge90 v m s with edge | edge
  · exact edge.run ready (finish58 cls small) (by decide) (by decide)
  · exact edge.run ready (finish91 cls small) (by decide) (by decide)

private theorem finish93 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 93 Fn.alloc_slot.b93 92 := by
  intro v m s ready
  exact (countEdge93 v m s).run ready (finish58 cls small) (by decide) (by decide)

private theorem finish94 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 94 Fn.alloc_slot.b94 92 := by
  intro v m s ready
  rcases countEdge94 v m s with edge | edge
  · exact edge.run ready (finish58 cls small) (by decide) (by decide)
  · exact edge.run ready (finish95 cls small) (by decide) (by decide)

private theorem finish85 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 85 Fn.alloc_slot.b85 104 := by
  intro v m s ready
  rcases countEdge85 v m s with edge | edge
  · exact edge.run ready (finish94 cls small) (by decide) (by decide)
  · exact edge.run ready (finish86 cls small) (by decide) (by decide)

private theorem finish89 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 89 Fn.alloc_slot.b89 104 := by
  intro v m s ready
  rcases countEdge89 v m s with edge | edge
  · exact edge.run ready (finish58 cls small) (by decide) (by decide)
  · exact edge.run ready (finish90 cls small) (by decide) (by decide)

private theorem finish92 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 92 Fn.alloc_slot.b92 104 := by
  intro v m s ready
  rcases countEdge92 v m s with edge | edge
  · exact edge.run ready (finish86 cls small) (by decide) (by decide)
  · exact edge.run ready (finish93 cls small) (by decide) (by decide)

private theorem finish84 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 84 Fn.alloc_slot.b84 116 := by
  intro v m s ready
  rcases countEdge84 v m s with edge | edge
  · exact edge.run ready (finish92 cls small) (by decide) (by decide)
  · exact edge.run ready (finish85 cls small) (by decide) (by decide)

private theorem finish88 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 88 Fn.alloc_slot.b88 116 := by
  intro v m s ready
  rcases countEdge88 v m s with edge | edge
  · exact edge.run ready (finish58 cls small) (by decide) (by decide)
  · exact edge.run ready (finish89 cls small) (by decide) (by decide)

private theorem finish57 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 57 Fn.alloc_slot.b57 128 := by
  intro v m s ready
  rcases countEdge57 v m s with edge | edge
  · exact edge.run ready (finish84 cls small) (by decide) (by decide)
  · exact edge.run ready (finish58 cls small) (by decide) (by decide)

private theorem finish82 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 82 Fn.alloc_slot.b82 140 := by
  intro v m s ready
  rcases countEdge82 v m s with edge | edge
  · exact edge.run ready (finish57 cls small) (by decide) (by decide)
  · exact edge.run ready (finish83 cls small) (by decide) (by decide)

private theorem finish87 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 87 Fn.alloc_slot.b87 128 := by
  intro v m s ready
  rcases countEdge87 v m s with edge | edge
  · exact edge.run ready (finish58 cls small) (by decide) (by decide)
  · exact edge.run ready (finish88 cls small) (by decide) (by decide)

private theorem finish56 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 56 Fn.alloc_slot.b56 140 := by
  intro v m s ready
  rcases countEdge56 v m s ready.2.2.2 with edge | edge
  · exact edge.run ready (finish58 cls small) (by decide) (by decide)
  · exact edge.run ready (finish57 cls small) (by decide) (by decide)

private theorem finish55 {sc usage n} (cls : sc < 48) (small : n < 131052) :
    CountGoal sc usage n 55 Fn.alloc_slot.b55 152 := by
  intro v m s ready
  rcases countEdge55 v m s with edge | edge
  · exact edge.run ready (finish82 cls small) (by decide) (by decide)
  · exact edge.run ready (finish56 cls small) (by decide) (by decide)


def sequenceAddr : BitVec 64 := ctxAddr + BitVec.ofNat 64 0x390

def writeSequence (v : Regs) (m : KernelData) : KernelData := memStore m sequenceAddr ((word v 0).setWidth 8)

private theorem option55 : (Fn.alloc_slot.ir place_alloc_slot).blocks 55 = some (Fn.alloc_slot.b55 place_alloc_slot) := rfl
private theorem option87 : (Fn.alloc_slot.ir place_alloc_slot).blocks 87 = some (Fn.alloc_slot.b87 place_alloc_slot) := rfl

private theorem b54_sequence (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (write : Writable image.code m sequenceAddr 1) : ∃ w,
    ((blk 54 Fn.alloc_slot.b54 v m s).blockStep image = .next (blk 55 Fn.alloc_slot.b55 w (writeSequence v m) s) ∨
     (blk 54 Fn.alloc_slot.b54 v m s).blockStep image = .next (blk 87 Fn.alloc_slot.b87 w (writeSequence v m) s)) ∧
    word w 3 = word v 3 ∧ MapPlanKeeps v w := by
  have addr : place_alloc_slot.pc Fn.alloc_slot.code 225 + 6 +
      (place_alloc_slot.rel32 Fn.alloc_slot.code 5).signExtend 64 = sequenceAddr := by decide +kernel
  have out := Fn.alloc_slot.b54_eval image.code m place_alloc_slot v
  dsimp only at out
  rw [addr, ite_eq_left write] at out
  split at out
  · rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, .inr (mapLocal option87 _ _ _ _), rfl, rfl⟩
  · rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, .inl (mapLocal option55 _ _ _ _), rfl, rfl⟩

/-- From the write to `ctx.seq` through class, bounce and usage count
reduction, both size tests, and the two argument registers at the group
mmap call. The one-byte counter update retains the entire heap invariant. -/
theorem mapped_count_choice {E H} (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc usage n : Nat)
    (inv : HeapInv E m H) (inj : ProvableZdr.Llama2c.AllInjective m) (code : E.code = image.code)
    (cls : sc < 48) (small : n < 131052) (rbx : word v 3 = BitVec.ofNat 64 (groupCount sc usage))
    (r12 : word v 12 = BitVec.ofNat 64 sc) (r15 : word v 15 = ctxAddr)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) (req : word v 7 = BitVec.ofNat 64 n) :
    let z := writeSequence v m
    HeapInv E z H ∧ ProvableZdr.Llama2c.AllInjective z ∧ ProvableZdr.Llama2c.KeptBytes m z [(sequenceAddr, 1)] ∧
    ∃ w planned, StepsLe image 164 (blk 54 Fn.alloc_slot.b54 v m s) (blk 65 Fn.alloc_slot.b65 w z s) ∧
      MapPlanKeeps v w ∧ (planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5) ∧
      ChosenMapPages sc planned n w := by
  intro z
  have put := ProvableZdr.Llama2c.KeptBytes.store m sequenceAddr ((word v 0).setWidth 8)
  have mem := HeapMem.ctxScratch inv.1.layout inv.2.1 inj (off:=0x390) (by decide) (by decide)
    ((word v 0).setWidth 8)
  have write : Writable image.code m sequenceAddr 1 := by
    rw [← code]; exact inv.2.1.ctxRW.2.sub (by decide) (by decide)
  have inside : ∀ k, k < 48 →
      let a := ctxAddr + (cbwSpec 64 (((BitVec.ofNat 64 k) + 1).setWidth 32) <<< 3) + 464
      ctxAddr.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ ctxAddr.toNat + ctxSize := by decide +kernel
  have read : Readable z (nextUsage v) 8 := by
    rw [nextUsage, r12, r15]
    exact mem.ctxRW.1.sub (inside sc cls).1 (inside sc cls).2
  have ready : CountReady sc usage n v z := ⟨rbx, stride, req, read⟩
  refine ⟨⟨inv.1, mem, inv.2.2.of_kept put⟩, ProvableZdr.Llama2c.AllInjective.of_space put.space inj, put, ?_⟩
  obtain ⟨u, path, count, keep⟩ := b54_sequence v m s write
  rcases path with even | odd
  · obtain ⟨w, planned, rest, kept, counts, fit⟩ := finish55 cls small u z s (ready.after keep count)
    exact ⟨w, planned, (StepsLe.blockAt (n:=12) func_alloc_slot even (by decide)).trans rest, keep.trans kept, counts, fit⟩
  · obtain ⟨w, planned, rest, kept, counts, fit⟩ := finish87 cls small u z s (ready.after keep count)
    exact ⟨w, planned, ((StepsLe.blockAt (n:=12) func_alloc_slot odd (by decide)).trans rest).mono (by decide), keep.trans kept, counts, fit⟩

end ProvableZdr.Mallocng.AllocSlot

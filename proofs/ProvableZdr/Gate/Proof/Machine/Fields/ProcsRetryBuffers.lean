import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryPipe
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetrySend

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

namespace Write
abbrev length (bs : List UserBuffer) := (bs.map (·.length)).sum

/-- A scalar buffer is admitted without range validation. With more than one
remaining buffer the original vector's validated ranges are required. -/
def Ranges (bs : List UserBuffer) := bs.length ≤ 1 ∨ ∀ b ∈ bs, AddressSpace.isUserRange b.address b.length = true

theorem advance_length (bs : List UserBuffer) (n : Nat) :
    length (LinuxUser.Syscalls.Files.advanceBuffers bs n) = length bs - n := by
  induction bs generalizing n with
  | nil => simp [LinuxUser.Syscalls.Files.advanceBuffers, length]
  | cons b bs ih =>
    simp only [LinuxUser.Syscalls.Files.advanceBuffers]
    split
    · simp [length]; omega
    · rw [ih]; simp [length]; omega

theorem advance_ranges (bs : List UserBuffer) (n : Nat) (valid : Ranges bs) :
    Ranges (LinuxUser.Syscalls.Files.advanceBuffers bs n) := by
  induction bs generalizing n with
  | nil => exact .inl (by simp [LinuxUser.Syscalls.Files.advanceBuffers])
  | cons b bs ih =>
    simp only [LinuxUser.Syscalls.Files.advanceBuffers]
    split
    · rcases valid with short | all
      · exact .inl short
      · right
        intro q member
        rcases List.mem_cons.mp member with rfl | later
        · have hb := all b (by simp)
          simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
          omega
        · exact all q (List.mem_cons_of_mem _ later)
    · apply ih
      rcases valid with short | all
      · exact .inl (by simp only [List.length_cons] at short; omega)
      · exact .inr fun q mem => all q (List.mem_cons_of_mem _ mem)

theorem chunks_bound_of_pass (pipe : LinuxUser.Pipe) (count : Nat) (first : Bool) :
    (pipe.writeChunks count first).sum ≤ count := by
  have sums (count m : Nat) : ((List.range m).map fun p => min LinuxUser.Pipe.pageSize
      (count - p * LinuxUser.Pipe.pageSize)).sum = min (m * LinuxUser.Pipe.pageSize) count := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.succ_mul]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  have merged : pipe.mergeLength count ≤ count := by
    unfold LinuxUser.Pipe.mergeLength
    split <;> first | exact Nat.zero_le _ | skip
    split <;> first | exact Nat.mod_le .. | exact Nat.zero_le _
  unfold LinuxUser.Pipe.writeChunks
  dsimp only
  rw [List.sum_append, sums]
  split <;> simp_all <;> first | omega | (split <;> simp_all <;> omega)

theorem chunks_bound (pipe : LinuxUser.Pipe) (count : Nat) :
    (pipe.writeChunks count false).sum ≤ count := chunks_bound_of_pass pipe count false

def Produces {α : Type} (act : SysM α) (post : α → Prop) : Prop :=
  ∀ {c last out}, act.run c = .ok (out,last) → post out

theorem produces_ret {α : Type} {post : α → Prop} {a : α} (ok : post a) : Produces (pure a) post := by
  rintro _ _ _ ⟨⟩; exact ok

theorem produces_bind {α β : Type} {post : β → Prop} {a : SysM α} {f : α → SysM β}
    (each : ∀ x, Produces (f x) post) : Produces (a >>= f) post := by
  intro c last out run
  obtain ⟨x, _, _, tail⟩ := run_bind_ok run
  exact each x tail

theorem produces_throw {α : Type} (stop : Stop) (post : α → Prop) : Produces (throw stop) post := by
  intro c last out run; cases run

/-- A continuing iteration reserves the sizes of the chunks still to come. -/
theorem produces_loop {σ : Type} (items : List (Nat × Nat)) (acc : σ)
    (f : Nat × Nat → σ → SysM (ForInStep σ)) (good : σ → Nat → Prop)
    (start : good acc (items.map Prod.fst).sum)
    (each : ∀ p s rest, good s (p.1 + rest) → Produces (f p s)
      (fun | .done z => good z 0 | .yield z => good z rest)) :
    Produces (forIn items acc f) (fun z => good z 0) := by
  induction items generalizing acc with
  | nil => exact produces_ret (post := fun z => good z 0) start
  | cons x xs ih =>
    intro c last out ran
    rw [List.forIn_cons] at ran
    obtain ⟨step, mid, one, tail⟩ := run_bind_ok ran
    have ok := each x acc _ start one
    cases step with
    | done z => cases tail; exact ok
    | yield z => exact ih z ok tail

theorem loopThen {origin tid child σ β} {items : List (Nat × Nat)} {acc : σ}
    {f : Nat × Nat → σ → SysM (ForInStep σ)} {next : σ → SysM β} (good : σ → Nat → Prop)
    (start : good acc (items.map Prod.fst).sum)
    (keep : ∀ p s, Keeps origin tid child (f p s))
    (each : ∀ p s rest, good s (p.1 + rest) → Produces (f p s)
      (fun | .done z => good z 0 | .yield z => good z rest))
    (end_ : ∀ s, good s 0 → Keeps origin tid child (next s)) :
    Keeps origin tid child (forIn items acc f >>= next) := by
  intro c last out h ran
  obtain ⟨z, mid, loop, tail⟩ := run_bind_ok ran
  exact end_ z (produces_loop items acc f good start each loop) (Keeps.loop items acc f keep h loop) tail
end Write
end ProvableZdr.Gate.Proof.Procs.Retry

import ProvableZdr.Gate.Proof.EngineProjection.ReadvTransfer
import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOrder

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.VectorImport
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.KernelStop

/-- The `2*count` user reads a vector import makes of the array: entry `i`'s length word
(`j = 2*i`, which lean-x86's `copyIovecs` checks first), then the whole 16-byte
entry (`j = 2*i+1`). -/
def arrayRead (vector : BitVec 64) (j : Nat) : Nat × Nat :=
  if j % 2 = 0 then (vector.toNat + Iovec.size * (j / 2) + Iovec.lengthOffset, wordSize)
  else ((BitVec.ofNat 64 (vector.toNat + Iovec.size * (j / 2))).toNat, Iovec.size)

/-- Both vector handlers import at most two entries. The EOF question concerns just
the array reads, before the imported transfer starts. -/
def ArrayCopies (k : KernelData) (t : Task) (vector : BitVec 64) (count : Nat) : Prop :=
  ∀ j < 2 * count, k.pastEndStop? t.space .read (arrayRead vector j).1 (arrayRead vector j).2 = none

private theorem bytes {k : KernelData} {t sp} (row : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (addr : BitVec 64) (n : Nat) (available : k.pastEndStop? t.space .read addr.toNat n = none) :
    ReadStep k (readUserBytes addr n) := by
  unfold readUserBytes
  refine ReadStep.of_bind (ReadStep.access _ _ _ ?_) ?_
  · intro u known
    cases Option.some.inj (row.symm.trans known)
    exact available
  · intro _
    by_cases zero : n == 0
    · simp only [zero,ite_true]; exact ReadStep.of_pure k _
    · simp only [zero,Bool.false_eq_true,ite_false]
      have getState : ReadStep k (get : SysM Context) := fun _ eq act => ⟨eq,act,Nat.le_refl _⟩
      have getSpace : ReadStep k getAddressSpace := by
        intro ctx eq act
        have hit : ctx.kernel.currentSpace? = some sp := eq ▸ space
        have same : ReadFrame k ctx ctx := ⟨eq,act,Nat.le_refl _⟩
        have got : getAddressSpace.run ctx = .ok (sp,ctx) := by simp [getAddressSpace,StateT.run_bind,hit]; rfl
        rw [got]; exact same
      repeat' first
        | with_reducible exact ReadStep.of_pure _ _
        | with_reducible exact ReadStep.successOr _ _
        | with_reducible exact getState
        | with_reducible exact getSpace
        | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
        | (try dsimp +zetaHave only); split

private theorem stateStep (k : KernelData) : ReadStep k (get : SysM Context) :=
  fun _ eq act => ⟨eq,act,Nat.le_refl _⟩

private theorem spaceStep {k : KernelData} {sp} (space : k.currentSpace? = some sp) : ReadStep k getAddressSpace := by
  intro ctx eq act
  have hit : ctx.kernel.currentSpace? = some sp := eq ▸ space
  have same : ReadFrame k ctx ctx := ⟨eq,act,Nat.le_refl _⟩
  have got : getAddressSpace.run ctx = .ok (sp,ctx) := by simp [getAddressSpace,StateT.run_bind,hit]; rfl
  rw [got]; exact same

set_option quotPrecheck false
local notation "copyLoop" => copyIovecs.loop
local notation "clamp" => privconst% LinuxUser.Syscalls.Files.Iovec LinuxUser.Syscalls.Files.clampIovecs
expose_eqn LinuxUser.Syscalls.Files.Iovec LinuxUser.Syscalls.Files.clampIovecs as clamp_eq

private theorem copy {k : KernelData} {t sp} (row : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (vector : BitVec 64) (count : Nat) (available : ArrayCopies k t vector count) :
    ReadStep k (copyIovecs vector.toNat count) := by
  have walk (n : Nat) (seen : List Iovec) (len : seen.length+n = count) :
      ReadStep k (copyLoop vector.toNat n seen) := by
    induction n generalizing seen with
    | zero => exact ReadStep.of_pure _ _
    | succ n ih =>
      have lengthWord : k.pastEndStop? t.space .read
          (vector.toNat + Iovec.size * seen.length + Iovec.lengthOffset) wordSize = none := by
        have piece := available (2*seen.length) (by omega)
        rw [arrayRead,if_pos (show 2*seen.length % 2 = 0 by omega),
          show 2*seen.length/2 = seen.length by omega] at piece
        exact piece
      have entry : k.pastEndStop? t.space .read
          (BitVec.ofNat 64 (vector.toNat + Iovec.size * seen.length)).toNat Iovec.size = none := by
        have piece := available (2*seen.length+1) (by omega)
        rw [arrayRead,if_neg (show ¬(2*seen.length+1) % 2 = 0 by omega),
          show (2*seen.length+1)/2 = seen.length by omega] at piece
        exact piece
      unfold copyIovecs.loop
      -- lean-x86 checks the entry's length word before copying the entry
      repeat' first
        | with_reducible exact ReadStep.of_pure _ _
        | with_reducible exact ReadStep.access _ _ _ (fun u known => by
            cases Option.some.inj (row.symm.trans known); exact lengthWord)
        | with_reducible exact bytes row space _ _ entry
        | with_reducible exact stateStep k
        | with_reducible exact spaceStep space
        | (with_reducible apply ih; simp only [List.length_cons]; omega)
        | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
        | (try dsimp +zetaHave only); split
  unfold copyIovecs
  split
  · exact walk count [] (by simp)
  · exact ReadStep.of_pure _ _

theorem step {k : KernelData} {t sp} (row : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (vector : BitVec 64) (count : Nat) (small : count ≤ fastIovCount) (available : ArrayCopies k t vector count) :
    ReadStep k (importUserIovecs vector count) := by
  have fast : ¬fastIovCount < count := Nat.not_lt_of_ge small
  unfold importUserIovecs
  simp only [IovecAllocationChoice.read,fast,↓reduceDIte,pure_bind]
  repeat' first
    | with_reducible exact ReadStep.of_pure _ _
    | with_reducible exact copy row space vector count available
    | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
    | (try dsimp +zetaHave only); split

def Valid (v : ImportedIovecs) : Prop :=
  v.request ≤ maxRwCount ∧ ∀ b ∈ v.buffers, AddressSpace.isUserRange b.address b.length = true

private theorem clamped {xs request seen v} (bound : request ≤ maxRwCount)
    (prior : ∀ b ∈ seen, AddressSpace.isUserRange b.address b.length = true)
    (ok : clamp xs request seen = .ok v) : Valid v := by
  induction xs generalizing request seen with
  | nil =>
    rw [clamp_eq] at ok
    cases ok
    exact ⟨bound,by simpa using prior⟩
  | cons b rest ih =>
    rw [clamp_eq] at ok
    by_cases valid : AddressSpace.isUserRange b.address b.length = true
    · simp only [valid,↓reduceIte] at ok
      apply ih (request := request + min b.length (maxRwCount-request)) (by omega) _ ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] at valid ⊢
        exact ⟨valid.1,Nat.le_trans (Nat.min_le_left _ _) valid.2⟩
      · exact prior x mem
    · simp [valid,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok

private theorem validImport {xs v} (ok : importIovecs xs = .ok v) : Valid v := by
  unfold importIovecs at ok
  split at ok
  · dsimp +zetaHave only at ok
    split at ok
    · rename_i good
      cases ok; exact ⟨Nat.min_le_right _ _,by simpa using good⟩
    · contradiction
  · exact clamped (by decide) (by simp) ok

/-- Successful import checks each address before clamping lengths and enforces MAX_RW_COUNT. -/
theorem valid {vector count c last v} (ran : (importUserIovecs vector count).run c = .ok (.imported v,last)) :
    Valid v := by
  unfold importUserIovecs at ran
  split at ran <;> try solve | cases ran
  split at ran <;> try solve | cases ran
  obtain ⟨alloc,mid,_,ran⟩ := run_bind_ok ran
  cases alloc <;> try solve | cases ran
  obtain ⟨result,after_,_,ran⟩ := run_bind_ok ran
  cases result <;> try solve | cases ran
  rename_i xs _
  cases imported : importIovecs xs with
  | error why => simp only [imported,StateT.run_pure] at ran; cases ran
  | ok q =>
    by_cases zero : q.request = 0
    · simp only [imported,zero,ite_true,StateT.run_pure] at ran; cases ran
    · simp only [imported,zero,ite_false,StateT.run_pure] at ran
      cases ran
      exact validImport imported

end ProvableZdr.Gate.Proof.EngineProjectionCases.VectorImport

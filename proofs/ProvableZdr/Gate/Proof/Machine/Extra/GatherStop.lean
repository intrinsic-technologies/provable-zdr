import ProvableZdr.Gate.Proof.Machine.Extra.ReadCopy
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Each remaining buffer is a suffix of an original buffer. This permits a
partially completed send or pipe write to reuse the original copy-range proof. -/
theorem advance_copy_ranges {k t access bs done left} (safe : copyRanges k t access bs done left)
    (n : Nat) (amount : n ≤ left) : copyRanges k t access (Files.advanceBuffers bs n) (done+n) (left-n) := by
  refine ⟨by have := safe.1; omega,?_⟩
  have ranges := safe.2
  clear safe
  induction bs generalizing n with
  | nil => simp [Files.advanceBuffers]
  | cons b tail ih =>
    intro next mem offset len fits
    unfold Files.advanceBuffers at mem
    split at mem
    · rename_i less
      rcases List.mem_cons.mp mem with rfl | later
      · have check := ranges b List.mem_cons_self (n+offset) len (by dsimp only at fits; omega)
        simpa only [Nat.add_assoc] using check
      · exact ranges _ (List.mem_cons_of_mem _ later) _ _ fits
    · exact ih (n-b.length) (by omega) (fun elt m => ranges elt (List.mem_cons_of_mem _ m)) next mem offset len fits

private theorem ReadStep.forIn {α β : Type} {k : KernelData} (xs : List α) (z : β)
    {f : α → β → SysM (ForInStep β)} (each : ∀ x ∈ xs, ∀ st, ReadStep k (f x st)) :
    ReadStep k (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ReadStep.of_pure k _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply ReadStep.of_bind (each x List.mem_cons_self z)
    rintro (v | v)
    · exact ReadStep.of_pure k _
    · exact ih v (fun y mem => each y (List.mem_cons_of_mem _ mem))

private theorem ReadStep.space {k : KernelData} {sp : AddressSpace} (seen : k.currentSpace? = some sp) :
    ReadStep k getAddressSpace := by
  intro c same growth
  have ran : getAddressSpace.run c = .ok (sp,c) := by
    simp [getAddressSpace,StateT.run_bind,StateT.run_get,same,seen,StateT.run_pure]; rfl
  rw [ran]; exact ⟨same,growth,Nat.le_refl _⟩

private theorem ReadStep.context (k : KernelData) : ReadStep k (get : SysM Context) :=
  fun _ same growth => ⟨same,growth,Nat.le_refl _⟩

/-- Copying a prefix into a pipe or socket preserves the kernel through every
successful read and has a quiet stop for an invalid answer or stack growth. -/
theorem ReadStep.buffers {k : KernelData} {t sp bs done left}
    (current : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (safe : copyRanges k t .read bs done left) (count : Nat) (fault : Option Nat) :
    ReadStep k (Files.readBuffers bs count fault) := by
  unfold Files.readBuffers
  repeat' (try dsimp only) <;> first
    | with_reducible apply ReadStep.space space
    | with_reducible apply ReadStep.context
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ReadStep.of_invalid
    | with_reducible refine ReadStep.forIn _ _ (fun b mem st => ?_)
    | (with_reducible apply ReadStep.access; intro task seen; cases Option.some.inj (current.symm.trans seen);
       simpa only [Nat.add_zero] using safe.2 b mem 0 _ (show 0 + min _ b.length ≤ b.length by rw [Nat.zero_add]; exact Nat.min_le_right _ _))
    | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
    | split

/-! lean-x86: `gather` first peeks for an injected `EFAULT` answer, consumes it (and an optional
segment), and runs the faulting copy before it returns `none`. These leaves cover those reads. -/

private theorem ReadStep.peek (k : KernelData) (n : Nat) : ReadStep k (peekAnswers n) := by
  unfold peekAnswers
  exact ReadStep.of_bind (ReadStep.context k) (fun _ => ReadStep.of_pure k _)

private theorem ReadStep.answer (k : KernelData) : ReadStep k readAnswer := by
  intro c kernel scope
  cases answers : c.answers with
  | nil =>
    simp [readAnswer, answers, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
      Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run]
    exact ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
  | cons answer rest =>
    simp [readAnswer, answers, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      pure, StateT.pure, Except.bind, Except.pure, set, MonadStateOf.set, StateT.set, StateT.run]
    exact ⟨kernel,scope,by simp [answers]⟩

private theorem ReadStep.map {α β : Type} {k : KernelData} {a : SysM α} (f : α → β)
    (h : ReadStep k a) : ReadStep k (f <$> a) := by
  intro c kernel scope
  have step := h c kernel scope
  rw [StateT.run_map]
  cases inner : a.run c with
  | error why =>
    rw [inner] at step
    exact step
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at step
    exact step

private theorem ReadStep.discard {α : Type} {k : KernelData} {a : SysM α} (h : ReadStep k a) :
    ReadStep k (Functor.discard a) :=
  ReadStep.map (fun _ => ()) h

theorem ReadStep.gather {k : KernelData} {t sp bs done left}
    (current : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (safe : copyRanges k t .read bs done left) (count : Nat) :
    ReadStep k (Socket.Message.gather bs count) := by
  unfold Socket.Message.gather
  repeat' (try dsimp only) <;> first
    | with_reducible apply ReadStep.peek
    | with_reducible apply ReadStep.answer
    | with_reducible apply ReadStep.discard
    | with_reducible apply ReadStep.buffers current space safe
    | with_reducible apply ReadStep.successOr
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ReadStep.of_invalid
    | exact ReadStep.of_invalid _
    | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
    | split

end ProvableZdr.Gate.Proof.Extra.KernelStop

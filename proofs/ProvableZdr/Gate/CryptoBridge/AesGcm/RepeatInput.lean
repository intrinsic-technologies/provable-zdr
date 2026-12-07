import ProvableZdr.Gate.CryptoBridge.AesGcm.PartialMemory
import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatWrites

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.Lift

/-- Concrete aggregate precondition of each of the four repeated-string forms. -/
def RepeatOp.aggregatePre (op : RepeatOp) (p : BitVec 64) : RamState → Prop :=
  RepPre p (match op with
    | .movsb => RepMovsbPre p
    | .movsq => RepMovsqPre p
    | .stosb => RepStosbPre p
    | .stosq => RepStosqPre p)

private theorem present {small full : Ram} (ext : ExtendsStore small full) {a : BitVec 64}
    (hit : (small[a]?).isSome) : (full[a]?).isSome := by
  obtain ⟨b, h⟩ := Option.isSome_iff_exists.mp hit
  exact Option.isSome_iff_exists.mpr ⟨b, ext _ _ h⟩

private theorem extendMovs {code small full df src dst count size p len}
    (ok : RepMovsOk code small df src dst count size p len) (ext : ExtendsStore small full) :
    RepMovsOk code full df src dst count size p len :=
  { ok with srcMem := fun i bound => present ext (ok.srcMem i bound)
            dstMem := fun i bound => present ext (ok.dstMem i bound) }

private theorem extendStos {code small full df dst count size p len}
    (ok : RepStosOk code small df dst count size p len) (ext : ExtendsStore small full) :
    RepStosOk code full df dst count size p len :=
  { ok with dstMem := fun i bound => present ext (ok.dstMem i bound) }

/-- The real selected RAM supplies the aggregate guard whenever the restricted
store passed the lifted guard, including the RCX-zero form. -/
theorem RepeatOp.full_pre (op : RepeatOp) {p r small}
    (guard : op.aggregatePre p {r with external := small}) (ext : ExtendsStore small r.external) :
    op.aggregatePre p r := by
  rcases guard with zero | pre
  · exact .inl zero
  · right
    cases op with
    | movsb => exact (RepMovsbPre.iff _).mpr ⟨pre.rip, extendMovs ((RepMovsbPre.iff _).mp pre).2 ext⟩
    | movsq => exact (RepMovsqPre.iff _).mpr ⟨pre.rip, extendMovs ((RepMovsqPre.iff _).mp pre).2 ext⟩
    | stosb => exact (RepStosbPre.iff _).mpr ⟨pre.rip, extendStos ((RepStosbPre.iff _).mp pre).2 ext⟩
    | stosq => exact (RepStosqPre.iff _).mpr ⟨pre.rip, extendStos ((RepStosqPre.iff _).mp pre).2 ext⟩

/-- The aggregate RAM effect on the partial store equals the selected RAM's
effect, including every source byte of a variable-length MOVS. -/
theorem RepeatOp.full_effect (op : RepeatOp) {p r small}
    (guard : op.aggregatePre p {r with external := small}) (ext : ExtendsStore small r.external) :
    op.aggregate p {r with external := small} = op.aggregate p r := by
  cases op with
  | stosb | stosq => rfl
  | movsb =>
    have read : ∀ j < (8 * (rcx.read r).toNat) / 8, (small[rsi.read r + BitVec.ofNat 64 j]?).isSome := by
      rcases guard with ⟨_, zero⟩ | pre
      · change rcx.read r = 0 at zero
        simp [zero]
      · intro j bound
        exact pre.srcMem j (by simpa using bound)
    have word := ext.load _ _ read
    simp only [RepeatOp.aggregate, repMovsbEffect, Operand.read] at word ⊢
    rw [word]
  | movsq =>
    have read : ∀ j < (64 * (rcx.read r).toNat) / 8, (small[rsi.read r + BitVec.ofNat 64 j]?).isSome := by
      rcases guard with ⟨_, zero⟩ | pre
      · change rcx.read r = 0 at zero
        simp [zero]
      · intro j bound
        apply pre.srcMem j
        change j < 8 * (rcx.read r).toNat
        omega
    have word := ext.load _ _ read
    simp only [RepeatOp.aggregate, repMovsqEffect, Operand.read] at word ⊢
    rw [word]

end ProvableZdr.Gate.CryptoBridge.AesGcm

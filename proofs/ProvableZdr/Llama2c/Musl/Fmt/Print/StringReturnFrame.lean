import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFlushResult
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringDryCopy
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFrame

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

/-- Stores from the emitting call through the temporary-buffer epilogue
avoid the saved old buffer and all seven vfprintf return words. -/
def SnEffects (B D : BitVec 64) (L : Nat) (W : List Range) := ∀ w∈W,
    (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+400) ∨
    (B.toNat+440≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨
    (B.toNat+832≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+1080) ∨
    (D.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤D.toNat+(L+1))

theorem SnEffects.append {B D L W V} (a : SnEffects B D L W) (b : SnEffects B D L V) :
    SnEffects B D L (W++V) := by
  intro w hw; exact (List.mem_append.mp hw).elim (a w) (b w)

theorem bodyEffects {B D : BitVec 64} {L : Nat} (low : B.toNat+1328≤Memory.userLimit) :
    SnEffects B D L (snWall B D L) := by
  intro w hw; simp only [snWall,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl <;> sn_arith low

theorem flushEffects {B D : BitVec 64} {L : Nat} (low : B.toNat+1328≤Memory.userLimit) :
    SnEffects B D L (flushWrites B D L) := by
  intro w hw; simp only [flushWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> sn_arith low

theorem SnEffects.away {B D L W m} (effects : SnEffects B D L W)
    (fr : Region m B 1328) (out : Region m D (L+1)) (apart : Apart m D (L+1) B 1328)
    {x : BitVec 64} {r : Nat} (safe : (B.toNat+400≤x.toNat ∧ x.toNat+r≤B.toNat+440) ∨
      (B.toNat+592≤x.toNat ∧ x.toNat+r≤B.toNat+832)) : Away m x r W := by
  intro w hw
  rcases effects w hw with g|g|g|g
  all_goals first | exact fr.apartNat (by omega) (by omega) (by omega) (by omega) (by omega)
                  | exact (fr.apartIn apart (by omega) (by omega)).sub out.low g.1 g.2

theorem SnEffects.footer {B D L W m m' vf} (effects : SnEffects B D L W)
    (fr : Region m B 1328) (out : Region m D (L+1)) (apart : Apart m D (L+1) B 1328)
    (sp : vf.rsp=B+808#64) (footer : Vfprintf.Footer vf m) (kept : KeptBytes m m' W) :
    Vfprintf.Footer vf m' := by
  apply footer.kept kept
  intro i hi
  have addr := vfFooterAddr sp fr.low i
  exact effects.away fr out apart (.inr ⟨by omega,by omega⟩)

theorem SnEffects.childWrites {c : PrintCall} {m m' W}
    (effects : SnEffects (stringBase c) (output c).1 (payload c).length W)
    (low : (stringBase c).toNat+1328≤Memory.userLimit) (outLow : (output c).1.toNat+(output c).2≤Memory.userLimit)
    (kept : KeptBytes m m' W) : KeptBytes m m' (stringChildWrites c) := by
  apply (KeptBytes.refl ..).absorb kept
  intro w hw
  rcases effects w hw with g|g|g|g
  all_goals first
    | exact ⟨(stringBase c,1080),by simp [stringChildWrites],by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    | exact ⟨output c,by simp [stringChildWrites],g.1,g.2,outLow⟩

theorem payloadNonzero {c : PrintCall} (h : SprintfEntry c) : 0∉payload c := by
  have a := h.first.2.cstring.1
  cases f : c.format
  all_goals try have b := (h.second (by rw [f]; rfl)).2.cstring.1
  all_goals simp only [payload,f,StringFormat.render,List.mem_append,not_or]
  all_goals repeat' first | assumption | constructor | decide +kernel

end ProvableZdr.Llama2c.Musl.Fmt.Print

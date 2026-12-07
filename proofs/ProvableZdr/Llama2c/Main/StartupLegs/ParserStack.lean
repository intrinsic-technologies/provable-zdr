import ProvableZdr.Llama2c.Main.Argv.Geometry

namespace ProvableZdr.Llama2c.Main.Argv

open X86Proofs LinuxUser LinuxUserProofs

/-- After parsing any prefix of the frozen argv, each prompt's last byte
    still has its main-entry value. Only the zero-input atof handler needs
    its two disjoint scratch ranges. -/
theorem Writes.promptByte {c raw ptr i m} (g : Geometry c raw ptr) (writes : Writes c i m)
    {d : BitVec 64} (offset : d = 1729 ∨ d = 1217) :
    memLoad m (sp c - d) 8 = memLoad c.mem (sp c - d) 8 := by
  let B := sp c
  have lower := g.lower
  have upper := g.upper
  have bound := g.args.range
  have rsp : B = c.rsp - 968 := rfl
  have limit : c.rsp.toNat ≤ Memory.userLimit := by omega
  have lo : 8672 ≤ B.toNat := by rw [rsp]; bv_omega
  have hi : B.toNat + 968 ≤ Memory.userLimit := by rw [rsp]; bv_omega
  have room : (B - d).toNat + 1 ≤ Memory.userLimit := by
    rcases offset with rfl|rfl <;> bv_omega
  let clear := fun r : Range => r.1.toNat + r.2 ≤ Memory.userLimit ∧ NumDisjoint (B-d,1) r
  have storeFrame {a b : KernelData} {W : List Range}
      (fr : KeptBytes a b W) (inj : AllInjective a) (apart : ∀ r ∈ W, clear r) :
      memLoad b (B-d) 8 = memLoad a (B-d) 8 := fr.load_disj inj room apart
  have start : ∀ r ∈ initialRanges c, clear r := by
    intro r member
    simp only [initialRanges,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      rcases offset with rfl|rfl <;> dsimp only [clear,NumDisjoint,sp,B,Prod.fst,Prod.snd] <;>
        constructor <;> first | (right; bv_omega) | bv_omega
  have push : clear (B-8,8) := by
    rcases offset with rfl|rfl <;> dsimp only [clear,NumDisjoint,Prod.fst,Prod.snd] <;>
      constructor <;> first | (left; bv_omega) | bv_omega
  have atValue {f v m n} (effect : Written f v m n) (stack : word v 4 = B)
      (inj : AllInjective m) : memLoad n (B-d) 8 = memLoad m (B-d) 8 := by
    cases f with
    | temperature =>
      have fr := effect.2.2
      rw [stack] at fr
      apply storeFrame fr inj
      intro r member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl
      · exact push
      all_goals
        rcases offset with rfl|rfl <;> dsimp only [clear,NumDisjoint,Prod.fst,Prod.snd] <;>
          constructor <;> first | (left; bv_omega) | (right; bv_omega) | bv_omega
    | tokenizer | mode | seed | steps =>
      have fr := effect.frame
      rw [stack] at fr
      apply storeFrame fr inj
      rintro r member
      obtain rfl := List.mem_singleton.mp member
      first | exact push
            | (rcases offset with rfl|rfl <;> dsimp only [clear,NumDisjoint,Prod.fst,Prod.snd] <;>
                constructor <;> first | (left; bv_omega) | bv_omega)
  induction writes with
  | start => exact storeFrame (Writes.frame (Writes.start (c := c))) g.injective start
  | @handle _ prev _ _ prior cursor effect ih =>
    have inj := g.injective.of_space prior.frame.space
    have step := KeptBytes.store prev (B-8) lenPC
    exact (atValue effect cursor.stack (inj.of_space step.space)).trans
      ((storeFrame step inj (fun _ member => List.mem_singleton.mp member ▸ push)).trans ih)

end ProvableZdr.Llama2c.Main.Argv

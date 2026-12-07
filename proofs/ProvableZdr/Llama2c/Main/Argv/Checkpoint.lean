import ProvableZdr.Llama2c.Main.Argv.Geometry

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86Proofs LinuxUser LinuxUserProofs

private abbrev savedSlots (c : Call) : List Range :=
  [(c.rsp-8,8),(c.rsp-16,8),(c.rsp-24,8),(c.rsp-32,8),(c.rsp-40,8),(c.rsp-48,8)]

private theorem saveFrame (c : Call) : KeptBytes c.mem (saves c) (savedSlots c) :=
  (((((KeptBytes.store c.mem _ (word c.args 15)).trans (KeptBytes.store _ _ (word c.args 14))).trans
    (KeptBytes.store _ _ (word c.args 13))).trans (KeptBytes.store _ _ (word c.args 12))).trans
    (KeptBytes.store _ _ (word c.args 5))).trans (KeptBytes.store _ _ (word c.args 3))

private abbrev defaults (c : Call) : List Range :=
  [(sp c,4),(sp c+32,8),(sp c+8,8),(sp c+24,8),(sp c+4,4),(sp c+16,8)]

private theorem defaultFrame (c : Call) : KeptBytes (withCheckpoint c) (initialStore c) (defaults c) :=
  (((((KeptBytes.store (withCheckpoint c) _ (0x3f666666 : BitVec 32)).trans (KeptBytes.store _ _ (0 : BitVec 64))).trans
    (KeptBytes.store _ _ (0x4130ed : BitVec 64))).trans (KeptBytes.store _ _ (0 : BitVec 64))).trans
    (KeptBytes.store _ _ (0x3f800000 : BitVec 32))).trans (KeptBytes.store _ _ (0x4130f6 : BitVec 64))

/-- The pointer copied from argv[1] remains in the stack slot at RSP+40
    after every release flag, including atof's writes below RSP. -/
theorem Geometry.checkpoint {c raw ptr i m} (g : Geometry c raw ptr) (parsed : Writes c i m) :
    memLoad m (sp c+40) 64 = ptr 1 := by
  have lower := g.lower
  have upper := g.upper
  have top := g.args.range
  have keep {a b : KernelData} {W : List Range} (same : Memory.space a=Memory.space c.mem)
      (fr : KeptBytes a b W) (below : ∀ r∈W, r.1.toNat+r.2≤(sp c+40).toNat) :
      memLoad b (sp c+40) 64=memLoad a (sp c+40) 64 := by
    have lo : (sp c+40).toNat+8≤Memory.userLimit := by unfold sp; bv_omega
    exact fr.load_disj (g.injective.of_space same) lo (fun r hr =>
      ⟨Nat.le_trans (below r hr) (by omega),Or.inr (below r hr)⟩)
  induction parsed with
  | start =>
    have frame := saveFrame c
    have args := g.args.afterWrites g.injective frame (by
      intro r hr
      simp only [savedSlots,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> bv_omega)
    have value : memLoad (saves c) (base c+8) 64=ptr 1 := g.vector ▸ (args.slot 1).2
    have addr : sp c-8+BitVec.ofNat 64 48=sp c+40 := by bv_omega
    have written := g.frame.hit (a:=48) (memLoad (saves c) (base c+8) 64) frame.space (by decide)
    rw [addr] at written
    refine (keep (by simpa only [withCheckpoint,space_memStore] using frame.space) (defaultFrame c) ?_).trans (written.trans value)
    intro r hr
    simp only [defaults,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [sp] <;> bv_omega
  | @handle j m n v prior cur effect ih =>
    have update := effect.frame
    rw [cur.stack] at update
    have fr := (KeptBytes.store m (sp c-8) lenPC).trans update
    refine (keep prior.frame.space fr ?_).trans ih
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · rcases List.mem_singleton.mp h with rfl
      dsimp only [sp]; bv_omega
    · cases tag : flag j <;> rw [tag] at h <;>
        simp only [effects,List.mem_cons,List.not_mem_nil,or_false] at h
      all_goals first | (rcases h with rfl|rfl|rfl) | (subst r)
      all_goals dsimp only [sp]; bv_omega

end ProvableZdr.Llama2c.Main.Argv

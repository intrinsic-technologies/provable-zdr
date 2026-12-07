import ProvableZdr.Llama2c.Main.Argv.Geometry

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86Proofs LinuxUser LinuxUserProofs

private theorem belowSlot {c raw ptr m n W} (g : Geometry c raw ptr)
    (same : Memory.space m=Memory.space c.mem) (fr : KeptBytes m n W) {p : BitVec 64}
    (low : p.toNat+8≤Memory.userLimit) (below : ∀ r∈W, r.1.toNat+r.2≤p.toNat) :
    memLoad n p 64=memLoad m p 64 :=
  fr.load_disj (g.injective.of_space same) low (fun r hr => ⟨Nat.le_trans (below r hr) (by omega),Or.inr (below r hr)⟩)

private theorem initialNulls {c raw ptr} (g : Geometry c raw ptr) :
    memLoad (initialStore c) (sp c+24) 64=0 ∧ memLoad (initialStore c) (sp c+32) 64=0 := by
  have lo := g.lower; have up := g.upper; have top := g.args.range
  let p := memStore (withCheckpoint c) (sp c) (0x3f666666 : BitVec 32)
  let user := memStore p (sp c+32) (0 : BitVec 64)
  let system := memStore (firstDefaults c) (sp c+24) (0 : BitVec 64)
  have ps : Memory.space p=Memory.space c.mem := by simp only [p,withCheckpoint,saves,space_memStore]
  have fs : Memory.space (firstDefaults c)=Memory.space c.mem := by simp only [firstDefaults,withCheckpoint,saves,space_memStore]
  have u := g.frame.hit (a:=40) (0 : BitVec 64) ps (by decide)
  have s := g.frame.hit (a:=32) (0 : BitVec 64) fs (by decide)
  rw [show sp c-8+BitVec.ofNat 64 40=sp c+32 by bv_omega] at u
  rw [show sp c-8+BitVec.ofNat 64 32=sp c+24 by bv_omega] at s
  have end_ := (KeptBytes.store system (sp c+4) (0x3f800000 : BitVec 32)).trans
    (KeptBytes.store _ (sp c+16) (0x4130f6 : BitVec 64))
  have middle := (KeptBytes.store user (sp c+8) (0x4130ed : BitVec 64)).trans
    (KeptBytes.store _ (sp c+24) (0 : BitVec 64))
  constructor
  · refine (belowSlot g ((space_memStore ..).trans fs) end_ ?_ ?_).trans s
    · unfold sp; bv_omega
    · intro r hr; change r∈[_,_] at hr
      rcases List.mem_cons.mp hr with rfl|hr
      · dsimp [sp]; bv_omega
      · obtain rfl := List.mem_singleton.mp hr; dsimp [sp]; bv_omega
  · refine (belowSlot g ((space_memStore ..).trans ps) (middle.trans end_) ?_ ?_).trans u
    · unfold sp; bv_omega
    · intro r hr
      change r∈[(sp c+8,8),(sp c+24,8),(sp c+4,4),(sp c+16,8)] at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl <;> dsimp [sp] <;> bv_omega

/-- No release option supplies either prompt pointer. Both words retain
    the zero initialized by main, including across the scratch writes in atof. -/
theorem Geometry.promptNulls {c raw ptr i m} (g : Geometry c raw ptr) (parsed : Writes c i m) :
    memLoad m (sp c+24) 64=0 ∧ memLoad m (sp c+32) 64=0 := by
  have lo := g.lower; have up := g.upper; have top := g.args.range
  induction parsed with
  | start => exact initialNulls g
  | @handle j m n v prior cur written ih =>
    have update := written.frame
    rw [cur.stack] at update
    have fr := (KeptBytes.store m (sp c-8) lenPC).trans update
    have below : ∀ r∈[(sp c-8,8)]++effects (flag j) (sp c), r.1.toNat+r.2≤(sp c+24).toNat := by
      intro r hr; rcases List.mem_append.mp hr with hr|hr
      · obtain rfl := List.mem_singleton.mp hr; dsimp [sp]; bv_omega
      · cases tag : flag j <;> rw [tag] at hr <;>
          simp only [effects,List.mem_cons,List.not_mem_nil,or_false] at hr
        all_goals first | (rcases hr with rfl|rfl|rfl) | subst r
        all_goals dsimp [sp]; bv_omega
    exact ⟨(belowSlot g prior.frame.space fr (by unfold sp; bv_omega) below).trans ih.1,
      (belowSlot g prior.frame.space fr (by unfold sp; bv_omega)
        (fun r hr => Nat.le_trans (below r hr) (by unfold sp; bv_omega))).trans ih.2⟩

end ProvableZdr.Llama2c.Main.Argv

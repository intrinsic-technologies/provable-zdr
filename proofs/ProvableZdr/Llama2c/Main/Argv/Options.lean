import ProvableZdr.Llama2c.Main.Argv.Geometry

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86Proofs LinuxUser LinuxUserProofs

private def turn : PointerFlag → Fin 5 | .tokenizer => 0 | .mode => 1
private def argIndex : PointerFlag → Fin 12 | .tokenizer => 3 | .mode => 5

private theorem onStack (c : Call) (off : Nat) :
    sp c-8+BitVec.ofNat 64 (8+off)=sp c+BitVec.ofNat 64 off := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem geometrySlot {c raw ptr m v} {i : Fin 5} (g : Geometry c raw ptr)
    (prior : Writes c i.val m) (cur : Cursor (base c) (sp c) i.val v) (f : PointerFlag)
    (hit : i=turn f) :
    argPtr v (pushed (sp c) m)=ptr (argIndex f) := by
  subst i
  have low := g.lower
  have up := g.upper
  have fr := prior.frame.trans (KeptBytes.store m (sp c-8) lenPC)
  have args := g.args.afterWrites g.injective fr (fun r hr => by
    rcases List.mem_append.mp hr with hr|hr
    · exact Nat.le_trans (rangeBounds c (by omega) (n:=(turn f).val) (by have := (turn f).isLt; omega) r hr).2 up
    · obtain rfl := List.mem_singleton.mp hr
      dsimp only [sp]; bv_omega)
  have eq : word v 15+24=raw+8+BitVec.ofNat 64 (8*(argIndex f).val) := by
    rw [cur.cursor,g.vector]; cases f
    · change raw+8+0+24=raw+8+24; bv_omega
    · change raw+8+16+24=raw+8+40; bv_omega
  unfold argPtr
  rw [eq]; exact (args.slot (argIndex f)).2

/-- The pointers written by the -z and -m handlers survive atof, both atoi
    calls, and every later parser store up to the first builder. -/
private theorem Geometry.optionPointer {c raw ptr i m} (g : Geometry c raw ptr) (parsed : Writes c i m)
    (f : PointerFlag) (done_ : (turn f).val<i) :
    memLoad m (sp c+BitVec.ofNat 64 f.offset) 64=ptr (argIndex f) := by
  have low := g.lower
  have up := g.upper
  have top := g.args.range
  induction parsed with
  | start => omega
  | @handle j m n v prior cur written ih =>
    by_cases same : j=turn f
    · have value := geometrySlot g prior cur f same
      subst j
      have hs : Memory.space (pushed (sp c) m)=Memory.space c.mem := (space_memStore ..).trans prior.frame.space
      have store : n=memStore (pushed (sp c) m) (sp c+BitVec.ofNat 64 f.offset) (argPtr v (pushed (sp c) m)) := by
        cases f with
        | tokenizer => change n=memStore _ (word v 4+16) _ at written; rwa [cur.stack] at written
        | mode => change n=memStore _ (word v 4+8) _ at written; rwa [cur.stack] at written
      have hit := g.frame.hit (a:=8+f.offset) (argPtr v (pushed (sp c) m)) hs (by cases f <;> decide)
      rw [onStack] at hit
      rw [store]; exact hit.trans value
    · have late : (turn f).val<j.val := by
        have ne : j.val≠(turn f).val := fun eq => same (Fin.ext eq)
        omega
      have update := written.frame
      rw [cur.stack] at update
      have fr := (KeptBytes.store m (sp c-8) lenPC).trans update
      apply (fr.load_disj (g.injective.of_space prior.frame.space) ?_ ?_).trans (ih late)
      · cases f <;> dsimp [PointerFlag.offset,sp] <;> bv_omega
      · intro r hr
        have bound : r.1.toNat+r.2≤(sp c+BitVec.ofNat 64 f.offset).toNat := by
          rcases List.mem_append.mp hr with hr|hr
          · obtain rfl := List.mem_singleton.mp hr
            cases f <;> dsimp [sp,PointerFlag.offset] <;> bv_omega
          · have tags : (flag j=.mode ∧ f=.tokenizer) ∨ flag j=.temperature ∨ flag j=.seed ∨ flag j=.steps := by
              cases f with
              | tokenizer =>
                have t := (show ∀ k : Fin 5, 0<k.val → flag k=.mode ∨ flag k=.temperature ∨ flag k=.seed ∨ flag k=.steps by decide +kernel) j late
                exact t.imp_left (fun h => ⟨h,rfl⟩)
              | mode =>
                exact .inr ((show ∀ k : Fin 5, 1<k.val → flag k=.temperature ∨ flag k=.seed ∨ flag k=.steps by decide +kernel) j late)
            rcases tags with ⟨tag,rfl⟩|tag|tag|tag <;> rw [tag] at hr
            all_goals simp only [effects,List.mem_cons,List.not_mem_nil,or_false] at hr
            all_goals first | (rcases hr with rfl|rfl|rfl) | subst r
            all_goals first | (cases f <;> dsimp [sp,PointerFlag.offset] <;> bv_omega) | (dsimp [sp,PointerFlag.offset]; bv_omega)
        refine ⟨Nat.le_trans bound ?_,Or.inr bound⟩
        cases f <;> dsimp [sp,PointerFlag.offset] <;> bv_omega

theorem Geometry.tokenizer {c raw ptr m} (g : Geometry c raw ptr) (parsed : Writes c 5 m) :
    memLoad m (sp c+16) 64=ptr 3 := g.optionPointer parsed .tokenizer (by decide)

theorem Geometry.mode {c raw ptr m} (g : Geometry c raw ptr) (parsed : Writes c 5 m) :
    memLoad m (sp c+8) 64=ptr 5 := g.optionPointer parsed .mode (by decide)

end ProvableZdr.Llama2c.Main.Argv

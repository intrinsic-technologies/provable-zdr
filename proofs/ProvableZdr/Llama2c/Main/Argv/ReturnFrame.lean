import ProvableZdr.Llama2c.Main.Argv.Geometry
import ProvableZdr.Llama2c.Main.LegPlans.Return
import ProvableZdr.Llama2c.Musl.Fn.StackWords

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86Proofs LinuxUser LinuxUserProofs
open StackWords (Room slot save save_load readSaved)

private def pushes (c : Call) : List (Fin 7 × BitVec 64) :=
  [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),
   (4,word c.args 12),(5,word c.args 5),(6,word c.args 3)]

private def incoming (c : Call) (i : Fin 7) : BitVec 64 :=
  #[c.ret,word c.args 15,word c.args 14,word c.args 13,word c.args 12,word c.args 5,word c.args 3][i.val]

private theorem room {c raw ptr} (g : Geometry c raw ptr) : Room 6 c := by
  have low := g.lower; have up := g.upper; have top := g.args.range
  have eq (i : Fin 7) : sp c-8+BitVec.ofNat 64 (976-8*i.val)=slot c i := by
    have sub : 8*i.val+(976-8*i.val)=976 := by have := i.isLt; omega
    have val := congrArg (BitVec.ofNat 64) sub
    rw [BitVec.ofNat_add] at val; unfold sp slot; bv_omega
  refine ⟨fun i => eq i ▸ g.frame.readAt _ 8 (by omega) (by decide),
    fun i _ => eq i ▸ g.frame.writeAt _ 8 (by omega) (by decide),?_⟩
  intro i j ne; rw [←eq i,←eq j]
  apply g.frame.apartAt <;> try decide
  · omega
  · omega
  · have diff : i.val≠j.val := fun h => ne (Fin.ext h)
    have := i.isLt; have := j.isLt; omega

private theorem inSaves {c raw ptr} (g : Geometry c raw ptr) (i : Fin 7) :
    memLoad (saves c) (slot c i) 64=incoming c i := by
  have eq : StackWords.save c (pushes c) c.mem=saves c := rfl
  rw [←eq,save_load c (room g) i _ _ rfl]
  · have all_ := (show ∀ j : Fin 7, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by decide) i
    rcases all_ with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact congrArg (fun x => memLoad c.mem x 64) (show c.rsp-0=c.rsp by bv_omega)
    all_goals rfl
  · intro p hp
    simp only [pushes,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide

private theorem rest {c raw ptr m n W} (g : Geometry c raw ptr) (i : Fin 7)
    (same : Memory.space m=Memory.space c.mem) (fr : KeptBytes m n W)
    (below : ∀ r∈W, r.1.toNat+r.2≤c.rsp.toNat-48) :
    memLoad n (slot c i) 64=memLoad m (slot c i) 64 := by
  have small := i.isLt; have lo := g.lower
  have num : (slot c i).toNat=c.rsp.toNat-8*i.val := rsp_sub_toNat (by omega)
  have bound := ((room g).read i).1
  exact fr.load_disj (g.injective.of_space same) bound (fun r hr =>
    ⟨Nat.le_trans (below r hr) (by rw [num] at bound; omega),Or.inr (Nat.le_trans (below r hr) (by rw [num]; omega))⟩)

private theorem words {c raw ptr m k} (g : Geometry c raw ptr) (parsed : Writes c k m) (i : Fin 7) :
    memLoad m (slot c i) 64=incoming c i := by
  have lo := g.lower; have up := g.upper; have top := g.args.range
  induction parsed with
  | start =>
    let file := KeptBytes.store (saves c) (sp c+40) (memLoad (saves c) (base c+8) 64)
    have topP := file.trans (KeptBytes.store _ (sp c) (0x3f666666 : BitVec 32))
    have user := topP.trans (KeptBytes.store _ (sp c+32) (0 : BitVec 64))
    have mode := user.trans (KeptBytes.store _ (sp c+8) (0x4130ed : BitVec 64))
    have system := mode.trans (KeptBytes.store _ (sp c+24) (0 : BitVec 64))
    have temp := system.trans (KeptBytes.store _ (sp c+4) (0x3f800000 : BitVec 32))
    have defaults := temp.trans (KeptBytes.store _ (sp c+16) (0x4130f6 : BitVec 64))
    apply (rest g i (by simp only [saves,space_memStore]) defaults ?_).trans (inSaves g i)
    intro r hr
    change r∈[(sp c+40,8),(sp c,4),(sp c+32,8),(sp c+8,8),(sp c+24,8),(sp c+4,4),(sp c+16,8)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [sp] <;> bv_omega
  | @handle j m n v prior cur written ih =>
    have update := written.frame
    rw [cur.stack] at update
    apply (rest g i prior.frame.space ((KeptBytes.store m (sp c-8) lenPC).trans update) ?_).trans ih
    intro r hr; rcases List.mem_append.mp hr with hr|hr
    · obtain rfl := List.mem_singleton.mp hr; dsimp [sp]; bv_omega
    · cases tag : flag j <;> rw [tag] at hr <;> simp only [effects,List.mem_cons,List.not_mem_nil,or_false] at hr
      all_goals first | (rcases hr with rfl|rfl|rfl) | subst r
      all_goals dsimp [sp]; bv_omega

/-- The actual parser fills the six spill slots and preserves the CRT return
    PC below main's incoming arguments, including through every atof store. -/
theorem Geometry.returnFrame {c raw ptr v m} (g : Geometry c raw ptr) (parsed : At c 5 v m)
    (low : c.ret.toNat<Memory.userLimit) : LegPlans.ReturnFrame c v m := by
  have load (i : Fin 7) : memLoad m (slot c i) 64=incoming c i := words g parsed.writes i
  have reg (k : Nat) (fit : k+8≤976) : Readable m (word v 4+BitVec.ofNat 64 k) 8 := by
    have eq : sp c-8+BitVec.ofNat 64 (8+k)=sp c+BitVec.ofNat 64 k := by rw [BitVec.ofNat_add]; bv_omega
    rw [parsed.cursor.stack,←eq]; exact (g.frame.ofSpace parsed.writes.frame.space).readAt _ _ (by omega) (by decide)
  refine ⟨?_,fun k hk => reg k ?_,?_,low,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [parsed.cursor.stack]; unfold sp; bv_omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [parsed.cursor.stack,show sp c+968=slot c (0 : Fin 7) by change c.rsp-968+968=c.rsp-(0 : BitVec 64); bv_omega]; exact load 0
  · rw [parsed.cursor.stack,show sp c+920=slot c (6 : Fin 7) by change c.rsp-968+920=c.rsp-(48 : BitVec 64); bv_omega]; exact load 6
  · rw [parsed.cursor.stack,show sp c+928=slot c (5 : Fin 7) by change c.rsp-968+928=c.rsp-(40 : BitVec 64); bv_omega]; exact load 5
  · rw [parsed.cursor.stack,show sp c+936=slot c (4 : Fin 7) by change c.rsp-968+936=c.rsp-(32 : BitVec 64); bv_omega]; exact load 4
  · rw [parsed.cursor.stack,show sp c+944=slot c (3 : Fin 7) by change c.rsp-968+944=c.rsp-(24 : BitVec 64); bv_omega]; exact load 3
  · rw [parsed.cursor.stack,show sp c+952=slot c (2 : Fin 7) by change c.rsp-968+952=c.rsp-(16 : BitVec 64); bv_omega]; exact load 2
  · rw [parsed.cursor.stack,show sp c+960=slot c (1 : Fin 7) by change c.rsp-968+960=c.rsp-(8 : BitVec 64); bv_omega]; exact load 1
  · exact Prod.ext parsed.fs (congrArg Prelude.Execution.CallingConvention.mxcsrControlBits parsed.mx)

end ProvableZdr.Llama2c.Main.Argv

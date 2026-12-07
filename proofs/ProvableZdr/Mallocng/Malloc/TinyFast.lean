import ProvableZdr.Mallocng.Malloc.FastPost
import ProvableZdr.Mallocng.Malloc.ClassEntry

namespace ProvableZdr.Mallocng.Malloc
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe ExecWithin savedControls)
open AllocSlot (saved)

/-- Every chosen class with an available slot meets the complete public
postcondition from the active head, including reusable singleton mappings. -/
theorem chosen_fast_post_at_depth {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {Rule c g} (hp : HeapPre c c.call.args c.call.mem) (v : Regs) (hg : g ∈ c.H.metas)
    (chosen : ChosenClass (word c.call.args 7).toNat g.sc) (small : (word c.call.args 7).toNat < 131052)
    (mask : g.avail ≠ 0) (ptr : word v 15 = g.addr) (lock : word v 14 = mallocLockAddr)
    (req : word v 5 = word c.call.args 7) (sp : word v 4 = c.call.rsp - 72)
    (ctl : savedControls v = savedControls c.call.args) (df : v[22] = c.call.args[22]) :
    ∃ o, ExecWithin image 304 (blk 46 Fn.__libc_malloc_impl.b46 v (saved c.call) []) o ∧ (ScratchDepth.mallocSpecAt depth Rule).post c o [] := by
  obtain ⟨layout, fits⟩ := reused_layout hp.inv.1 hg chosen small (.inl mask)
  exact fast_post_at_depth lower upper hp v hg layout fits mask ptr lock req sp ctl df

/-- Available-slot return under the original public contract. -/
theorem chosen_fast_post {Rule c g} (hp : HeapPre c c.call.args c.call.mem) (v : Regs) (hg : g ∈ c.H.metas)
    (chosen : ChosenClass (word c.call.args 7).toNat g.sc) (small : (word c.call.args 7).toNat < 131052)
    (mask : g.avail ≠ 0) (ptr : word v 15 = g.addr) (lock : word v 14 = mallocLockAddr)
    (req : word v 5 = word c.call.args 7) (sp : word v 4 = c.call.rsp - 72)
    (ctl : savedControls v = savedControls c.call.args) (df : v[22] = c.call.args[22]) :
    ∃ o, ExecWithin image 304 (blk 46 Fn.__libc_malloc_impl.b46 v (saved c.call) []) o ∧ (mallocSpec Rule).post c o [] :=
  chosen_fast_post_at_depth (by decide) (Nat.le_refl _) hp v hg chosen small mask ptr lock req sp ctl df

/-- A small request on a regular nonempty class head satisfies the complete
public malloc contract, starting at the real function entry. This includes
the tokenizer's available-slot calls in classes zero and one. -/
theorem small_nonempty_post {Rule} {c : HeapCall} {g : Meta} (hp : HeapPre c c.call.args c.call.mem)
    (small : (word c.call.args 7).toNat≤156) (member : g∈c.H.metas)
    (cls : g.sc=((word c.call.args 7).toNat+3)/16) (head : c.H.active g.sc=g.addr) (nz : g.avail≠0) :
    ∃ o, ExecWithin image 384 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧ (mallocSpec Rule).post c o [] := by
  let n := (word c.call.args 7).toNat
  have hsc : g.sc<10 := by omega
  have chosen : ChosenClass n g.sc := Or.inl (by
    change g.sc=AllocSlot.parentClass ((n+3)/16)
    rw [AllocSlot.parentClass,ite_eq_left (by change (n+3)/16<10; dsimp [n]; omega)]
    exact cls)
  obtain ⟨u,start,sp,ku⟩ := malloc_entry c.call [] (stack_words hp 6 (by decide))
  rw [ite_eq_right (by unfold requestMax; omega)] at start
  have arg : word u 7=word c.call.args 7 := congrArg (Value.get 64) (ku 7 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨a,dispatch,bp,ka⟩ := b1_dispatch u (saved c.call) []
  rw [arg,ite_eq_right (by unfold mmapThreshold; omega)] at dispatch
  have ax : word a 7=BitVec.ofNat 64 n := by rw [word,ka 7 (by decide) (by decide) (by decide) (by decide)]; change word u 7=_; rw [arg]; simp [n]
  obtain ⟨b,branch,rdx,kb⟩ := b2_small a (saved c.call) [] n ax small
  change word b 2=BitVec.ofNat 64 ((n+3)/16) at rdx
  have sc : word b 2=BitVec.ofNat 64 g.sc := cls ▸ rdx
  obtain ⟨d,ext,bx,_,kd⟩ := b7_class b (saved c.call) [] g.sc (by omega) sc
  have mem := (saved_inv hp).2.1
  obtain ⟨e,noLock,lock,bx',_,ke⟩ := b8_singleThread d (saved c.call) [] mem
  obtain ⟨v,active,ptr,_,lock',_,_,kv⟩ := b9_head e (saved c.call) [] g.sc mem (by omega) (bx'.trans bx)
  have notNull : c.H.active g.sc≠0 := head ▸ hp.inv.1.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem member))
  rw [ite_eq_right notNull] at active
  have kept := ((kb.trans kd).trans ke).trans kv
  have ass : word a 4=word u 4 := congrArg (Value.get 64) (ka 4 (by decide) (by decide) (by decide) (by decide))
  have ctrl : savedControls a=savedControls c.call.args := by unfold savedControls; rw [ka,ka,ku,ku] <;> decide
  have df : a[22]=c.call.args[22] := (ka 22 (by decide) (by decide) (by decide) (by decide)).trans (ku 22 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨o,tail,post⟩ := chosen_fast_post (Rule:=Rule) hp v member chosen (by omega) nz (ptr.trans head) (lock'.trans lock)
    (kept.2.1.trans (bp.trans arg)) (kept.1.trans (ass.trans sp)) (kept.2.2.2.trans ctrl) (kept.2.2.1.trans df)
  have path := ((((StepsLe.blockAt (n:=24) func_malloc start (by decide)).trans (StepsLe.blockAt (n:=8) func_malloc dispatch (by decide))).trans
    (StepsLe.blockAt (n:=12) func_malloc branch (by decide))).trans (StepsLe.blockAt (n:=8) func_malloc ext (by decide))).trans
    ((StepsLe.blockAt (n:=12) func_malloc noLock (by decide)).trans (StepsLe.blockAt (n:=16) func_malloc active (by decide)))
  exact ⟨o,path.exec tail,post⟩

end ProvableZdr.Mallocng.Malloc

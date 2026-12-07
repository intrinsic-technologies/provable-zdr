import ProvableZdr.Mallocng.Malloc.ClassChoice
import ProvableZdr.Mallocng.Malloc.TinyFast

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe ExecWithin word savedControls)
open AllocSlot (parentClass saved)

/-- The unsigned size-class calculation, through the last lookup and optional
increment, starts at the small-request dispatch and ends before the lock test. -/
theorem ordinary_class_index {E H} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (n : Nat) (small : n < 131052) (req : word v 7 = BitVec.ofNat 64 n) (mem : HeapMem E m H) :
    let sc := parentClass ((n+3)/16)
    ∃ w, StepsLe image 104 (blk 2 Fn.__libc_malloc_impl.b2 v m s) (blk 8 Fn.__libc_malloc_impl.b8 w m s) ∧
      word w 3 = BitVec.ofNat 64 sc ∧ word w 2 = BitVec.ofNat 64 sc ∧ ClassKeeps v w := by
  intro sc
  let u := (n+3)/16
  have chosen : ChosenClass n sc := Or.inl rfl
  have valid := (chosen.fits small).1
  by_cases tiny : n ≤ 156
  · have ku : u < 10 := by dsimp [u]; omega
    have eq : sc = u := by change parentClass u = u; simp only [parentClass,ite_eq_left ku]
    obtain ⟨a, branch, idx, ka⟩ := b2_small v m s n req tiny
    obtain ⟨w, extend, ebx, edx, kw⟩ := b7_class a m s sc valid (eq ▸ idx)
    exact ⟨w, ((StepsLe.blockAt (n:=12) func_malloc branch (by decide)).trans
      (StepsLe.blockAt (n:=8) func_malloc extend (by decide))).mono (by decide), ebx,
      edx.trans (eq ▸ idx), ka.trans kw⟩
  · have lo : 10 ≤ u := by dsimp [u]; omega
    have hi : u < 8191 := by dsimp [u]; omega
    obtain ⟨a, branch, units, ka⟩ := b2_medium v m s n req (by omega) small
    obtain ⟨b, prefixStep, x, y, sum, table, kb⟩ := b3_prefix a m s u units
    obtain ⟨c, hash, log, sum', table', kc⟩ := b4_log b m s u mem hi x y
    obtain ⟨d, trial, kd⟩ := b5_table c m s u mem lo hi log (sum'.trans sum) (table'.trans table)
    have start := ((StepsLe.blockAt (n:=12) func_malloc branch (by decide)).trans
      (StepsLe.blockAt (n:=20) func_malloc prefixStep (by decide))).trans (StepsLe.blockAt (n:=20) func_malloc hash (by decide))
    have kept := ka.trans (kb.trans (kc.trans kd))
    rcases trial with ⟨finish, ebx, edx⟩ | ⟨inc, edx, eq⟩
    · exact ⟨d, (start.trans (StepsLe.blockAt (n:=20) func_malloc finish (by decide))).mono (by decide),
        ebx, edx.trans ebx, kept⟩
    · obtain ⟨e, add, result, ke⟩ := b6_increment d m s (classTrial u) (classIndices u lo hi).2.1 edx
      have found : word e 2 = BitVec.ofNat 64 sc := result.trans (congrArg (BitVec.ofNat 64) eq.symm)
      obtain ⟨w, extend, ebx, edx', kw⟩ := b7_class e m s sc valid found
      exact ⟨w, (((start.trans (StepsLe.blockAt (n:=20) func_malloc inc (by decide))).trans
        (StepsLe.blockAt (n:=8) func_malloc add (by decide))).trans
        (StepsLe.blockAt (n:=8) func_malloc extend (by decide))).mono (by decide),
        ebx, edx'.trans found, kept.trans (ke.trans kw)⟩

/-- Starting at the public implementation, every ordinary request whose base
class has an available head satisfies the public postcondition. -/
theorem ordinary_nonempty_post_at_depth {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {Rule c g} (hp : HeapPre c c.call.args c.call.mem)
    (small : (word c.call.args 7).toNat < 131052) (member : g ∈ c.H.metas)
    (cls : g.sc = parentClass (((word c.call.args 7).toNat+3)/16)) (head : c.H.active g.sc = g.addr) (nz : g.avail ≠ 0) :
    ∃ o, ExecWithin image 468 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧ (ScratchDepth.mallocSpecAt depth Rule).post c o [] := by
  let n := (word c.call.args 7).toNat
  obtain ⟨u, entry, sp, ku⟩ := malloc_entry c.call [] (stack_words hp 6 (by decide))
  rw [ite_eq_right (by unfold requestMax; omega)] at entry
  have arg : word u 7 = word c.call.args 7 := congrArg (Value.get 64) (ku 7 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨a, branch, bp, ka⟩ := b1_dispatch u (saved c.call) []
  rw [arg,ite_eq_right (by unfold mmapThreshold; omega)] at branch
  have ax : word a 7 = BitVec.ofNat 64 n := by
    rw [word,ka 7 (by decide) (by decide) (by decide) (by decide)]; change word u 7 = _; rw [arg]; simp [n]
  have mem := (saved_inv hp).2.1
  have chosen : ChosenClass n g.sc := Or.inl cls
  obtain ⟨b, index, bx, _, kb⟩ := ordinary_class_index a _ [] n small ax mem
  obtain ⟨d, quiet, lock, bx', _, kd⟩ := b8_singleThread b _ [] mem
  obtain ⟨v, active, ptr, _, lock', _, _, kv⟩ := b9_head d _ [] g.sc mem (chosen.fits small).1 (bx'.trans (cls ▸ bx))
  have ne : c.H.active g.sc ≠ 0 := head ▸ hp.inv.1.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem member))
  rw [ite_eq_right ne] at active
  have kept := kb.trans (kd.trans kv)
  have spA : word a 4 = word u 4 := congrArg (Value.get 64) (ka 4 (by decide) (by decide) (by decide) (by decide))
  have ctrl : savedControls a = savedControls c.call.args := by unfold savedControls; rw [ka,ka,ku,ku] <;> decide
  have df : a[22]=c.call.args[22] := (ka 22 (by decide) (by decide) (by decide) (by decide)).trans (ku 22 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨o,finish,post⟩ := chosen_fast_post_at_depth (Rule:=Rule) lower upper hp v member chosen small nz
    (ptr.trans head) (lock'.trans lock) (kept.2.1.trans (bp.trans arg)) (kept.1.trans (spA.trans sp))
    (kept.2.2.2.trans ctrl) (kept.2.2.1.trans df)
  have path := ((((StepsLe.blockAt (n:=24) func_malloc entry (by decide)).trans
    (StepsLe.blockAt (n:=8) func_malloc branch (by decide))).trans index).trans
    (StepsLe.blockAt (n:=12) func_malloc quiet (by decide))).trans (StepsLe.blockAt (n:=16) func_malloc active (by decide))
  exact ⟨o,path.exec finish,post⟩

/-- The complete ordinary nonempty return under the original public contract. -/
theorem ordinary_nonempty_post {Rule c g} (hp : HeapPre c c.call.args c.call.mem)
    (small : (word c.call.args 7).toNat < 131052) (member : g ∈ c.H.metas)
    (cls : g.sc = parentClass (((word c.call.args 7).toNat+3)/16)) (head : c.H.active g.sc = g.addr) (nz : g.avail ≠ 0) :
    ∃ o, ExecWithin image 468 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧ (mallocSpec Rule).post c o [] :=
  ordinary_nonempty_post_at_depth (by decide) (Nat.le_refl _) hp small member cls head nz

end ProvableZdr.Mallocng.Malloc

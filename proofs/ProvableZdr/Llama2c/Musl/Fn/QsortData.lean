import ProvableZdr.Llama2c.Musl.Fn.QsortSift

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- A view of the current 32,000 TokenIndex records. A rotation may change
which token is in a cell. The token strings reside outside both writable regions. -/
structure Vocab (c : Call) (m : KernelData) (keys : Nat → List UInt8) (limit : Nat) : Prop where
  read : Readable m (header c).base 512000
  write : Writable code m (header c).base 512000
  away : NumDisjoint ((header c).base,512000) (bottom c,2296)
  element : ∀ i < 32000, Bsearch.Operand m (cell (header c).base i) (keys i)
  strings : ∀ i < 32000, Apart m (memLoad m (cell (header c).base i) 64)
    ((keys i).length+1) (bottom c) 2296
  immutable : ∀ i < 32000, Apart m (memLoad m (cell (header c).base i) 64)
    ((keys i).length+1) (header c).base 512000
  short : ∀ i < 32000, (keys i).length ≤ limit

theorem Vocab.cellNat {c m keys limit} (d : Vocab c m keys limit) {i} (hi : i < 32000) :
    (cell (header c).base i).toNat = (header c).base.toNat+16*i :=
  toNat_add_ofNat d.read.1 (by omega : 16*i < 512000)

theorem Vocab.cellRead {c m keys limit} (d : Vocab c m keys limit) {i} (hi : i < 32000) :
    Readable m (cell (header c).base i) 16 := by
  have loc := d.cellNat hi
  apply d.read.sub <;> omega

theorem Vocab.cellWrite {c m keys limit} (d : Vocab c m keys limit) {i} (hi : i < 32000) :
    Writable code m (cell (header c).base i) 16 := by
  have loc := d.cellNat hi
  apply d.write.sub <;> omega

/-- Writes within the outer stack frame leave the complete vocabulary view intact. -/
theorem Vocab.afterStack {c m m' keys L W} (d : Vocab c m keys L) (s : Stack c)
    (inj : AllInjective m) (written : KeptBytes m m' W)
    (inside : ∀ r ∈ W, (bottom c).toNat ≤ r.1.toNat ∧ r.1.toNat+r.2 ≤ (bottom c).toNat+2296) :
    Vocab c m' keys L := by
  have sep (i : Nat) (hi : i < 32000) (r : Range) (mem : r ∈ W) :
      Bsearch.separated m (cell (header c).base i) (keys i) r := by
    obtain ⟨start, stop⟩ := inside r mem
    have loc := d.cellNat hi
    have dis : (header c).base.toNat+512000 ≤ (bottom c).toNat ∨
      (bottom c).toNat+2296 ≤ (header c).base.toNat := d.away
    have cap := s.read.1
    refine ⟨inj.apart (d.element i hi).ptr.1 (by omega) ?_, (d.strings i hi).sub cap start stop⟩
    change (cell (header c).base i).toNat+8 ≤ r.1.toNat ∨ r.1.toNat+r.2 ≤ (cell (header c).base i).toNat
    omega
  have ptr (i : Nat) (hi : i < 32000) :=
    written.load (n := 64) (d.element i hi).ptr.1 (fun r hr => (sep i hi r hr).1)
  refine ⟨written.readable d.read,written.writable d.write,d.away,
    fun i hi => (d.element i hi).kept written (sep i hi),?_,?_,d.short⟩
  · intro i hi; rw [ptr i hi]; exact Apart.of_space' written.space (d.strings i hi)
  · intro i hi; rw [ptr i hi]; exact Apart.of_space' written.space (d.immutable i hi)

theorem initialFrame (c : Call) (s : Stack c) : KeptBytes c.mem (loopMem c) [(bottom c,2288)] := by
  have init := (KeptBytes.refl c.mem [(bottom c,2288)]).absorb (setupFrame c) (by
    intro r hr
    obtain ⟨⟨i,x⟩,hi,rfl⟩ := List.mem_map.mp hr
    have pos : i ≠ 0 := by
      simp only [initWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hi
      rcases hi with (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;> decide
    have ne : i.val ≠ 0 := fun eq => pos (Fin.ext eq)
    have loc := s.slotNat i; have b := s.bot; have lo := s.low; have ib := i.isLt
    exact ⟨_,.head _,(s.slotInside i).1,show (slot c i).toNat+8 ≤ (bottom c).toNat+2288 by omega,s.write.1⟩)
  have tab := (initialSizes c s).2
  have a : ((header c).sp+64).toNat=c.rsp.toNat-888+64 := s.localNat (by decide : 64 ≤ 888)
  have b : ((header c).sp+24).toNat=c.rsp.toNat-888+24 := s.localNat (by decide : 24 ≤ 888)
  have end_ := s.bot; have lo := s.low
  have after := init.extend tab (.head _) (by omega) (by omega) s.write.1
  exact after.extend (KeptBytes.store _ _ ((header c).sp+48)) (.head _)
    (show (bottom c).toNat ≤ ((header c).sp+24).toNat by omega)
    (show ((header c).sp+24).toNat+8 ≤ (bottom c).toNat+2288 by omega) s.write.1

theorem initialVocab {c keys L} (d : Vocab c c.mem keys L) (s : Stack c) :
    Vocab c (loopMem c) keys L := by
  apply d.afterStack s s.injective (initialFrame c s)
  intro r hr; rw [List.mem_singleton] at hr; subst r
  exact ⟨Nat.le_refl _,by dsimp only; omega⟩

def siftStores (t : Header) : List Range := [(t.sp+44,4),(t.sp+32,8),(t.sp-8,8)]

theorem siftFrame (t : Header) (u : Tree) (m : KernelData) (pair : Bool) :
    KeptBytes m (siftMem t u m pair) (siftStores t) :=
  ((KeptBytes.store m (t.sp+44) (BitVec.ofNat 32 u.rank)).trans
    (KeptBytes.store _ (t.sp+32) (cell t.base u.root))).trans (KeptBytes.store _ (t.sp-8) (siftPC pair))

theorem siftStoreBounds {c} (s : Stack c) {r} (hr : r ∈ siftStores (header c)) :
    c.rsp.toNat-896 ≤ r.1.toNat ∧ r.1.toNat+r.2 ≤ c.rsp.toNat-840 := by
  have lo := s.low
  have a : ((header c).sp+44).toNat = c.rsp.toNat-888+44 := s.localNat (by decide : 44 ≤ 888)
  have b : ((header c).sp+32).toNat = c.rsp.toNat-888+32 := s.localNat (by decide : 32 ≤ 888)
  have sub : (header c).sp-8 = c.rsp-896 := by change c.rsp-888-8 = _; bv_omega
  have pc : ((header c).sp-8).toNat = c.rsp.toNat-896 := by
    rw [sub]; exact rsp_sub_toNat (by omega : 896 ≤ c.rsp.toNat)
  simp only [siftStores,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> dsimp only <;> omega

end ProvableZdr.Llama2c.Qsort

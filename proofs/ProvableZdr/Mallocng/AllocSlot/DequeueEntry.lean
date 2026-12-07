import ProvableZdr.Mallocng.AllocSlot.DequeueRun
import ProvableZdr.Mallocng.AllocSlot.TryFrame

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call NumDisjoint Range StepsLe KeptBytes AllInjective savedControls)
open ProvableZdr.Llama2c.StackWords

theorem dequeue_saved {E H g c m} (inv : HeapInv E m H) (inj : AllInjective m)
    (hg : g ∈ H.metas) (member : g.addr ∈ H.rings g.sc) (stack : SlotStack c H) (frame : SavedWords c m) :
    SavedWords c (dequeuedStore m g) := by
  have cls := (inv.1.ringClass _ _ member).1
  have lay := inv.1.layout
  have addr (x : Meta) (hx : x ∈ H.metas) : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hx)
  have neighbour (a : BitVec 64) (ha : a ∈ H.rings g.sc) : a ∈ H.metaAddrs ++ H.freeAddrs := by
    obtain ⟨_, x, hx, eq, _⟩ := inv.1.ringClass _ _ ha
    exact eq ▸ addr x hx
  have both := (inv.1.neighbours hg).1 member
  have slotOff (i : Fin 7) (p : BitVec 64) (hp : p ∈ H.metaAddrs ++ H.freeAddrs)
      {w : Range} (sub : Within w (p, metaBytes)) : Apart m (slot c i) 8 w.1 w.2 := by
    obtain ⟨r, hr, _, covered, _⟩ := lay.struct_within hp
    have bound := lay.struct_low hp
    exact inj.apart (frame.rd i).1 (Nat.le_trans sub.2 bound)
      (NumDisjoint.within (Within.trans sub covered) ⟨Nat.le_refl _, Nat.le_refl _⟩ (stack.regions r hr i)).symm
  have pred := neighbour g.prev both.1
  have succ := neighbour g.next both.2
  apply frame.kept (dequeue_kept m g)
  intro i w hw
  rcases List.mem_append.mp hw with links | common
  · by_cases alone : g.next = g.addr
    · simp [alone] at links
    · simp only [ite_eq_right alone, List.mem_cons, List.not_mem_nil, or_false] at links
      rcases links with rfl | rfl
      · exact slotOff i _ pred (struct_sub (lay.struct_low pred) (o := 8) (n := 8) (by decide))
      · exact slotOff i _ succ ⟨Nat.le_refl _, by simp [metaBytes]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at common
    rcases common with rfl | rfl
    · have sub := activeAddr_within cls
      exact inj.apart (frame.rd i).1 ((inv.2.1.ctxRW.1.sub sub.1 sub.2).1)
        (stack.ctxInterior sub (by rw [activeAddr_toNat cls, ctxAddr_toNat]; omega) i).symm
    · exact slotOff i _ (addr g hg) ⟨Nat.le_refl _, by simp [metaBytes]⟩

/-- The registers used by either group allocation at block 131 or reuse at block 4.
The caller's request survives the prologue and the unlink stores. -/
structure DequeuedRegs (c : Call) (sc : Nat) (u : Regs) : Prop where
  request : word u 7 = word c.args 6
  class12 : word u 12 = BitVec.ofNat 64 sc
  class14 : word u 14 = BitVec.ofNat 64 sc
  context : word u 15 = ctxAddr
  stack : word u 4 = c.rsp - 88
  controls : savedControls u = savedControls c.args
  df : u[22] = c.args[22]

/-- A full head is removed by the real prologue and unlink blocks. With another
ring member the next candidate starts at block 4. An empty ring starts the
metadata allocation at block 131, with the original request and the saved frame. -/
theorem exhausted_entry {E H g rest} (c : Call) (s : List (Frame KernelData))
    (inv : HeapInv E c.mem H) (inj : AllInjective c.mem) (hg : g ∈ H.metas)
    (head : H.rings g.sc = g.addr :: rest) (arg : word c.args 7 = BitVec.ofNat 64 g.sc)
    (codeEq : E.code = code) (empty : g.avail = 0) (freed : g.freed = 0) (stack : SlotStack c H) :
    let z := dequeuedStore (saved c) g
    ∃ u, StepsLe image 120 (blk 0 Fn.alloc_slot.b0 c.args c.mem s)
      (if rest.headD 0 = 0 then blk 131 Fn.alloc_slot.b131 u z s else blk 4 Fn.alloc_slot.b4 u z s) ∧
      (rest.headD 0 ≠ 0 → word u 6 = rest.headD 0) ∧ DequeuedRegs c g.sc u ∧
      HeapInv E z (dequeueState H g) ∧ AllInjective z ∧ SavedWords c z := by
  have atHead : g.addr ∈ H.rings g.sc := head ▸ List.mem_cons_self
  have cls := (inv.1.ringClass _ _ atHead).1
  have hp : H.active g.sc = g.addr := by simp [HeapState.active, head]
  have nz := inv.1.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hg))
  obtain ⟨a, first, entered⟩ := b0_step c s g.sc cls arg inv.2.1 inj stack.room stack.depth stack.align stack.ctx
  rw [ite_eq_right (hp ▸ nz)] at first
  have savedMem := stack.savedMem inv.1.layout inv.2.1 inj
  have frame := save_kept c (spills c) c.mem
  have savedInv : HeapInv E (saved c) H := ⟨inv.1, savedMem, inv.2.2.of_kept frame⟩
  have savedInj := AllInjective.of_space frame.space inj
  have facts := MetaFacts.of_fields fun f hf => savedMem.fields f (HeapState.mem_fields_meta hg hf)
  obtain ⟨b, second, ix, ptr, kb⟩ := b1_empty a (saved c) s g (entered.head.trans hp) facts empty
  obtain ⟨d, third, next, kd⟩ := b2_exhausted b (saved c) s g ptr facts freed
  obtain ⟨u, finish, selected, ku, post, inj'⟩ := dequeue_run d s savedInv savedInj hg head codeEq empty freed
    ((kd.word 15).trans (kb.ctx.trans entered.ctx))
    ((kd.word 1).trans (ix.trans entered.index))
    ((kd.word 14).trans (kb.cls.trans entered.class14))
    ((kd.word 2).trans ptr) next
  have keep := kd.trans ku
  have keepReg (i : Nat) (hi : i < Reg.count) (n0 : i ≠ 0) (n1 : i ≠ 1) (n2 : i ≠ 2)
      (n6 : i ≠ 6) (n8 : i ≠ 8) (n9 : i ≠ 9) (n10 : i ≠ 10) (n19 : i ≠ 19) (n23 : i ≠ 23) :
      u[i] = a[i] := (keep i hi n0 n6 n19 n23).trans (kb i hi n0 n1 n2 n6 n8 n9 n10 n19)
  have sameWord (i : Nat) (hi : i < Reg.count) (n0 : i ≠ 0) (n1 : i ≠ 1) (n2 : i ≠ 2)
      (n6 : i ≠ 6) (n8 : i ≠ 8) (n9 : i ≠ 9) (n10 : i ≠ 10) (n19 : i ≠ 19) (n23 : i ≠ 23) :
      word u i hi = word a i hi := congrArg (Value.get 64) (keepReg i hi n0 n1 n2 n6 n8 n9 n10 n19 n23)
  refine ⟨u, ?run, selected, ?regs, post, inj', dequeue_saved savedInv savedInj hg atHead stack
    (SavedWords.prologue c stack.room)⟩
  case run =>
    exact ((((StepsLe.blockAt (n := 30) func_alloc_slot first (by decide)).trans
      (StepsLe.blockAt (n := 8) func_alloc_slot second (by decide))).trans
      (StepsLe.blockAt (n := 16) func_alloc_slot third (by decide))).trans finish).mono (by decide)
  case regs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Eq.trans (by apply sameWord <;> decide) entered.request
    · exact Eq.trans (by apply sameWord <;> decide) entered.class12
    · exact Eq.trans (by apply sameWord <;> decide) entered.class14
    · exact Eq.trans (by apply sameWord <;> decide) entered.ctx
    · exact Eq.trans (by apply sameWord <;> decide) entered.rsp
    · unfold savedControls
      rw [keepReg 53, keepReg 39, entered.kept 53, entered.kept 39] <;> decide
    · exact Eq.trans (by apply keepReg <;> decide) (by apply entered.kept <;> decide)

end ProvableZdr.Mallocng.AllocSlot

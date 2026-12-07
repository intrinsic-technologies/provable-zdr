import ProvableZdr.Mallocng.AllocSlot.Prologue
import ProvableZdr.Mallocng.AllocMeta.PathBrk

/-! The stack slice used by `alloc_slot` at each recursive depth. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs Call NumDisjoint AllInjective)
open ProvableZdr.Llama2c.StackWords

/-- Entry facts about the spill slots and return address of an internal `alloc_slot`
call. The active frame lies outside the allocator's regions, context and static fields. -/
structure SlotStack (c : Call) (H : HeapState) : Prop where
  room : Room 6 c
  depth : 88 ≤ c.rsp.toNat
  align : c.rsp.toNat % 16 = 8
  ctx : ∀ i : Fin 7, i ≠ 0 → NumDisjoint (ctxAddr, ctxSize) (slot c i, 8)
  regions : ∀ r ∈ H.regions, ∀ i : Fin 7, NumDisjoint r.range (slot c i, 8)
  statics : ∀ f ∈ rodataFields ++ globalFields, ∀ i : Fin 7, i ≠ 0 → NumDisjoint f.range (slot c i, 8)

/-- A context field starting at least eight bytes inside the context misses the
return word as well as the six spills. Separation of the first spill suffices for
the return word immediately above it. -/
theorem SlotStack.ctxInterior {c H} (stack : SlotStack c H) {a : BitVec 64} {n : Nat}
    (inside : Within (a,n) (ctxAddr,ctxSize)) (start : ctxAddr.toNat + 8 ≤ a.toNat) (i : Fin 7) :
    NumDisjoint (a,n) (slot c i,8) := by
  by_cases zero : i = 0
  · subst i
    have prev := stack.ctx 1 (by decide)
    have depth := stack.depth
    have p : (slot c (1 : Fin 7)).toNat = c.rsp.toNat - 8 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
    have z : (slot c (0 : Fin 7)).toNat = c.rsp.toNat := by simp [slot]
    obtain ⟨lo, hi⟩ := inside
    simp only [NumDisjoint, p, z] at prev ⊢
    dsimp only at lo hi
    omega
  · exact NumDisjoint.within inside ⟨Nat.le_refl _, Nat.le_refl _⟩ (stack.ctx i zero)

theorem SlotStack.savedMem {c H E} (stack : SlotStack c H) (layout : HeapLayout E H)
    (mem : HeapMem E c.mem H) (inj : AllInjective c.mem) : HeapMem E (saved c) H := by
  refine mem.frame inj (save_kept c (spills c) c.mem) ?_
  intro w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  have pos := spill_positive hp
  refine ⟨(stack.room.read p.1).1, fun f hf => ?_⟩
  rcases fields_withCtx' (H := H) H.ctx (Or.inl rfl) hf with ctx | other
  · exact NumDisjoint.within (ctxField_within ctx) ⟨Nat.le_refl _, Nat.le_refl _⟩ (stack.ctx p.1 pos)
  · exact AM.fields_apart_of layout (fun r hr => stack.regions r hr p.1)
      (fun f hf => stack.statics f hf p.1 pos) other

/-- The first call pushes a return address below `malloc`'s 72-byte frame. Each
recursive call pushes a return address below `alloc_slot`'s 88-byte frame. -/
def entryOffset (depth : Nat) := 80 + 96 * depth

/-- Construct the internal stack facts from a public heap entry. The stack layout
is unchanged across stores, and all four levels leave their return address and saves
inside the caller's 1024-byte scratch. -/
theorem SlotStack.of_heapPre {p : HeapCall} {args m} (pre : HeapPre p args m)
    (codeEq : p.E.code = image.code) (c : Call) (depth : Nat) (levels : depth < 4)
    (sp : c.rsp = p.call.rsp - BitVec.ofNat 64 (entryOffset depth))
    (space : Memory.space c.mem = Memory.space m) : SlotStack c p.H := by
  have room := pre.stack
  have low : 1024 ≤ p.call.rsp.toNat := room.1
  have base : (scratchBase p).toNat = p.call.rsp.toNat - 1024 :=
    ProvableZdr.Llama2c.rsp_sub_toNat low
  have addr : c.rsp.toNat = p.call.rsp.toNat - (80 + 96 * depth) := by
    rw [sp]; apply ProvableZdr.Llama2c.rsp_sub_toNat; unfold entryOffset; omega
  have atSlot (i : Fin 7) : (slot c i).toNat = c.rsp.toNat - 8 * i.val :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by have := i.isLt; omega)
  have inside (i : Fin 7) : Within (slot c i, 8) (scratchBase p, stackScratch) := by
    simp only [Within, base, atSlot]; unfold stackScratch; have := i.isLt; omega
  have read (i : Fin 7) : Readable c.mem (slot c i) 8 := by
    have r := room.2.1.sub (inside i).1 (inside i).2
    exact ⟨r.1, ProvableZdr.Llama2c.Accessible.of_space' space r.2⟩
  have write (i : Fin 7) : Writable code c.mem (slot c i) 8 := by
    have w := room.2.2.sub (inside i).1 (inside i).2
    rw [codeEq] at w
    exact ⟨w.1, ProvableZdr.Llama2c.Accessible.of_space' space w.2.1,
      fun x hx => ProvableZdr.Llama2c.Apart.of_space' space (w.2.2 x hx)⟩
  have scratchOff := pre.scratchApart (scratchBase p, stackScratch) (by simp [scratch])
  have aligned := pre.rspAlign
  refine ⟨⟨read, fun i _ => write i, ?_⟩, by omega, by omega, ?_, ?_, ?_⟩
  · intro i j ne
    apply (AllInjective.of_space space pre.inj).apart (read i).1 (read j).1
    have diff : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    have := i.isLt; have := j.isLt
    simp only [NumDisjoint, atSlot]; omega
  · exact fun i _ => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (inside i) scratchOff.1.symm
  · exact fun r hr i => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (inside i) (scratchOff.2.1 r hr)
  · exact fun f hf i _ => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (inside i) (scratchOff.2.2 f hf)

end ProvableZdr.Mallocng.AllocSlot

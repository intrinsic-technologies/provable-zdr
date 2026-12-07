import ProvableZdr.Mallocng.AllocSlot.ActiveWF
import ProvableZdr.Mallocng.NtfDequeue
import ProvableZdr.Llama2c.Img.Evals173
import ProvableZdr.Llama2c.Img.Evals174

/-! The common group activation: the empty available mask, atomic freed-mask update,
and store of the newly available bits. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

def ActivationKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 8 → i ≠ 9 → i ≠ 10 →
    i ≠ 19 → w[i] = v[i]

private theorem ActivationKeeps.trans {u v w} (a : ActivationKeeps u v) (b : ActivationKeeps v w) :
    ActivationKeeps u w := fun i hi h0 h1 h2 h6 h8 h9 h10 h19 =>
  (b i hi h0 h1 h2 h6 h8 h9 h10 h19).trans (a i hi h0 h1 h2 h6 h8 h9 h10 h19)

private theorem b8_owner (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 8 Fn.alloc_slot.b8 v m s).blockStep image = .next (blk 9 Fn.alloc_slot.b9 w m s) ∧
      word w 6 = word v 10 ∧ ActivationKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b8_eval]
  refine ⟨?_, ?step, ?own, ?keep⟩
  case step => alloc_slot_jump
  case own => exact BitVec.setWidth_eq _
  case keep => alloc_slot_regs

/-- Block 8 takes the chosen group from R10. Block 5 can jump directly to block 9
when the current group's freed mask contains an active slot; its pointer is in RSI. -/
inductive ActivationEntry
  | r10
  | rsi

noncomputable def ActivationEntry.thread (entry : ActivationEntry) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    Thread KernelData :=
  match entry with
  | .r10 => blk 8 Fn.alloc_slot.b8 v m s
  | .rsi => blk 9 Fn.alloc_slot.b9 v m s

def ActivationEntry.owner (entry : ActivationEntry) (v : Regs) : BitVec 64 :=
  match entry with
  | .r10 => word v 10
  | .rsi => word v 6

private theorem ActivationEntry.ready (entry : ActivationEntry) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 4 (entry.thread v m s) (blk 9 Fn.alloc_slot.b9 w m s) ∧
      word w 6 = entry.owner v ∧ ActivationKeeps v w := by
  cases entry with
  | r10 =>
    obtain ⟨w, st, ptr, kept⟩ := b8_owner v m s
    exact ⟨w, StepsLe.blockAt func_alloc_slot st (by decide), ptr, kept⟩
  | rsi => exact ⟨v, (StepsLe.refl _ _).mono (by decide), rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

private theorem b9_empty (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (owner : word v 6 = g.addr) (rd : Readable m (g.addr + 24) 4) (empty : memLoad m (g.addr + 24) 32 = 0) :
    ∃ w, (blk 9 Fn.alloc_slot.b9 v m s).blockStep image = .next (blk 11 Fn.alloc_slot.b11 w m s) ∧
      word w 6 = g.addr ∧ ActivationKeeps v w := by
  change Value.get 64 v[6] = _ at owner
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b9_eval]
  simp only [owner, rd, empty, Ntf.test32_zf, decide_true, ↓reduceIte]
  refine ⟨?_, ?step, ?own, ?keep⟩
  case step => alloc_slot_jump
  case own => exact owner
  case keep => alloc_slot_regs

private theorem b11_masks (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (owner : word v 6 = g.addr) (rd : Readable m (g.addr + 16) 8) (ptr : memLoad m (g.addr + 16) 64 = g.group)
    (rb : Readable m (g.group + 8) 1) (active : memLoad m (g.group + 8) 8 = g.activeByte) :
    ∃ w, (blk 11 Fn.alloc_slot.b11 v m s).blockStep image = .next (blk 12 Fn.alloc_slot.b12 w m s) ∧
      word w 6 = g.addr ∧ word w 8 = (~~~actMask g).setWidth 64 ∧ word w 9 = g.addr + 28 ∧
      word w 10 = (actMask g).setWidth 64 ∧ ActivationKeeps v w := by
  change Value.get 64 v[6] = _ at owner
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b11_eval]
  simp only [owner, rd, ptr, rb, active, Ntf.shiftCount32, ↓reduceIte]
  refine ⟨?_, ?step, ?own, ?inverse, ?addr, ?mask, ?keep⟩
  case step => alloc_slot_jump
  case own => exact owner
  case inverse => exact (BitVec.setWidth_eq _).trans (Ntf.nact_of_byte _)
  case addr => exact BitVec.setWidth_eq _
  case mask => exact (BitVec.setWidth_eq _).trans (Ntf.act_of_byte _)
  case keep => alloc_slot_regs

private theorem b12_exchange (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (owner : word v 6 = g.addr) (inverse : word v 8 = (~~~actMask g).setWidth 64) (addr : word v 9 = g.addr + 28)
    (mask : word v 10 = (actMask g).setWidth 64) (rd : Readable m (g.addr + 28) 4)
    (loaded : memLoad m (g.addr + 28) 32 = g.freed) (wr : Writable image.code m (g.addr + 28) 4)
    (line : InLine (g.addr + 28) 4) :
    ∃ w, (blk 12 Fn.alloc_slot.b12 v m s).blockStep image = .next
      (blk 13 Fn.alloc_slot.b13 w (memStore m (g.addr + 28) (g.freed &&& ~~~actMask g)) s) ∧
      word w 6 = g.addr ∧ word w 2 = g.freed.setWidth 64 ∧
      word w 10 = (actMask g).setWidth 64 ∧ ActivationKeeps v w := by
  change Value.get 64 v[6] = _ at owner
  change Value.get 64 v[8] = _ at inverse
  change Value.get 64 v[9] = _ at addr
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b12_eval]
  simp only [owner, inverse, addr, rd, loaded, wr, line, and_self, ↓reduceIte, beq_self_eq_true,
    setWidth_32, cmpSpec_ZF, Bool.not_true, Bool.false_eq_true]
  refine ⟨?_, ?step, ?own, ?freed, ?active, ?keep⟩
  case step => alloc_slot_jump
  case own => exact owner
  case freed => exact BitVec.setWidth_eq _
  case active => exact mask
  case keep => alloc_slot_regs

private theorem b13_active (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (owner : word v 6 = g.addr) (freed : word v 2 = g.freed.setWidth 64)
    (mask : word v 10 = (actMask g).setWidth 64) (ok : g.freed &&& actMask g ≠ 0)
    (wr : Writable image.code m (g.addr + 24) 4) :
    ∃ w, (blk 13 Fn.alloc_slot.b13 v m s).blockStep image = .next
      (blk 29 Fn.alloc_slot.b29 w (memStore m (g.addr + 24) (g.freed &&& actMask g)) s) ∧
      word w 6 = g.addr ∧ word w 0 = (g.freed &&& actMask g).setWidth 64 ∧ ActivationKeeps v w := by
  change Value.get 64 v[6] = _ at owner
  change Value.get 64 v[2] = _ at freed
  change Value.get 64 v[10] = _ at mask
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b13_eval]
  have flag : (andFlags (g.freed &&& actMask g)).ZF.getD false = false := by
    change (g.freed &&& actMask g == 0) = false
    exact beq_eq_false_iff_ne.mpr ok
  simp only [owner, freed, mask, wr, setWidth_32, BitVec.and_comm (actMask g) g.freed,
    flag, Bool.not_false, ↓reduceIte]
  refine ⟨?_, ?step, ?own, ?bits, ?keep⟩
  case step => alloc_slot_jump
  case own => exact owner
  case bits => exact BitVec.setWidth_eq _
  case keep => alloc_slot_regs

def activationMem (m : KernelData) (g : Meta) : KernelData :=
  memStore (memStore m (g.addr + 28) (g.freed &&& ~~~actMask g)) (g.addr + 24) (g.freed &&& actMask g)

/-- The common mask-activation path excludes both assertion traps and the CAS retry.
The freed-mask exchange and the available-mask store realise mallocng's abstract activation. -/
theorem activation_run {E H g} (entry : ActivationEntry) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (layout : HeapLayout E H) (mem : HeapMem E m H) (inj : ProvableZdr.Llama2c.AllInjective m) (hg : g ∈ H.metas)
    (codeEq : E.code = code) (owner : entry.owner v = g.addr) (empty : g.avail = 0)
    (ok : g.freed &&& actMask g ≠ 0) :
    ∃ w, StepsLe image 100 (entry.thread v m s) (blk 29 Fn.alloc_slot.b29 w (activationMem m g) s) ∧
      HeapMem E (activationMem m g) (H.updMetas (activateMeta g.addr)) ∧ word w 6 = g.addr ∧
      word w 0 = (g.freed &&& actMask g).setWidth 64 ∧ ActivationKeeps v w := by
  have fields : MetaFacts m g := MetaFacts.of_fields fun f hf => mem.fields f (HeapState.mem_fields_meta hg hf)
  obtain ⟨rw, loadByte⟩ := group_byte mem hg
  obtain ⟨freedWritable, line⟩ := Ntf.freed_ok layout mem hg
  rw [codeEq] at freedWritable
  have member : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hg)
  have struct := (HeapInv.struct_writable layout mem member).2
  have limit := layout.struct_low member
  have addr : (g.addr + 24).toNat = g.addr.toNat + 24 := toNat_add_small (c := 24)
    (by unfold metaBytes Memory.userLimit at limit; omega)
  have wr : Writable E.code m (g.addr + 24) 4 := struct.sub (by omega) (by unfold metaBytes; omega)
  rw [codeEq] at wr
  obtain ⟨a, step8, ga, k8⟩ := entry.ready v m s
  obtain ⟨b, step9, gb, k9⟩ := b9_empty a m s g (ga.trans owner) fields.avail.1 (fields.avail.2.trans empty)
  obtain ⟨c, step11, gc, inverse, atFreed, mask, k11⟩ := b11_masks b m s g gb fields.group.1 fields.group.2 rw loadByte
  obtain ⟨d, step12, gd, fd, md, k12⟩ := b12_exchange c m s g gc inverse atFreed mask
    fields.freed.1 fields.freed.2 freedWritable line
  obtain ⟨w, step13, gw, result, k13⟩ := b13_active d _ s g gd fd md ok (Writable.memStore wr _ _)
  exact ⟨w, ((((step8.trans
    (StepsLe.blockAt (n := 10) func_alloc_slot step9 (by decide))).trans
    (StepsLe.blockAt (n := 24) func_alloc_slot step11 (by decide))).trans
    (StepsLe.blockAt (n := 30) func_alloc_slot step12 (by decide))).trans
    (StepsLe.blockAt (n := 24) func_alloc_slot step13 (by decide))).mono (by decide),
    HeapMem.activate layout mem inj hg, gw, result, (((k8.trans k9).trans k11).trans k12).trans k13⟩

end ProvableZdr.Mallocng.AllocSlot

import ProvableZdr.Mallocng.AllocSlot.Available
import ProvableZdr.Mallocng.AllocSlot.AvailableWF
import ProvableZdr.Mallocng.AllocSlot.Tables
import ProvableZdr.Mallocng.AllocMeta.Frame

/-! Selecting and removing the first available slot, shared by the entry fast path
and by paths which have just activated the current head. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word KeptBytes AllInjective)

def remainingAvail (g : Meta) : BitVec 32 := g.avail - BitVec.twoPow 32 g.avail.ctz.toNat

/-- The low available bit is removed and the de Bruijn lookup returns its index.
The concrete update realises the same mask in the heap invariant. -/
theorem select_run {E H g} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (inv : HeapInv E m H) (inj : AllInjective m) (hg : g ∈ H.metas) (codeEq : E.code = code)
    (ptr : word v 2 = g.addr) (bits : (word v 0).setWidth 32 = g.avail) (nz : g.avail ≠ 0) :
    let mask := remainingAvail g
    let z := memStore m (g.addr + 24) mask
    ∃ w, StepsLe image 32 (blk 31 Fn.alloc_slot.b31 v m s) (blk 33 Fn.alloc_slot.b33 w z s) ∧
      HeapInv E z (H.updMetas (setAvail g.addr mask)) ∧ word w 0 = BitVec.ofNat 64 g.avail.ctz.toNat ∧
      ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 19 → w[i] = v[i] := by
  let mask := remainingAvail g
  let idx := g.avail.ctz.toNat
  have layout := inv.1.layout
  have member : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hg)
  have within : Within (g.addr + 24, 4) (g.addr, metaBytes) := struct_sub (layout.struct_low member) (by decide)
  have wr := (HeapInv.struct_writable layout inv.2.1 member).2.sub within.1 within.2
  rw [codeEq] at wr
  obtain ⟨u, step31, bit, k31⟩ := b31_avail v m s g.avail bits nz (ptr ▸ wr)
  rw [ptr] at step31
  have mem' := setAvail_mem layout inv.2.1 inj hg mask
  have hi : idx < 32 := BitVec.ctz_lt_iff_ne_zero.mpr nz
  obtain ⟨rd, val⟩ := debruijn_load mem' (slotHash idx).toNat (slotHash_lookup idx hi).1
  simp only [BitVec.ofNat_toNat] at rd val
  obtain ⟨w, step32, index, k32⟩ := b32_index u _ s idx hi (by rw [bit]; exact setWidth_32 _) rd val
  have subset : mask &&& g.avail = mask := by
    unfold mask remainingAvail
    rw [clearLow_eq _ nz, BitVec.and_assoc, BitVec.and_comm _ g.avail, ← BitVec.and_assoc, BitVec.and_self]
  have data := inv.2.2.of_kept (KeptBytes.store m (g.addr + 24) mask)
  exact ⟨w, (StepsLe.blockAt (n := 20) func_alloc_slot step31 (by decide)).trans
    (StepsLe.blockAt (n := 12) func_alloc_slot step32 (by decide)),
    ⟨setAvail_wf inv.1 hg mask subset, mem', data.congr rfl rfl rfl rfl⟩, index,
    fun i hi h0 h1 h2 h19 => (k32 i hi h0 h2).trans (k31 i hi h0 h1 h19)⟩

end ProvableZdr.Mallocng.AllocSlot

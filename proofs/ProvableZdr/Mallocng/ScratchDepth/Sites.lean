import ProvableZdr.Mallocng.AllocSlot.GroupSize
import ProvableZdr.Mallocng.AllocMeta.Spec

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint Range rsp_sub_toNat)
open AllocSlot

/-- Every class has at least one alloc_slot frame remaining, including a mapped leaf. -/
theorem frameBound_pos (sc : Nat) : 0 < frameBound sc := by
  unfold frameBound
  split <;> first | decide | split <;> first | decide | split <;> decide

/-- A free of a FILE allocated in a fresh class-21 group cannot recurse into a
parent slot. Even the smallest group selected by the allocator exceeds half a page. -/
theorem file_group_must_map (usage : Nat) :
    2048 < 16 * (sizeClass 21 * groupCount 21 usage) + 16 := by
  rw [groupCount_cap]
  have cap : min usage 128 < 129 := by omega
  exact (by decide +kernel : ∀ i, i < 129 →
    2048 < 16 * (sizeClass 21 * groupCount 21 i) + 16) _ cap

/-- The last slot frame enters alloc_meta at 80 + 3 × 96 + 96 below malloc.
The metadata contract includes its own syscall-wrapper scratch in amDepth. -/
theorem malloc_meta_scratch_le {depth sc : Nat} (levels : depth + frameBound sc ≤ 4) :
    80 + 96 * depth + 96 + amDepth ≤ 720 := by
  have := frameBound_pos sc
  unfold amDepth
  omega

/-- Numeric containment of a callee's actual stack region in a caller window.
The upper bound includes the caller's RSP exclusively. -/
theorem stack_within {c d : HeapCall} {offset window depth : Nat}
    (sp : d.call.rsp = c.call.rsp - BitVec.ofNat 64 offset)
    (room : window ≤ c.call.rsp.toNat) (fits : offset + depth ≤ window) :
    Within (scratchBase d depth, depth) (scratchBase c window, window) := by
  have bottom : scratchBase d depth = c.call.rsp - BitVec.ofNat 64 (offset + depth) := by
    simp only [scratchBase,sp,BitVec.sub_sub,BitVec.ofNat_add]
  have hi := rsp_sub_toNat (a := c.call.rsp) (k := offset + depth) (by omega)
  have lo := rsp_sub_toNat (a := c.call.rsp) (k := window) room
  change (scratchBase c window).toNat ≤ (scratchBase d depth).toNat ∧ _
  rw [bottom]
  change (scratchBase c window).toNat ≤ _ ∧
    (c.call.rsp - BitVec.ofNat 64 (offset + depth)).toNat + depth ≤ (scratchBase c window).toNat + window
  simp only [scratchBase,hi,lo]
  omega

/-- A byte B - sentinel lies strictly below the callee's window. The room
condition excludes bit-vector wraparound at both the sentinel and the window. -/
theorem sentinel_below {B : BitVec 64} {c : HeapCall} {offset depth sentinel : Nat}
    (rsp : c.call.rsp = B - BitVec.ofNat 64 offset)
    (room : sentinel ≤ B.toNat) (gap : offset + depth < sentinel) :
    (B - BitVec.ofNat 64 sentinel).toNat < (scratchBase c depth).toNat := by
  have bottom : scratchBase c depth = B - BitVec.ofNat 64 (offset + depth) := by
    simp only [scratchBase,rsp,BitVec.sub_sub,BitVec.ofNat_add]
  rw [bottom,rsp_sub_toNat room,rsp_sub_toNat (show offset + depth ≤ B.toNat by omega)]
  omega

/-- A malloc entering B - 216 (checkpoint fopen) or B - 264 (weights) can use
the complete 720-byte window while both final prompt-buffer bytes stay below it. -/
theorem malloc_site_sentinels {B : BitVec 64} {c : HeapCall} {offset : Nat}
    (site : offset = 216 ∨ offset = 264) (rsp : c.call.rsp = B - BitVec.ofNat 64 offset)
    (room : 1729 ≤ B.toNat) :
    (B - 1729).toNat < (scratchBase c 720).toNat ∧
    (B - 1217).toNat < (scratchBase c 720).toNat :=
  ⟨sentinel_below (sentinel := 1729) rsp room (by omega),
   sentinel_below (sentinel := 1217) rsp (by omega) (by omega)⟩

/-- The analogous two fclose calls enter free at B - 152 and B - 120. -/
theorem free_site_sentinels {B : BitVec 64} {c : HeapCall} {offset : Nat}
    (site : offset = 152 ∨ offset = 120) (rsp : c.call.rsp = B - BitVec.ofNat 64 offset)
    (room : 1729 ≤ B.toNat) :
    (B - 1729).toNat < (scratchBase c 112).toNat ∧
    (B - 1217).toNat < (scratchBase c 112).toNat :=
  ⟨sentinel_below (sentinel := 1729) rsp room (by omega),
   sentinel_below (sentinel := 1217) rsp (by omega) (by omega)⟩

/-- An accepted metadata return preserves every off-heap byte below the outer
window, apart from the two named non-stack objects in its native contract. -/
theorem malloc_meta_byte {c d : HeapCall} {offset : Nat} {o H} (post : AmPost d o H)
    (sp : d.call.rsp = c.call.rsp - BitVec.ofNat 64 offset)
    (room : 720 ≤ c.call.rsp.toNat) (fits : offset + amDepth ≤ 720)
    (x : BitVec 64) (low : x.toNat < Memory.userLimit) (off : OffHeap d.H H x.toNat)
    (outside : OutsideAll [(ctxAddr,ctxSize),(errnoAddr d.tp,4)] x.toNat)
    (below : x.toNat < (scratchBase c 720).toNat) :
    memByte o.store x = memByte d.call.mem x := by
  have incl := (stack_within sp room fits).1
  apply post.frame.bytes x low off
  intro w hw
  rcases List.mem_cons.mp hw with rfl | tail
  · exact outside _ (by simp)
  rcases List.mem_cons.mp tail with rfl | tail
  · exact outside _ (by simp)
  obtain rfl := List.mem_singleton.mp tail
  change ¬ ((scratchBase d amDepth).toNat ≤ x.toNat ∧ _)
  intro h
  exact (Nat.not_le_of_gt below) (Nat.le_trans incl h.1)

end ProvableZdr.Mallocng.ScratchDepth

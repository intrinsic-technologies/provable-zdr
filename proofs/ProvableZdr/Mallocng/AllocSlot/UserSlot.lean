import ProvableZdr.Mallocng.GroupGeometry
import ProvableZdr.Mallocng.AllocSlot.GroupSize

/-! The user slot produced by enframe and the reserve encoded by set_size. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs LinuxUser

def userSlot (g : Meta) (i offset n : Nat) : Slot :=
  let p := g.storage + BitVec.ofNat 64 (16 * offset)
  let reserved := (HeapState.slotEnd g i).toNat - p.toNat - n
  ⟨g.addr, i, p, BitVec.ofNat 8 (i + 32 * min reserved 5), offset, .user n⟩

private theorem userSlot_geom {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas)
    {i units shift n : Nat} (idx : i ≤ g.lastIdx) (avail : g.avail.getLsbD i = false)
    (freed : g.freed.getLsbD i = false) (stride : g.stride = 16 * units)
    (fits : 16 * shift + n + 4 ≤ g.stride) (offset : units * i + shift < 65536)
    (classRange : g.sc < 48 → sizeClass g.sc * i ≤ units * i + shift ∧
      units * i + shift < sizeClass g.sc * (i + 1))
    (small : g.stride < 2^32 ∨ (g.lastIdx = 0 ∧ g.maplen = (n + 20 + 4095) / 4096)) :
    SlotGeom g (userSlot g i (units * i + shift) n) := by
  let off := units * i + shift
  let s := userSlot g i off n
  have pos : shift < units := by omega
  have atOffset : 16 * off = g.stride * i + 16 * shift := by
    simp only [off, Nat.mul_add, stride, Nat.mul_assoc]
  have room := wf.extentLow hg
  have upper : g.stride * (i + 1) ≤ g.stride * (g.lastIdx + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ idx)
  have slotRoom : g.group.toNat + 16 + g.stride * i + g.stride ≤ Memory.userLimit := by
    rw [Nat.mul_succ g.stride i] at upper
    omega
  have start := wf.slotStartNat hg (Nat.le_trans idx (Nat.le_succ _))
  have base : g.storage.toNat = g.group.toNat + 16 := by
    unfold Meta.storage; apply toNat_add_small (c := 16); unfold Memory.userLimit at slotRoom; omega
  have ptr : s.ptr.toNat = g.group.toNat + 16 + 16 * off := by
    change (g.storage + BitVec.ofNat 64 (16 * off)).toNat = _
    rw [toNat_add_small (by rw [base, atOffset]; unfold Memory.userLimit at slotRoom; omega), base]
  have endPtr : (HeapState.slotEnd g i).toNat = (g.slotStart i).toNat + (g.stride - 4) := by
    unfold HeapState.slotEnd
    exact toNat_add_small (by rw [start]; unfold Memory.userLimit at slotRoom; omega)
  let r := HeapState.reservedOf g s n
  have hdr : s.hdr.toNat = i + 32 * min r 5 := by
    have last : g.lastIdx < 32 := (wf.metaOk g hg).1
    change (i + 32 * min r 5) % 256 = _
    exact Nat.mod_eq_of_lt (by omega)
  have last : g.lastIdx < 32 := (wf.metaOk g hg).1
  change SlotGeom g s
  refine ⟨idx, avail, freed, ?_, rfl, offset, ?_, classRange, ?_, ?_, ?_, ?_⟩
  · change s.hdr.toNat % 32 = i
    rw [hdr]; omega
  · change g.stride * i ≤ 16 * off ∧ 16 * off + 4 ≤ g.stride * (i + 1) - 4
    rw [atOffset, Nat.mul_succ]; omega
  · intro mapped
    obtain ⟨_, _, capacity⟩ := (wf.groupOk g hg).2.1 mapped
    change off < g.maplen * 256
    rw [Nat.mul_succ g.stride i] at upper
    omega
  · intro request live
    change Occupant.user n = .user request at live
    cases live
    change 16 * off + n + 4 ≤ g.stride * (i + 1) ∧ s.hdr.toNat / 32 = min r 5
    rw [atOffset, Nat.mul_succ, hdr]; omega
  · intro request live
    change Occupant.user n = .user request at live
    cases live
    rcases small with bounded | ⟨one, pages⟩
    · unfold HeapState.reservedOf
      change (HeapState.slotEnd g i).toNat - s.ptr.toNat - n < _
      rw [endPtr, start, ptr, atOffset]; omega
    · have zero : s.idx = 0 := by change i = 0; omega
      have bound := HeapState.reservedOf_lt_page (g := g) (s := s) one zero pages (by rw [ptr, base]; omega)
      omega
  · intro owner impossible; cases impossible

/-- A user slot in a class-stride group. The group count bounds the two-byte
offset. Its reserved tail fits the dword even for an empty request. -/
theorem class_user_slot {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas)
    {i shift n : Nat} (cls : g.sc < 48) (idx : i ≤ g.lastIdx)
    (avail : g.avail.getLsbD i = false) (freed : g.freed.getLsbD i = false)
    (stride : g.stride = 16 * sizeClass g.sc) (units : sizeClass g.sc * (g.lastIdx + 1) ≤ 65536)
    (fits : 16 * shift + n + 4 ≤ g.stride) :
    SlotGeom g (userSlot g i (sizeClass g.sc * i + shift) n) := by
  have unitBound : ∀ sc, sc < 48 → sizeClass sc ≤ 8191 := by decide
  have bounded := unitBound g.sc cls
  have upper : sizeClass g.sc * (i + 1) ≤ sizeClass g.sc * (g.lastIdx + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ idx)
  rw [Nat.mul_succ (sizeClass g.sc) i] at upper
  apply userSlot_geom wf hg idx avail freed stride fits
  · omega
  · intro _; rw [Nat.mul_succ]; omega
  · left; omega

/-- A dedicated class-63 mapping rounded from the user request. Its cycling
offset fits a byte and its reserved tail is strictly smaller than one page. -/
theorem dedicated_user_slot {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas) {shift n : Nat}
    (cls : g.sc = 63) (one : g.lastIdx = 0) (pages : g.maplen = (n + 20 + 4095) / 4096)
    (avail : g.avail.getLsbD 0 = false) (freed : g.freed.getLsbD 0 = false)
    (byte : shift < 256) (fits : 16 * shift + n + 4 ≤ g.stride) :
    SlotGeom g (userSlot g 0 shift n) := by
  have positive : g.maplen ≠ 0 := by omega
  have stride : g.stride = 16 * (g.maplen * 256 - 1) := by
    rw [Meta.stride, ite_eq_left ⟨one, positive⟩]; omega
  simpa only [Nat.mul_zero, Nat.zero_add] using
    (userSlot_geom wf hg (i := 0) (shift := shift) (Nat.zero_le _) avail freed stride fits
      (by simp; omega) (fun h => by omega) (.inr ⟨one, pages⟩))

/-- A singleton in a regular class uses the entire mapped stride. Its offset
also passes the nominal class check. For classes below 28 the group fits one
page and the request is large enough to bound the offset by the remaining slack. -/
theorem mapped_singleton_user_slot {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas)
    {shift n : Nat} (one : g.lastIdx = 0) (mapped : 0 < g.maplen)
    (pages : g.maplen ≤ 256) (avail : g.avail.getLsbD 0 = false)
    (freed : g.freed.getLsbD 0 = false) (byte : shift < 256)
    (classBounds : 256 ≤ sizeClass g.sc ∨
      (g.maplen = 1 ∧ 128 ≤ sizeClass g.sc ∧ 2029 ≤ n))
    (fits : 16 * shift + n + 4 ≤ g.stride) : SlotGeom g (userSlot g 0 shift n) := by
  have stride : g.stride = 16 * (g.maplen * 256 - 1) := by
    rw [Meta.stride, ite_eq_left ⟨one, by omega⟩]; omega
  have classOff : shift < sizeClass g.sc := by
    rcases classBounds with large | ⟨page, units, request⟩
    · omega
    · rw [stride, page] at fits
      omega
  simpa only [Nat.mul_zero, Nat.zero_add] using
    (userSlot_geom wf hg (i := 0) (shift := shift) (Nat.zero_le _) avail freed stride fits
      (by simp; omega) (fun _ => by simp; omega) (.inl (by rw [stride]; omega)))


end ProvableZdr.Mallocng.AllocSlot

import ProvableZdr.Llama2c.Calls.Room
import ProvableZdr.Llama2c.Musl.Stdio.FdopenLayout

/-!
# The image data `__fdopen` must keep, for an empty FILE list

libc's static FILEs, their buffers and the global cells (`Refill.globalWords`) all lie in the data
range `[0x416fc0, 0x418008)` (`dataBase`, `dataLen`). `FopenData a below above`: that range is
foreign to the heap, below the caller's stack window, numerically apart from `errno`, and libc's
`FileHeap.staticRanges` are in the keep list.

`FopenCaller.retained` gives `Fdopen.Retained` for every data range away from the list head, and
`FopenCaller.objects` the whole `Fdopen.Persistent .empty` at `fopen`'s `__fdopen`.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng

abbrev dataBase : Nat := 0x416fc0
abbrev dataLen : Nat := 0x1048

structure FopenData (a : Fopen.Context) (below above : Nat) : Prop where
  foreign : FileHeap.Foreign a.E (BitVec.ofNat 64 dataBase) dataLen
  stackHigh : dataBase + dataLen ≤ a.caller.rsp.toNat - below
  errnoData : (errnoAddr a.tp).toNat + 4 ≤ dataBase ∨ dataBase + dataLen ≤ (errnoAddr a.tp).toNat
  keepStatic : ∀ x ∈ FileHeap.staticRanges, x ∈ a.keep

/-- A range inside the data range is foreign. -/
theorem dataForeign {E : HeapEnv} (f : FileHeap.Foreign E (BitVec.ofNat 64 dataBase) dataLen) {p : BitVec 64} {n : Nat}
    (lo : dataBase ≤ p.toNat) (hi : p.toNat + n ≤ dataBase + dataLen) : FileHeap.Foreign E p n := by
  obtain ⟨x, hx, l, u⟩ := f
  exact ⟨x, hx, by simp only [BitVec.toNat_ofNat] at l; omega, by simp only [BitVec.toNat_ofNat] at u; omega⟩

theorem globalWords_in : ∀ x ∈ Refill.globalWords,
    dataBase ≤ x.1.toNat ∧ x.1.toNat + x.2 / 8 ≤ dataBase + dataLen := by decide +kernel

theorem globalWords_head : ∀ x ∈ Refill.globalWords, x.1 ≠ ListAdd.head →
    x.1.toNat + x.2 / 8 ≤ 0x4177c0 ∨ 0x4177c8 ≤ x.1.toNat := by decide +kernel

theorem staticObjects_in : ∀ x ∈ Fclose.staticObjects,
    dataBase ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ dataBase + dataLen := by decide +kernel

theorem statics_in : ∀ x ∈ Fclose.statics,
    dataBase ≤ x.1.toNat ∧ x.1.toNat + Musl.Stdio.fileBytes ≤ 0x4177c0 ∧
    dataBase ≤ (x.2.buffer x.1).toNat ∧ (x.2.buffer x.1).toNat + x.2.capacity ≤ dataBase + dataLen := by
  decide +kernel

variable {a : Fopen.Context} {below above : Nat}

namespace FopenCaller

/-- A data range is apart from `__fdopen`'s spill slots inside `fopen`. -/
theorem spillApart (h : FopenCaller a below above) (d : FopenData a below above)
    {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token)
    {ptr : BitVec 64} {len : Nat} (hi : ptr.toNat + len ≤ dataBase + dataLen) :
    ∀ w ∈ Fdopen.prefixRanges inner, Apart inner.mem ptr len w.1 w.2 := by
  have W := h.window
  have deep := h.deep
  have top := h.top
  have low := W.low
  have high := W.high
  have sh := d.stackHigh
  unfold dataBase dataLen at *
  have isp : inner.rsp = a.caller.rsp - BitVec.ofNat 64 48 := child.sp
  have pLim : ptr.toNat + len ≤ Memory.userLimit := by omega
  intro w hw
  have g := fdopenAgree W (by omega) top cur r saved child
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hw
  have := y.1.isLt
  have e : slot inner y.1 = a.caller.rsp - BitVec.ofNat 64 (48 + 8 * y.1.val) := by
    rw [Window.slot_eq inner isp, BitVec.sub_sub, ← BitVec.ofNat_add]
  show Apart inner.mem ptr len (slot inner y.1) 8
  have n : (a.caller.rsp - BitVec.ofNat 64 (48 + 8 * y.1.val)).toNat = a.caller.rsp.toNat - (48 + 8 * y.1.val) :=
    W.at_ (by omega)
  rw [e]; exact numApart (g.window W).injective pLim (by rw [n]; omega) (by rw [n]; omega)

/-- **`Fdopen.Retained`** for a data range away from the list head. -/
theorem retained (h : FopenCaller a below above) (d : FopenData a below above) (old : a.old = 0)
    {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token)
    {ptr : BitVec 64} {len : Nat} (lo : dataBase ≤ ptr.toNat) (hi : ptr.toNat + len ≤ dataBase + dataLen)
    (away : ptr.toNat + len ≤ 0x4177c0 ∨ 0x4177c8 ≤ ptr.toNat) :
    Fdopen.Retained (a.wrap inner) ptr len := by
  have W := h.window
  have deep := h.deep
  have top := h.top
  have low := W.low
  have high := W.high
  have sh := d.stackHigh
  unfold dataBase dataLen at *
  have isp : inner.rsp = a.caller.rsp - BitVec.ofNat 64 48 := child.sp
  have sub (k : Nat) (hk : k ≤ below) : (a.caller.rsp - BitVec.ofNat 64 k).toNat = a.caller.rsp.toNat - k := W.at_ hk
  have pLim : ptr.toNat + len ≤ Memory.userLimit := by omega
  refine ⟨spillApart h d cur r saved child hi, fun v' mm H o alloc fin w hw => ?_⟩
  have post := alloc.heap
  have own : (word o.values 0, allocationBytes) ∈ H.allocs := by rw [fin.allocs]; exact List.mem_cons_self
  have pLow : (word o.values 0).toNat + 1264 ≤ Memory.userLimit := (FileHeap.allocationAccess post.inv own).1.1
  have pd := alloc_foreign post.inv own d.foreign
  unfold NumDisjoint at pd; simp only [BitVec.toNat_ofNat] at pd
  have ab : allocationBytes = 1264 := rfl
  rw [ab] at pd
  have dl : dataBase % 2 ^ 64 = dataBase := rfl
  rw [dl] at pd
  unfold dataBase dataLen at pd
  have inj := post.inj
  have bsp : word mm.values 4 = a.caller.rsp - BitVec.ofNat 64 88 := by
    rw [post.returns.2.1]; change word v' 4 + 8 = _
    rw [alloc.live.stack, Window.slot_eq inner isp]
    show a.caller.rsp - BitVec.ofNat 64 48 - BitVec.ofNat 64 48 + 8 = a.caller.rsp - BitVec.ofNat 64 88; bv_omega
  rcases hw with (rfl | ⟨i, rfl⟩) | ins
  · show Apart mm.store ptr len (word o.values 0) 232
    exact numApart inj pLim (by omega) (by omega)
  · have := i.isLt
    have e : slot (⟨mm.values, mm.store⟩ : Call) i = a.caller.rsp - BitVec.ofNat 64 (88 + 8 * i.val) := by
      rw [Window.slot_eq (⟨mm.values, mm.store⟩ : Call) bsp i, BitVec.sub_sub, ← BitVec.ofNat_add]
    show Apart mm.store ptr len (slot (⟨mm.values, mm.store⟩ : Call) i) 8
    have n := sub (88 + 8 * i.val) (by omega)
    rw [e]; exact numApart inj pLim (by rw [n]; omega) (by rw [n]; omega)
  · have cs : Fdopen.childSlot inner = a.caller.rsp - BitVec.ofNat 64 96 := by
      show slot inner (6 : Fdopen.Slot) = _
      rw [Window.slot_eq inner isp, BitVec.sub_sub, ← BitVec.ofNat_add]; rfl
    simp only [Fdopen.insertRanges, old, ↓reduceIte, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ins
    have stackCell {k : Nat} (hk : 96 ≤ k ∧ k ≤ 128) {x : BitVec 64} (hx : x = a.caller.rsp - BitVec.ofNat 64 k) :
        Apart mm.store ptr len x 8 := by
      have n := sub k (by omega)
      rw [hx]; exact numApart inj pLim (by rw [n]; omega) (by rw [n]; omega)
    rcases ins with rfl | rfl | rfl | rfl | rfl | rfl
    · exact stackCell (k := 96) (by omega) cs
    · exact stackCell (k := 104) (by omega) (by rw [cs]; bv_omega)
    · exact stackCell (k := 112) (by omega) (by rw [cs]; bv_omega)
    · exact stackCell (k := 128) (by omega) (by rw [cs]; bv_omega)
    · show Apart mm.store ptr len ListAdd.head 8
      have nh : ListAdd.head.toNat = 0x4177c0 := rfl
      exact numApart inj pLim (by rw [nh]; omega) (by rw [nh]; omega)
    · have n : (word o.values 0 + 112).toNat = (word o.values 0).toNat + 112 :=
        toNat_add_ofNat (n := 1264) pLow (by decide)
      exact numApart inj pLim (by rw [n]; omega) (by rw [n]; omega)

/-- **`Fdopen.Persistent`** for an empty FILE list at `fopen`'s `__fdopen`. -/
theorem objects (h : FopenCaller a below above) (s : FopenStatics a below above) (d : FopenData a below above)
    (old : a.old = 0) {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    Fdopen.Persistent (Fdopen.Before.empty (a := a.wrap inner) old) := by
  have ret := fun {ptr : BitVec 64} {len : Nat} => retained (ptr := ptr) (len := len) h d old cur r saved child
  have sk (x : Range) (hx : x ∈ FileHeap.staticRanges) : x ∈ a.keep := d.keepStatic x hx
  refine ⟨s.instructions, fun x hx => ?_, fun p k hk => ?_, fun p k hk => ?_, fun p k hk off bits hob => ?_,
    fun p bits hp => ?_, fun p bits hp ne => ?_, fun f hf => absurd hf List.not_mem_nil,
    fun f hf => absurd hf List.not_mem_nil, fun w hw => ?_, fun f hf => absurd hf List.not_mem_nil⟩
  · obtain ⟨l, u⟩ := staticObjects_in x hx; exact dataForeign d.foreign l u
  · obtain ⟨-, -, l, u⟩ := statics_in (p, k) hk; exact dataForeign d.foreign l u
  · apply sk
    simp only [Fclose.statics, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [FileHeap.staticRanges]
  · obtain ⟨l, hd, -, -⟩ := statics_in (p, k) hk
    dsimp only at l hd
    obtain ⟨nz, fit⟩ := repWordsFit _ hob
    dsimp only at nz fit
    unfold Musl.Stdio.fileBytes dataBase at *
    have uL : 0x4177c0 ≤ Memory.userLimit := by decide
    have n : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
      toNat_add_ofNat (n := 232) (by omega) (by omega)
    exact ret (by rw [n]; omega) (by rw [n]; unfold dataLen; omega) (by rw [n]; omega)
  · obtain ⟨l, u⟩ := globalWords_in (p, bits) hp
    refine ⟨dataForeign d.foreign l u, ?_⟩
    obtain ⟨base, size, off, mem, eq, fit⟩ := FileHeap.staticWordsCovered hp
    exact ⟨base, size, off, sk _ mem, eq, fit⟩
  · obtain ⟨l, u⟩ := globalWords_in (p, bits) hp
    exact ret l u (globalWords_head (p, bits) hp ne)
  · -- `failedHead`: the list head against `__fdopen`'s spills
    exact spillApart h d cur r saved child (ptr := ListAdd.head) (len := 8) (by decide) w hw

end FopenCaller

end ProvableZdr.Llama2c.Calls

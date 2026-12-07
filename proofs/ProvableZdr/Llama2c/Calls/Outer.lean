import ProvableZdr.Llama2c.Calls.Retained
import ProvableZdr.Llama2c.Musl.Stdio.FopenInvLayout

/-!
# `fopen`'s outer words and its `Persistent` record, for an empty FILE list

- `cellToNat`: the numeric address of each valid list cell (`cellNat`) at `fopen`'s `__fdopen`.
- `FopenCaller.outerWords`: `Fopen.OuterWords` (the five saved `fopen` words survive `__fdopen`'s
  stores, the allocation and the list insertion).
- `stackApartData`: stack writes above the data range keep the global cells and libc's static
  FILEs (`StackApart m [] ws`).
- `FopenCaller.persistent`: `Fopen.Persistent (.empty old)`.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng

/-- The numeric address of a valid list cell, from `__fdopen`'s child slot. -/
theorem cellToNat {inner : Call} {R p : BitVec 64} (cs : Fdopen.childSlot inner = R - BitVec.ofNat 64 96)
    (hR : 128 ≤ R.toNat) (pLow : p.toNat + 1264 ≤ Memory.userLimit) (i : ListAdd.Cell) (vi : i.Valid 0) :
    (Fdopen.cellAddr inner p 0 i).toNat = cellNat R.toNat p.toNat i := by
  have sub (k : Nat) (hk : k ≤ 128) : (R - BitVec.ofNat 64 k).toNat = R.toNat - k := rsp_sub_toNat (by omega)
  cases i
  · show (Fdopen.childSlot inner).toNat = _; rw [cs]; exact sub 96 (by omega)
  · show (Fdopen.childSlot inner - 8).toNat = _
    rw [cs, show R - BitVec.ofNat 64 96 - 8 = R - BitVec.ofNat 64 104 by bv_omega]; exact sub 104 (by omega)
  · show (Fdopen.childSlot inner - 16).toNat = _
    rw [cs, show R - BitVec.ofNat 64 96 - 16 = R - BitVec.ofNat 64 112 by bv_omega]; exact sub 112 (by omega)
  · show (Fdopen.childSlot inner - 32).toNat = _
    rw [cs, show R - BitVec.ofNat 64 96 - 32 = R - BitVec.ofNat 64 128 by bv_omega]; exact sub 128 (by omega)
  · rfl
  · exact toNat_add_ofNat (n := 1264) pLow (by decide)
  · exact absurd rfl (vi rfl)

/-- Stack writes numerically above (or below) the data range keep the global cells and the static
FILEs, for an empty heap FILE list. -/
theorem stackApartData {m : KernelData} (inj : AllInjective m) {ws : List Range}
    (hw : ∀ w ∈ ws, w.1.toNat + w.2 ≤ Memory.userLimit ∧ (0x418008 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ 0x416fc0)) :
    StackApart m [] ws := by
  have uL : 0x418008 ≤ Memory.userLimit := by decide
  refine ⟨fun r hr w hw' => ?_, fun p hp w hw' => ?_⟩
  · obtain ⟨l, u⟩ := globalWords_in r hr
    unfold dataBase at l; unfold dataBase dataLen at u
    obtain ⟨b, d⟩ := hw w hw'
    exact numApart inj (by omega) b (by omega)
  · obtain ⟨b, d⟩ := hw w hw'
    have pin : 0x416fc0 ≤ p.toNat ∧ p.toNat + 232 ≤ 0x418008 := by
      rcases hp with rfl | rfl | rfl | ⟨f, hf, -⟩
      · decide
      · decide
      · decide
      · exact absurd hf List.not_mem_nil
    exact numApart inj (by unfold Musl.Stdio.fileBytes; omega) b (by unfold Musl.Stdio.fileBytes; omega)

variable {a : Fopen.Context} {below above : Nat}

/-- The task that replies to `fopen`'s open is the caller's current task. -/
theorem replyCurrent {tid e raw m} (r : Fopen.Reply a tid e raw m) : a.caller.mem.current = some tid := by
  obtain ⟨task, phase, -, -, -, eq⟩ := r.before
  have c := r.current
  rw [eq, setTask_current] at c
  obtain ⟨b, e⟩ := (save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
  have : (Fopen.input a.caller).current = a.caller.mem.current := by
    change (save a.caller _ a.caller.mem).current = _; rw [e]
  rw [← this]; exact c

/-- The caller's memory agrees with the memory after `fopen`'s normalizer return-address store. -/
theorem spilledAgree (w : Window a.caller.mem a.caller.rsp below above) (hb : 120 ≤ below) (top : 8 ≤ above)
    {tid e raw v m} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e raw m) (saved : Fopen.Saved a.caller v) :
    Agree a.caller.mem m a.caller.rsp below above ∧ Agree a.caller.mem (Fopen.spilled v m) a.caller.rsp below above := by
  let c := a.caller
  have fr1 := save_kept c (OpenEntry.requestSpills c) c.mem
  have g1 := Agree.of_kept w fr1 (slotsIn c rfl (by omega) top _)
  have curI : (Fopen.input c).current = some tid := by
    obtain ⟨b, e⟩ := fr1.eq; change (save c _ c.mem).current = _; rw [e]; exact cur
  obtain ⟨s, -, -⟩ := reply r curI
  have g2 : Agree c.mem m c.rsp below above := g1.trans (Agree.of_same s)
  have sp6 : word v 4 - 8 = c.rsp - BitVec.ofNat 64 48 := by
    rw [saved.sp]; show c.rsp - BitVec.ofNat 64 40 - 8 = c.rsp - BitVec.ofNat 64 48; bv_omega
  have fr3 := KeptBytes.store m (word v 4 - 8) Fopen.normPC
  exact ⟨g2, g2.trans (Agree.of_kept (g2.window w) fr3 (by rw [sp6]; exact storeIn (by omega) top))⟩

namespace FopenCaller

/-- **`Fopen.OuterWords`** for an empty FILE list. -/
theorem outerWords (h : FopenCaller a below above) (s : FopenStatics a below above) (old : a.old = 0)
    (room : OpenEntry.Room a.caller) {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    Fopen.OuterWords a.caller (a.wrap inner) := by
  have W := h.window
  have deep := h.deep
  have top := h.top
  have low := W.low
  have high := W.high
  have isp : inner.rsp = a.caller.rsp - BitVec.ofNat 64 48 := child.sp
  have slotC (i : Fopen.Slot) : slot a.caller i = a.caller.rsp - BitVec.ofNat 64 (8 * i.val) :=
    Window.slot_eq a.caller rfl i
  have sub (k : Nat) (hk : k ≤ below) : (a.caller.rsp - BitVec.ofNat 64 k).toNat = a.caller.rsp.toNat - k := W.at_ hk
  have g := fdopenAgree W (by omega) top cur r saved child
  obtain ⟨gm, gs⟩ := spilledAgree W (by omega) top cur r saved
  have sp6 : word v 4 - 8 = a.caller.rsp - BitVec.ofNat 64 48 := by
    rw [saved.sp]; show a.caller.rsp - BitVec.ofNat 64 40 - 8 = a.caller.rsp - BitVec.ofNat 64 48; bv_omega
  -- the saved words against the two return-address stores at `c.rsp − 48`
  have at48 {m' : KernelData} (w' : Window m' a.caller.rsp below above) (i : Fopen.Slot) (hi : i.val ≤ 4) :
      Apart m' (slot a.caller i) 8 (a.caller.rsp - BitVec.ofNat 64 48) 8 := by
    rw [slotC]; exact w'.apartAt (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, fun i hi x hx => ?_, fun i hi => ?_, h.keepOuter, ?_⟩
  · -- `before`
    have curI : (Fopen.input a.caller).current = some tid := by
      obtain ⟨b, e⟩ := (save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
      change (save a.caller _ a.caller.mem).current = _; rw [e]; exact cur
    obtain ⟨sm, -, -⟩ := reply r curI
    have f0 := Fopen.footer room
    have f1 : Fopen.Footer a.caller m := f0.restore (fun i hi => sm.readable (f0.rd i hi)) (fun i hi => sm.load _ _)
    have f2 := f1.kept (KeptBytes.store m (word v 4 - 8) Fopen.normPC) (by
      intro i hi x hx; obtain rfl := List.mem_singleton.mp hx; rw [sp6]; exact at48 (gm.window W) i hi)
    have f3 := f2.kept (KeptBytes.store (Fopen.spilled v m) (slot a.caller (6 : Fopen.Slot)) Fopen.childPC) (by
      intro i hi x hx; obtain rfl := List.mem_singleton.mp hx; exact at48 (gs.window W) i hi)
    show Fopen.Footer a.caller inner.mem
    rw [child.mem]; exact f3
  · -- `entryApart`
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    have := y.1.isLt
    have e : slot inner y.1 = a.caller.rsp - BitVec.ofNat 64 (48 + 8 * y.1.val) := by
      rw [Window.slot_eq inner isp, BitVec.sub_sub, ← BitVec.ofNat_add]
    show Apart inner.mem (slot a.caller i) 8 (slot inner y.1) 8
    rw [slotC, e]; exact (g.window W).apartAt (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [slotC]; exact W.foreignAt h.foreign (by omega) (by omega)
  · -- `allocated`
    intro w live o H' post p own allocs i hi
    have old' : (a.wrap inner).old = 0 := old
    rw [old']
    have inj := post.inj
    have own' : (p, allocationBytes) ∈ H'.allocs := by rw [allocs]; exact List.mem_cons_self
    have pLow : p.toNat + 1264 ≤ Memory.userLimit := (FileHeap.allocationAccess post.inv own').1.1
    have pWin : p.toNat + 1264 ≤ a.caller.rsp.toNat - below ∨ a.caller.rsp.toNat + above ≤ p.toNat := by
      have d := alloc_foreign post.inv own' h.foreign
      unfold NumDisjoint at d; dsimp only at d; rw [W.base] at d
      have : allocationBytes = 1264 := rfl
      omega
    have ni : (slot a.caller i).toNat = a.caller.rsp.toNat - 8 * i.val := by rw [slotC]; exact sub _ (by omega)
    have bsp : word o.values 4 = a.caller.rsp - BitVec.ofNat 64 88 := by
      rw [post.returns.2.1]; change word w 4 + 8 = _
      rw [live.stack, Window.slot_eq inner isp]
      show a.caller.rsp - BitVec.ofNat 64 48 - BitVec.ofNat 64 48 + 8 = a.caller.rsp - BitVec.ofNat 64 88; bv_omega
    refine ⟨fun x hx => ?_, fun j vj => ?_⟩
    · rcases hx with rfl | ⟨k, rfl⟩
      · show Apart o.store (slot a.caller i) 8 p 232
        exact numApart inj (by rw [ni]; omega) (by omega) (by rw [ni]; omega)
      · have := k.isLt
        have e : slot (⟨o.values, o.store⟩ : Call) k = a.caller.rsp - BitVec.ofNat 64 (88 + 8 * k.val) := by
          rw [Window.slot_eq (⟨o.values, o.store⟩ : Call) bsp k, BitVec.sub_sub, ← BitVec.ofNat_add]
        show Apart o.store (slot a.caller i) 8 (slot (⟨o.values, o.store⟩ : Call) k) 8
        have n := sub (88 + 8 * k.val) (by omega)
        rw [e]; exact numApart inj (by rw [ni]; omega) (by rw [n]; omega) (by rw [ni, n]; omega)
    · have cs : Fdopen.childSlot inner = a.caller.rsp - BitVec.ofNat 64 96 := by
        show slot inner (6 : Fdopen.Slot) = _
        rw [Window.slot_eq inner isp, BitVec.sub_sub, ← BitVec.ofNat_add]; rfl
      have nc := cellToNat cs (by omega) pLow j vj
      have oHead := s.out (ListAdd.head, 8) (by simp)
      simp only [Outside] at oHead
      have nh : ListAdd.head.toNat = 0x4177c0 := rfl
      rw [nh] at oHead
      have bc : cellNat a.caller.rsp.toNat p.toNat j + 8 ≤ Memory.userLimit := by
        cases j <;> dsimp only [cellNat] <;> omega
      exact numApart inj (by rw [ni]; omega) (by rw [nc]; exact bc)
        (by rw [ni, nc]; exact cellAway (by omega) (by omega) (by omega) (by omega) j (fun e => vj e rfl))

/-- **`Fopen.Persistent`** for an empty FILE list. -/
theorem persistent (h : FopenCaller a below above) (s : FopenStatics a below above) (d : FopenData a below above)
    (old : a.old = 0) :
    Fopen.Persistent (Fdopen.Before.empty (a := a.wrap a.caller) old) := by
  have W := h.window
  have deep := h.deep
  have top := h.top
  have low := W.low
  have high := W.high
  have sh := d.stackHigh
  unfold dataBase dataLen at sh
  have sub (k : Nat) (hk : k ≤ below) : (a.caller.rsp - BitVec.ofNat 64 k).toNat = a.caller.rsp.toNat - k := W.at_ hk
  have slotC {n : Nat} (i : Fin (n+1)) : slot a.caller i = a.caller.rsp - BitVec.ofNat 64 (8 * i.val) :=
    Window.slot_eq a.caller rfl i
  have piece (k n : Nat) (hk : k ≤ below) (hn : n ≤ k + above) :
      (a.caller.rsp - BitVec.ofNat 64 k).toNat + n ≤ Memory.userLimit ∧
      (0x418008 ≤ (a.caller.rsp - BitVec.ofNat 64 k).toNat ∨
        (a.caller.rsp - BitVec.ofNat 64 k).toNat + n ≤ 0x416fc0) := by
    rw [sub k hk]; omega
  refine ⟨h.codeEq, h.heap.inv, ?_, fun tid' e raw m v rep _ saved _ => ?_,
    fun tid' e m v inner rep saved child => ?_, fun tid' e m v inner rep saved child => ?_⟩
  · apply stackApartData W.injective
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    have := y.1.isLt
    rw [slotC]; exact piece _ 8 (by omega) (by omega)
  · -- `denied`
    obtain ⟨gm, gs⟩ := spilledAgree W (by omega) top (replyCurrent rep) rep saved
    have sp : word v 4 = a.caller.rsp - BitVec.ofNat 64 40 := saved.sp
    have fs : word v 53 = a.tp := (congrArg Prod.fst saved.ctrl).trans h.tpEq
    have en : Musl.errnoSlot (Fopen.spilled v m) (word v 53) = errnoAddr a.tp := by
      rw [fs]; unfold Musl.errnoSlot errnoAddr; rw [gs.load _ _ h.heap.tpOut, h.heap.errno.2.1]
    have eo := h.errnoOut
    have ed := d.errnoData
    unfold dataBase dataLen at ed
    apply stackApartData (gm.window W).injective
    intro x hx
    simp only [Fopen.normRanges, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [sp, show a.caller.rsp - BitVec.ofNat 64 40 - 8 = a.caller.rsp - BitVec.ofNat 64 48 by bv_omega]
      exact piece 48 8 (by omega) (by omega)
    · rw [sp, show a.caller.rsp - BitVec.ofNat 64 40 - 8 - 16 = a.caller.rsp - BitVec.ofNat 64 64 by bv_omega]
      exact piece 64 8 (by omega) (by omega)
    · rw [sp, show a.caller.rsp - BitVec.ofNat 64 40 - 8 - 32 = a.caller.rsp - BitVec.ofNat 64 80 by bv_omega]
      exact piece 80 8 (by omega) (by omega)
    · dsimp only; rw [en]; exact ⟨eo.1, by omega⟩
  · -- `stack`
    obtain ⟨gm, -⟩ := spilledAgree W (by omega) top (replyCurrent rep) rep saved
    have sp : word v 4 = a.caller.rsp - BitVec.ofNat 64 40 := saved.sp
    apply stackApartData (gm.window W).injective
    intro x hx
    simp only [Fopen.childWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [sp, show a.caller.rsp - BitVec.ofNat 64 40 - 8 = a.caller.rsp - BitVec.ofNat 64 48 by bv_omega]
      exact piece 48 8 (by omega) (by omega)
    · dsimp only; rw [slotC]; exact piece _ 8 (by omega) (by omega)
  · exact objects h s d old (replyCurrent rep) rep saved child

end FopenCaller

end ProvableZdr.Llama2c.Calls

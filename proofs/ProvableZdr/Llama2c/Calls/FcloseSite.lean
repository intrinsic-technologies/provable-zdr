import ProvableZdr.Llama2c.Calls.FcloseHeap
import ProvableZdr.Llama2c.Musl.Stdio.FcloseInvariantCall

/-!
# `fclose(fp)` call site: `Persistent` and the assembled precondition

Last layer of the generic `fclose` call-site lemma, for the only FILE on the list (`Cut.only`).

`retainedOf`: a range outside the window and numerically apart from the FILE and `ofl_head` is
`Fclose.Retained` (the flush, the close spill and the release miss it). `FcloseStatics`: the
static FILEs and stdio globals are foreign, kept and numerically apart from the window and the FILE.
`persistentOnly`: `Fclose.Persistent` for `Cut.only`.

**`fcloseSite`**: `(Fclose.invariantSpec tid).pre a v m` for the only FILE, from `FcloseCaller`
(`FcloseFrame`, `FcloseList`, `FcloseHeapFacts`, `FcloseKernel`, `FcloseStatics`) and the
caller's `StdioInv`.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng

namespace FcloseFrame
variable {c : Call} {kind : Musl.Stdio.FileKind} {below above : Nat}

/-- Every write of the flush is a word of the window or the cleared cursors. -/
theorem flushRangesDirty (h : FcloseFrame c kind below above) {f : Call}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC) {x : Range}
    (hx : x ∈ Fclose.flushRanges c f) : InWindow c.rsp below above x ∨ Dirty c below x := by
  have sp : f.rsp = c.rsp - BitVec.ofNat 64 32 := flush.sp
  have e : Fflush.fp f = Fclose.fp c := flush.file
  have deep := h.deep
  have low := h.fileLow
  have a56 : (Fclose.fp c + 56 : BitVec 64).toNat = (Fclose.fp c).toNat + 56 := toNat_add_ofNat low (by decide)
  have a32 : (Fclose.fp c + 32 : BitVec 64).toNat = (Fclose.fp c).toNat + 32 := toNat_add_ofNat low (by decide)
  have a8 : (Fclose.fp c + 8 : BitVec 64).toNat = (Fclose.fp c).toNat + 8 := toNat_add_ofNat low (by decide)
  unfold Fclose.flushRanges at hx
  simp only [List.mem_append, ranges, Fflush.spills, List.map, List.mem_cons, List.not_mem_nil,
    or_false, Fflush.clearWrites, e] at hx
  rcases hx with (((hx | hx | hx) | hx) | ((hx | hx | hx) | (hx | hx | hx))) | hx <;> subst hx
  · exact .inl (h.slotIn 1)
  · exact .inl (h.slotIn 2)
  · exact .inl (h.slotIn 3)
  · exact .inl (h.slotIn 4)
  · exact .inr (.inl ⟨40, by decide, by omega, Nat.le_refl _, slotBelow sp 1⟩)
  · exact .inr (.inl ⟨48, by decide, by omega, Nat.le_refl _, slotBelow sp 2⟩)
  · exact .inr (.inl ⟨56, by decide, by omega, Nat.le_refl _, slotBelow sp 3⟩)
  · refine .inr (.inr (.inl ?_)); unfold Within; dsimp only; rw [a56, a8]; omega
  · refine .inr (.inr (.inl ?_)); unfold Within; dsimp only; rw [a32, a8]; omega
  · refine .inr (.inr (.inl ?_)); unfold Within; dsimp only; rw [a8]; omega
  · exact .inl (h.slotIn 4)

/-- A range outside the window and apart from the FILE and `ofl_head` misses every dirty write. -/
theorem dirtyApart (h : FcloseFrame c kind below above) (L : FcloseList c below above) {p : Ptr} {n : Nat}
    (out : Outside c.rsp below above p n) (file : NumDisjoint (p, n) (Fclose.fp c, Musl.Stdio.fileBytes))
    (head : NumDisjoint (p, n) (ListAdd.head, 8)) {x : Range} (d : Dirty c below x) : Apart c.mem p n x.1 x.2 := by
  have W := h.window
  rcases d with ⟨k, hk, hb, hn, e⟩ | w | rfl
  · exact W.outApart out ⟨k, hb, by have := h.top; omega, e⟩
  · exact W.injective.apart out.1 (h.dirtyLow L (.inr (.inl w)))
      (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.cursorsWithin w) file)
  · exact W.injective.apart out.1 (L.out _ (by simp)).1 head

end FcloseFrame

/-- **Retained**: the flush, the close spill and the release of the only FILE miss the range. -/
theorem retainedOf {a : Fclose.Context} {below above : Nat} (h : FcloseFrame a.caller a.kind below above)
    (L : FcloseList a.caller below above) (prev : a.previous = 0) (next : a.next = 0)
    (hd : a.head = Fclose.fp a.caller) {p : Ptr} {n : Nat} (out : Outside a.caller.rsp below above p n)
    (file : NumDisjoint (p, n) (Fclose.fp a.caller, Musl.Stdio.fileBytes)) (head : NumDisjoint (p, n) (ListAdd.head, 8)) :
    Fclose.Retained a p n := by
  have W := h.window
  have deep := h.deep
  refine ⟨fun f flush w hw => ?_, fun f cb flush close => ?_, fun w hw => ?_⟩
  · rcases h.flushRangesDirty flush hw with i | d
    · exact W.outApart out i
    · exact h.dirtyApart L out file head d
  · rw [show cb.rsp - 16 = a.caller.rsp - BitVec.ofNat 64 48 by
      rw [show cb.rsp = a.caller.rsp - BitVec.ofNat 64 32 from close.sp]; bv_omega]
    exact W.outApart out (inWindowAt 48 (by omega) h.top)
  · rw [prev, next, hd] at hw
    exact h.dirtyApart L out file head (h.releaseDirty hw)

/-- The static FILE headers and the stdio globals other than `ofl_head`. -/
abbrev fcloseKept : List Range :=
  [(stdin, Musl.Stdio.fileBytes), (stdout, Musl.Stdio.fileBytes), (stderr, Musl.Stdio.fileBytes), (0x416fc8, 8), (0x417108, 8),
    (0x416fd0, 8), (0x417208, 8), (0x416fc0, 8), (0x417008, 8), (0x417361, 1), (0x417363, 1), (0x4177b8, 4)]

theorem keptHead : ∀ x ∈ fcloseKept, NumDisjoint x (ListAdd.head, 8) := by
  unfold NumDisjoint; decide +kernel

structure FcloseStatics (a : Fclose.Context) (below above : Nat) : Prop where
  instructions : ∀ x ∈ a.E.code, FileHeap.Foreign a.E x.1 1
  fixed : ∀ r ∈ Fclose.staticObjects, FileHeap.Foreign a.E r.1 r.2
  buffer : ∀ p kind, (p, kind) ∈ Fclose.statics → FileHeap.Foreign a.E (kind.buffer p) kind.capacity
  keep : ∀ p kind, (p, kind) ∈ Fclose.statics → (p, Musl.Stdio.fileBytes) ∈ a.keep
  globals : ∀ p bits, (p, bits) ∈ Refill.globalWords → FileHeap.Foreign a.E p (bits / 8)
  covered : ∀ p bits, (p, bits) ∈ Refill.globalWords → p ≠ ListAdd.head → FileHeap.Covered a.keep p (bits / 8)
  away : ∀ x ∈ fcloseKept, Outside a.caller.rsp below above x.1 x.2 ∧
    NumDisjoint x (Fclose.fp a.caller, Musl.Stdio.fileBytes)

theorem staticRoom {a : Fclose.Context} {below above : Nat} (h : FcloseFrame a.caller a.kind below above)
    (L : FcloseList a.caller below above) (S : FcloseStatics a below above) (prev : a.previous = 0) (next : a.next = 0)
    (hd : a.head = Fclose.fp a.caller) : Fclose.StaticRoom a := by
  have ret {x : Range} (hx : x ∈ fcloseKept) : Fclose.Retained a x.1 x.2 :=
    retainedOf h L prev next hd (S.away x hx).1 (S.away x hx).2 (keptHead x hx)
  refine ⟨S.fixed, S.buffer, S.keep, fun p kind hm => ?_, S.globals, fun p bits hm ne => ⟨S.covered p bits hm ne, ?_⟩⟩
  · simp only [Fclose.statics, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ret (x := (stdin, Musl.Stdio.fileBytes)) (by simp)
    · exact ret (x := (stdout, Musl.Stdio.fileBytes)) (by simp)
    · exact ret (x := (stderr, Musl.Stdio.fileBytes)) (by simp)
  · simp only [Refill.globalWords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact absurd rfl ne
      | exact ret (x := (_, _)) (by simp)

theorem onlyEqs {a : Fclose.Context} {files : List OpenFileSlot} (pos : Fclose.Cut a files []) :
    a.previous = 0 ∧ a.next = 0 ∧ a.head = Fclose.fp a.caller ∧ files = [Fclose.victim a] := by
  cases pos with
  | only p n hd => exact ⟨p, n, hd, rfl⟩

/-- The caller's facts at `fclose(fp)` for the only FILE on the list. -/
structure FcloseCaller (a : Fclose.Context) (below above : Nat) : Prop where
  frame : FcloseFrame a.caller a.kind below above
  list : FcloseList a.caller below above
  heap : FcloseHeapFacts a below above
  kernel : FcloseKernel a.caller.mem a.kind.fd a.inode
  statics : FcloseStatics a below above

/-- **`Persistent` for `Cut.only`.** -/
theorem persistentOnly {a : Fclose.Context} {files : List OpenFileSlot} (pos : Fclose.Cut a files [])
    {below above : Nat} (C : FcloseCaller a below above) : Fclose.Persistent pos := by
  cases pos with
  | only prev next hd =>
    exact ⟨⟨C.heap.here.inv, C.heap.codeEq, C.statics.instructions⟩, staticRoom C.frame C.list C.statics prev next hd,
      trivial, fun f hf => absurd hf (List.not_mem_nil)⟩

/-- **`Fclose.Ready`** for the only FILE on the list. -/
theorem fcloseReady {a : Fclose.Context} {below above : Nat} (C : FcloseCaller a below above)
    (prev : a.previous = 0) (next : a.next = 0) (hd : a.head = Fclose.fp a.caller) : Fclose.Ready a := by
  refine ⟨C.frame.start, C.frame.regular, C.heap.owned, fun f cb flush close => C.frame.closeReady C.kernel flush close,
    fun tid mid rs closed => ?_, fun tid mid rs closed inner w args live _ dfIn =>
      C.frame.heapReady C.list C.heap prev next hd closed args live dfIn⟩
  obtain ⟨f, cb, flush, close, -, post⟩ := closed.calls
  rw [prev, next, hd]
  exact C.frame.releaseRoom C.list flush close post

/-- **`fclose(fp)` call site**: `Fclose.invariantSpec`'s precondition when `fp` is the only FILE. -/
theorem fcloseSite {tid : Tid} {a : Fclose.InvariantContext} {below above : Nat} {v : Regs} {m : KernelData}
    (C : FcloseCaller a.toContext below above) (left : a.after_ = []) (holds : a.caller.Holds v m)
    (cur : a.caller.mem.current = some tid)
    (inv : StdioInv a.session (FileHeap.owns a.H) a.before a.phase a.caller.mem) :
    (Fclose.invariantSpec tid).pre a v m := by
  cases a with
  | mk ctx session before after_ position phase =>
    dsimp only at left
    subst left
    obtain ⟨prev, next, hd, -⟩ := onlyEqs position
    exact ⟨⟨holds, cur, fcloseReady C prev next hd⟩, persistentOnly position C, inv⟩

end ProvableZdr.Llama2c.Calls

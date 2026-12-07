import ProvableZdr.Llama2c.Calls.HeapWrites
import ProvableZdr.Llama2c.Calls.FcloseAfter
import ProvableZdr.Llama2c.Calls.HeapHere

/-!
# `fclose(fp)` call site: the heap at `free(FILE)`

Fourth layer of the generic `fclose` call-site lemma, for the only FILE on the list.

`HeapSafe H tp x`: a write the heap facts survive (apart from every heap field and from the
thread-pointer word). Window stores (`HeapHere.windowSafe`) and stores inside a live allocation
(`allocSafe`) are such writes; once the heap is initialised, `HeapHere` survives them
(`HeapHere.keptSafe`). The `close` syscall keeps memory, readiness and the process (`closeSame`).

`FcloseHeapFacts a below above`: the caller's heap facts. **`heapReady`**: the `heap` field of
`Fclose.Ready` (`HeapPre` at free's entry, `FreeRoom`, `KeepList`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng



/-- Kernel data with the same current task, tasks and processes is ready when the old one was. -/
theorem readyKept {k k' : KernelData} (cur : k'.current = k.current) (tasks : k'.tasks = k.tasks)
    (procs : k'.processes = k.processes) (nk : NoKvm k') (r : Musl.CallsReady k) :
    Musl.CallsReady k' ∧ k'.currentProcess? = k.currentProcess? := by
  have ht : k'.task? = k.task? := by funext t; unfold KernelData.task?; rw [tasks]
  have hp : k'.process? = k.process? := by funext t; unfold KernelData.process?; rw [procs]
  have hct : k'.currentTask? = k.currentTask? := by unfold KernelData.currentTask?; rw [cur, ht]
  refine ⟨⟨r.quiet.of_tasks cur tasks, nk, fun t a hh => r.noHandler t a ?_⟩, ?_⟩
  · unfold HandlerAt at hh ⊢; rw [ht, hp] at hh; exact hh
  · unfold KernelData.currentProcess?; rw [hct, hp]

theorem closeKept {k k' : KernelData} {args v} (eff : CloseOutcome k args v k') (r : Musl.CallsReady k) :
    Musl.CallsReady k' ∧ k'.currentProcess? = k.currentProcess? ∧ k'.current = k.current := by
  cases eff with
  | badf => exact ⟨r, rfl, rfl⟩
  | @closed task table entry htask htable h hfile hgap =>
    have rk := closeKernel_releaseKept r.kvm task (args.arg1.setWidth 32).toNat entry.openFileId
    exact ⟨(readyKept rk.current rk.tasks rk.processes rk.noKvm r).1,
      (readyKept rk.current rk.tasks rk.processes rk.noKvm r).2, rk.current⟩

/-- **`close` keeps memory**, readiness and the current process up to its reply store. -/
theorem closeSame {cb : Call} {fd inode mid rs} (post : Close.Post ⟨cb, fd, inode⟩ mid rs)
    (ready : Musl.CallsReady (Close.saved cb)) :
    ∃ m, SameMem (Close.saved cb) m ∧ Musl.CallsReady m ∧ m.currentProcess? = (Close.saved cb).currentProcess? ∧
      mid.store = Close.replyStore cb m := by
  obtain ⟨_, _, before, _, tid, args, k, m, _, cur, ph, _, _, _, eff, back, _, _, fs, space, backing, store, _, _⟩ := post
  have c0 : (Close.saved cb).current = some tid := ph.current.symm.trans cur
  obtain ⟨s1, r1, p1⟩ := phaseSame ph c0
  obtain ⟨rk, pk, ck⟩ := closeKept eff (r1 ready)
  obtain ⟨-, r3, p3⟩ := phaseSame back (ck.trans cur)
  exact ⟨m, s1.trans ⟨space, backing, fs⟩, r3 rk, p3.trans (pk.trans p1), store⟩

/-- The caller's heap facts for `free(FILE)`. -/
structure FcloseHeapFacts (a : Fclose.Context) (below above : Nat) : Prop where
  here : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp below above
  deep : 32 + freeScratch ≤ below
  codeEq : a.E.code = code
  fs : word a.caller.args 53 = a.tp
  rspAlign : a.caller.rsp.toNat % 16 = 8
  errnoOut : Outside a.caller.rsp below above (errnoAddr a.tp) 4
  df : a.caller.args[22].get 1 = 0
  owned : FileHeap.owns a.H a.caller.mem (Fclose.fp a.caller) allocationBytes
  tpFile : NumDisjoint (a.tp, 8) (Fclose.fp a.caller, Musl.Stdio.fileBytes)
  headSafe : HeapSafe a.H a.tp (ListAdd.head, 8)
  keepScratch : ∀ x ∈ a.keep, NumDisjoint x (a.caller.rsp - BitVec.ofNat 64 (32 + freeScratch), freeScratch)
  slotsForeign : ∀ i : Fflush.Slot, i.val ≤ 3 → FileHeap.Foreign a.E (slot a.caller i) 8
  slotsKept : ∀ i : Fflush.Slot, i.val ≤ 3 → (slot a.caller i, 8) ∈ a.keep
  headKept : (ListAdd.head, 8) ∈ a.keep

/-- The writes between `fclose`'s own spills and free's entry: a word at least 32 bytes below
the call's RSP, the flush's cleared cursors, or `ofl_head`. -/
def Dirty (c : Call) (below : Nat) (x : Range) : Prop :=
  (∃ k, 32 ≤ k ∧ k ≤ below ∧ x.2 ≤ 8 ∧ x.1 = c.rsp - BitVec.ofNat 64 k) ∨
    Within x (Fclose.fp c + 8, 56) ∨ x = (ListAdd.head, 8)

theorem removedEq (c : Call) (m : KernelData) :
    Fclose.removed c m 0 0 (Fclose.fp c) = memStore (Fclose.locked c m) ListAdd.head (0 : Ptr) := by
  simp [Fclose.removed, Fclose.unlinked, Fclose.neighbor]

namespace FcloseFrame
variable {c : Call} {kind : Musl.Stdio.FileKind} {below above : Nat}

theorem fileLow (h : FcloseFrame c kind below above) : (Fclose.fp c).toNat + 232 ≤ Memory.userLimit :=
  h.rep.readable.1

theorem cursorsWithin (h : FcloseFrame c kind below above) {x : Range} (hx : Within x (Fclose.fp c + 8, 56)) :
    Within x (Fclose.fp c, Musl.Stdio.fileBytes) := by
  have a8 : (Fclose.fp c + 8 : BitVec 64).toNat = (Fclose.fp c).toNat + 8 := toNat_add_ofNat h.fileLow (by decide)
  unfold Within at hx ⊢; dsimp only at hx ⊢; rw [a8] at hx; unfold Musl.Stdio.fileBytes; omega

theorem dirtyLow (h : FcloseFrame c kind below above) (L : FcloseList c below above) {x : Range} (d : Dirty c below x) :
    x.1.toNat + x.2 ≤ Memory.userLimit := by
  rcases d with ⟨k, hk, hb, hn, e⟩ | w | rfl
  · rw [e, h.window.at_ hb]; have := h.window.low; have := h.window.high; have := h.top; omega
  · have := h.cursorsWithin w; unfold Within Musl.Stdio.fileBytes at this; dsimp only at this; have := h.fileLow; omega
  · exact (L.out _ (by simp)).1

theorem dirtySafe (h : FcloseFrame c kind below above) (L : FcloseList c below above) {a : Fclose.Context}
    (ha : a.caller = c) (F : FcloseHeapFacts a below above) {x : Range} (d : Dirty c below x) :
    HeapSafe a.H a.tp x := by
  subst ha
  rcases d with ⟨k, hk, hb, hn, e⟩ | w | rfl
  · exact F.here.windowSafe ⟨k, hb, by have := h.top; omega, e⟩
  · have fw := h.cursorsWithin w
    refine allocSafe F.here.inv F.owned ⟨fw.1, by
      unfold Within at fw; dsimp only at fw ⊢; unfold allocationBytes ungetBytes bufferBytes Musl.Stdio.fileBytes at *; omega⟩
      (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ fw F.tpFile) (h.dirtyLow L (.inr (.inl w)))
  · exact F.headSafe

/-- A dirty write misses `fclose`'s saved words (slots 0 to 3). -/
theorem dirtySlot (h : FcloseFrame c kind below above) (L : FcloseList c below above) {x : Range} (d : Dirty c below x)
    (i : Fflush.Slot) (hi : i.val ≤ 3) : NumDisjoint (slot c i, 8) x := by
  have W := h.window
  have si : slot c i = c.rsp - BitVec.ofNat 64 (8 * i.val) := Window.slot_eq c rfl i
  have deep := h.deep
  have ai := W.at_ (k := 8 * i.val) (by omega)
  rcases d with ⟨k, hk, hb, hn, e⟩ | w | rfl
  · unfold NumDisjoint; dsimp only; rw [si, ai, e, W.at_ hb]; have := W.low; omega
  · have fw := h.cursorsWithin w
    have o := h.out
    unfold NumDisjoint; dsimp only; rw [si, ai]; unfold Within Musl.Stdio.fileBytes at fw; dsimp only at fw; unfold Outside Musl.Stdio.fileBytes at o
    have := W.low; have := h.top; omega
  · have o := L.out _ (by simp : (ListAdd.head, 8) ∈ listGlobals)
    unfold NumDisjoint; dsimp only; rw [si, ai]; unfold Outside at o; dsimp only at o; have := W.low; have := h.top; omega

theorem dirtyLoad (h : FcloseFrame c kind below above) (L : FcloseList c below above) {m m' : KernelData}
    (W : Window m c.rsp below above) {Ws : List Range} (fr : KeptBytes m m' Ws) (ok : ∀ x ∈ Ws, Dirty c below x)
    (i : Fflush.Slot) (hi : i.val ≤ 3) : memLoad m' (slot c i) 64 = memLoad m (slot c i) 64 := by
  have si : slot c i = c.rsp - BitVec.ofNat 64 (8 * i.val) := Window.slot_eq c rfl i
  have deep := h.deep
  apply fr.load_disj W.injective (by rw [si, W.at_ (by omega)]; have := W.low; have := W.high; have := h.top; omega)
  intro x hx
  exact ⟨h.dirtyLow L (ok x hx), h.dirtySlot L (ok x hx) i hi⟩

/-- The flush's writes after `fclose`'s own spills. -/
theorem flushDirty (h : FcloseFrame c kind below above) {f cb : Call}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC) :
    ∃ Ws, KeptBytes (Fflush.pushed c) cb.mem Ws ∧ ∀ x ∈ Ws, Dirty c below x := by
  have k1 : KeptBytes (Fflush.pushed c) f.mem [(Fclose.childSlot c, 64 / 8)] := by
    rw [flush.mem]; exact KeptBytes.store _ _ _
  have k2 : KeptBytes (Fflush.emptyStore f) cb.mem [(Fclose.childSlot c, 64 / 8)] := by
    rw [close.mem]; exact KeptBytes.store _ _ _
  refine ⟨_, (k1.trans ((Fflush.pushFrame f).trans (Fflush.clearFrame _ _))).trans k2, ?_⟩
  have sp : f.rsp = c.rsp - BitVec.ofNat 64 32 := flush.sp
  have e : Fflush.fp f = Fclose.fp c := flush.file
  have deep := h.deep
  have low := h.fileLow
  have a56 : (Fclose.fp c + 56 : BitVec 64).toNat = (Fclose.fp c).toNat + 56 := toNat_add_ofNat low (by decide)
  have a32 : (Fclose.fp c + 32 : BitVec 64).toNat = (Fclose.fp c).toNat + 32 := toNat_add_ofNat low (by decide)
  have a8 : (Fclose.fp c + 8 : BitVec 64).toNat = (Fclose.fp c).toNat + 8 := toNat_add_ofNat low (by decide)
  intro x hx
  simp only [List.mem_append, ranges, Fflush.spills, List.map, List.mem_cons, List.not_mem_nil,
    or_false, Fflush.clearWrites, e] at hx
  rcases hx with (hx | ((hx | hx | hx) | (hx | hx | hx))) | hx <;> subst hx
  · exact .inl ⟨32, Nat.le_refl _, by omega, Nat.le_refl _, FcloseFrame.childSlot_eq c⟩
  · exact .inl ⟨40, by decide, by omega, Nat.le_refl _, slotBelow sp 1⟩
  · exact .inl ⟨48, by decide, by omega, Nat.le_refl _, slotBelow sp 2⟩
  · exact .inl ⟨56, by decide, by omega, Nat.le_refl _, slotBelow sp 3⟩
  · refine .inr (.inl ?_); unfold Within; dsimp only; rw [a56, a8]; omega
  · refine .inr (.inl ?_); unfold Within; dsimp only; rw [a32, a8]; omega
  · refine .inr (.inl ?_); unfold Within; dsimp only; rw [a8]; omega
  · exact .inl ⟨32, Nat.le_refl _, by omega, Nat.le_refl _, FcloseFrame.childSlot_eq c⟩

/-- The release's writes for the only FILE. -/
theorem releaseDirty (h : FcloseFrame c kind below above) {x : Range}
    (hx : x ∈ Fclose.releaseRanges c 0 0 (Fclose.fp c)) : Dirty c below x := by
  have deep := h.deep
  simp [Fclose.releaseRanges, Fclose.hooks, Fclose.neighborRange] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals first
    | exact .inl ⟨32, Nat.le_refl _, by omega, Nat.le_refl _, FcloseFrame.childSlot_eq c⟩
    | exact .inl ⟨48, by omega, by omega, Nat.le_refl _, FcloseFrame.childSlot16 c⟩
    | exact .inr (.inr rfl)

/-- **The `heap` field of `Fclose.Ready`** for the only FILE on the list. -/
theorem heapReadyAfter {a : Fclose.Context} (h : FcloseFrame a.caller a.kind below above) (L : FcloseList a.caller below above)
    (F : FcloseHeapFacts a below above) (prev : a.previous = 0) (next : a.next = 0) (hd : a.head = Fclose.fp a.caller)
    {mid : Fdopen.Out} {f cb : Call}
    (flush : Fclose.Child a.caller f (Fclose.pushed a.caller) Fclose.flushPC)
    (close : Fclose.Child a.caller cb (Fflush.emptyStore f) Fclose.closePC)
    (afterClose : Agree cb.mem mid.store a.caller.rsp below above)
    (effect : Musl.CallsReady (Close.saved cb) → ∃ m, SameMem (Close.saved cb) m ∧ Musl.CallsReady m ∧
      m.currentProcess? = (Close.saved cb).currentProcess? ∧ mid.store = Close.replyStore cb m) {inner : Call} {w : Regs}
    (args : Fclose.HookArgs .file a.caller (a.beforeFree mid) w inner) (live : Fclose.Live a.caller w)
    (dfIn : inner.args[22] = a.caller.args[22]) :
    HeapPre (a.heap inner) inner.args inner.mem freeScratch none ∧ Fclose.FreeRoom a.caller (a.heap inner) ∧
      Fclose.KeepList a.caller mid.store a.previous a.next a.head (a.heap inner) := by
  have args' : Fclose.HookArgs .file a.caller (Fclose.dropped a.caller mid.store 0 0 (Fclose.fp a.caller)) w inner := by
    have e := args; unfold Fclose.Context.beforeFree at e; rw [prev, next, hd] at e; exact e
  rw [prev, next, hd]
  have deep := h.deep; have top := h.top; have dF := F.deep
  have init := initOfAlloc F.here.inv F.owned
  have safe {x : Range} (d : Dirty a.caller below x) : HeapSafe a.H a.tp x := h.dirtySafe L rfl F d
  -- the heap facts from the call to free's entry
  have kb0 := Fflush.pushFrame a.caller
  have H1 := F.here.keptSafe init kb0 (fun x hx => by
    simp only [ranges, Fflush.spills, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact F.here.windowSafe (h.slotIn _))
  obtain ⟨Ws, kb1, dirty1⟩ := h.flushDirty flush close
  have H5 := H1.keptSafe init kb1 (fun x hx => safe (dirty1 x hx))
  have sp16 : cb.rsp - 16 = a.caller.rsp - BitVec.ofNat 64 48 := by
    rw [show cb.rsp = a.caller.rsp - BitVec.ofNat 64 32 from close.sp]; bv_omega
  have d48 : Dirty a.caller below (a.caller.rsp - BitVec.ofNat 64 48, 8) := .inl ⟨48, by omega, by omega, Nat.le_refl _, rfl⟩
  have one {x : Range} (hx : x ∈ [(a.caller.rsp - BitVec.ofNat 64 48, 8)]) : Dirty a.caller below x := by
    obtain rfl := List.mem_singleton.mp hx; exact d48
  have kb2 : KeptBytes cb.mem (Close.saved cb) [(a.caller.rsp - BitVec.ofNat 64 48, 8)] := by
    have e := Close.spillFrame cb; rw [sp16] at e; exact e
  have H6 := H5.keptSafe init kb2 (fun x hx => safe (one hx))
  obtain ⟨mk, same, rdy, proc, store⟩ := effect H6.sys.ready
  have H7 := H6.same same rdy proc
  have kb3 : KeptBytes mk mid.store [(a.caller.rsp - BitVec.ofNat 64 48, 8)] := by
    rw [store]; unfold Close.replyStore; rw [sp16]; exact KeptBytes.store _ _ _
  have H8 := H7.keptSafe init kb3 (fun x hx => safe (one hx))
  have kb4 := Fclose.releaseRangesFrame args'
  have H9 := H8.keptSafe init kb4 (fun x hx => safe (h.releaseDirty hx))
  -- HeapPre
  obtain ⟨-, room⟩ := h.releaseRoomOfAgree L flush close afterClose
  have Wi := H9.window
  have sp : inner.rsp = a.caller.rsp - BitVec.ofNat 64 32 := args'.sp.trans (childSlot_eq _)
  have ret : inner.Returnable :=
    ⟨by rw [sp]; exact Wi.readAt (by omega) (by omega), by rw [args'.guard room.free]; decide⟩
  have fsI : word inner.args 53 = a.tp := by
    have e := congrArg Prod.fst (args'.regs.2.2.2.2.2.2.trans live.ctrl)
    exact e.trans F.fs
  have dfI : inner.args[22].get 1 = 0 := by rw [dfIn]; exact F.df
  have aligned : inner.rsp.toNat % 16 = 8 := by
    rw [sp, Wi.at_ (by omega)]
    have := Wi.low
    have := F.rspAlign
    omega
  refine ⟨H9.pre F.codeEq rfl sp dF top ret fsI dfI aligned F.errnoOut (fun _ eq _ => nomatch eq) F.keepScratch, ⟨⟨?_, ?_, ?_⟩, F.slotsForeign, F.slotsKept⟩, ?_⟩
  -- FreeRoom: fclose's saved words
  · intro i hi
    rw [Window.slot_eq a.caller rfl i]; exact Wi.readAt (by omega) (by omega)
  · intro i hi
    have chain : memLoad inner.mem (slot a.caller i) 64 = memLoad (Fflush.pushed a.caller) (slot a.caller i) 64 :=
      (h.dirtyLoad L H8.window kb4 (fun x hx => h.releaseDirty hx) i hi).trans
        ((h.dirtyLoad L H7.window kb3 (fun x hx => one hx) i hi).trans
        ((same.load _ _).trans
        ((h.dirtyLoad L H5.window kb2 (fun x hx => one hx) i hi).trans
        (h.dirtyLoad L H1.window kb1 dirty1 i hi))))
    exact chain.trans ((Fflush.ExitFrame.pushed h.start.entry h.ret).saved i hi)
  · exact h.ret.2
  -- KeepList
  · have Wm := h.midWindowOfAgree flush close afterClose
    have spR : Memory.space (Fclose.removed a.caller mid.store 0 0 (Fclose.fp a.caller)) = Memory.space mid.store := by
      rw [removedEq]
      exact (KeptBytes.store _ _ _).space.trans ((KeptBytes.store _ _ _).space.trans
        ((KeptBytes.store _ _ _).space.trans (KeptBytes.store _ _ _).space))
    have outH := L.out _ (by simp : (ListAdd.head, 8) ∈ listGlobals)
    refine ⟨fun e => absurd rfl e, ?_, fun e => absurd rfl e, fun e => absurd rfl e, F.headKept,
      fun e => absurd rfl e, fun e => absurd rfl e⟩
    rw [childSlot_eq]
    exact (Wm.of_space spR).outApart outH (inWindowAt 32 (by omega) top)

theorem heapReady {a : Fclose.Context} (h : FcloseFrame a.caller a.kind below above) (L : FcloseList a.caller below above)
    (F : FcloseHeapFacts a below above) (prev : a.previous = 0) (next : a.next = 0) (hd : a.head = Fclose.fp a.caller)
    {tid mid rs} (closed : Fclose.ClosedAt a tid mid rs) {inner : Call} {w : Regs}
    (args : Fclose.HookArgs .file a.caller (a.beforeFree mid) w inner) (live : Fclose.Live a.caller w)
    (dfIn : inner.args[22] = a.caller.args[22]) :
    HeapPre (a.heap inner) inner.args inner.mem freeScratch none ∧ Fclose.FreeRoom a.caller (a.heap inner) ∧
      Fclose.KeepList a.caller mid.store a.previous a.next a.head (a.heap inner) := by
  obtain ⟨f, cb, flush, close, _, post⟩ := closed.calls
  exact h.heapReadyAfter L F prev next hd flush close (h.midAgree flush close post) (closeSame post) args live dfIn

end FcloseFrame
end ProvableZdr.Llama2c.Calls

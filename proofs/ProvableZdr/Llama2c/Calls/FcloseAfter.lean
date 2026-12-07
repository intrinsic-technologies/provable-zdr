import ProvableZdr.Llama2c.Calls.FcloseClose

/-!
# `fclose(fp)` call site: after the close syscall

Third layer of the generic `fclose` call-site lemma, for the only FILE on the list (`Cut.only`:
previous = next = 0, head = the FILE).

`FcloseList c below above`: the FILE's list links are null, `ofl_head` points at it, and the
`need` flag and the list lock are clear; these three globals lie outside the window and
numerically apart from the FILE.

`midAgree`: `close`'s reply agrees with the callback's memory outside the window (its only store
is the return word at `c.rsp − 48`). `midLoad`: loads outside the window and outside the cleared
cursors `[fp + 8, fp + 64)` are the caller's. **`releaseRoom`**: `ReleaseRoom` after `Close.Post`.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

/-- `ofl_head`, the `need` flag and the list lock. -/
abbrev listGlobals : List Range := [(ListAdd.head, 8), (ListAdd.need, 1), (0x4177b8, 4)]

structure FcloseList (c : Call) (below above : Nat) : Prop where
  prev : field c.mem (Fclose.fp c) 104 64 = 0
  next : field c.mem (Fclose.fp c) 112 64 = 0
  headRead : Readable c.mem ListAdd.head 8
  headWrite : Writable code c.mem ListAdd.head 8
  head : memLoad c.mem ListAdd.head 64 = Fclose.fp c
  needRead : Readable c.mem ListAdd.need 1
  need : memLoad c.mem ListAdd.need 8 = 0
  lockRead : Readable c.mem 0x4177b8 4
  lock : memLoad c.mem 0x4177b8 32 = 0
  out : ∀ x ∈ listGlobals, Outside c.rsp below above x.1 x.2
  apart : ∀ x ∈ listGlobals, NumDisjoint x (Fclose.fp c, Musl.Stdio.fileBytes)

/-- A word stored at `rsp − k`, inside the window, keeps the memory outside it. -/
theorem slotAgree {m : KernelData} {rsp : BitVec 64} {below above : Nat} (W : Window m rsp below above)
    {k : Nat} (hk : k ≤ below) (top : 8 ≤ above) (v : BitVec 64) :
    Agree m (memStore m (rsp - BitVec.ofNat 64 k) v) rsp below above :=
  Agree.of_kept W (KeptBytes.store _ _ _)
    (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact inWindowAt k hk top)

theorem readSpace {m m' : KernelData} (hs : Memory.space m' = Memory.space m) {a : BitVec 64} {n : Nat}
    (r : Readable m a n) : Readable m' a n := ⟨r.1, Accessible.of_space' hs r.2⟩

namespace FcloseFrame
variable {c : Call} {kind : Musl.Stdio.FileKind} {below above : Nat}

theorem childSlot_eq (c : Call) : Fclose.childSlot c = c.rsp - BitVec.ofNat 64 32 :=
  Window.slot_eq (n := 4) c rfl 4

theorem childSlot16 (c : Call) : Fclose.childSlot c - 16 = c.rsp - BitVec.ofNat 64 48 := by
  rw [childSlot_eq]; bv_omega

/-- `close`'s reply agrees with the callback's memory outside the window. -/
theorem midAgree (h : FcloseFrame c kind below above) {f cb : Call} {fd inode mid rs}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (post : Close.Post ⟨cb, fd, inode⟩ mid rs) : Agree cb.mem mid.store c.rsp below above := by
  obtain ⟨sp, -, ld⟩ := Fclose.Close.Post.readFrame post
  have W := h.closeWindow flush close
  have deep := h.deep
  have sp16 : cb.rsp - 16 = c.rsp - BitVec.ofNat 64 48 := by
    rw [show cb.rsp = c.rsp - BitVec.ofNat 64 32 from close.sp]; bv_omega
  refine ⟨sp, fun b n out => ld b n out.1 ?_⟩
  change Apart cb.mem b (n / 8) (cb.rsp - 16) 8
  rw [sp16]
  exact W.outApart out (inWindowAt 48 (by omega) h.top)

/-- **Loads after `close`** outside the window and the cleared cursors are the caller's. -/
theorem midLoadOfAgree (h : FcloseFrame c kind below above) {f cb : Call} {m : KernelData}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (afterClose : Agree cb.mem m c.rsp below above) {b : BitVec 64} {n : Nat} (out : Outside c.rsp below above b (n / 8))
    (dis : b.toNat + n / 8 ≤ (Fclose.fp c).toNat + 8 ∨ (Fclose.fp c).toNat + 64 ≤ b.toNat) :
    memLoad m b n = memLoad c.mem b n := by
  have g := h.pushAgree flush
  have inj := (g.window h.window).injective
  have low : (Fclose.fp c).toNat + 232 ≤ Memory.userLimit := h.rep.readable.1
  have e : Fflush.fp f = Fclose.fp c := flush.file
  have clr : memLoad (Fflush.emptyStore f) b n = memLoad (Fflush.pushed f) b n := by
    unfold Fflush.emptyStore
    rw [e]
    apply (Fflush.clearFrame _ _).load_disj inj out.1
    intro w hw
    simp only [Fflush.clearWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    have a56 : (Fclose.fp c + 56 : BitVec 64).toNat = (Fclose.fp c).toNat + 56 := toNat_add_ofNat low (by decide)
    have a32 : (Fclose.fp c + 32 : BitVec 64).toNat = (Fclose.fp c).toNat + 32 := toNat_add_ofNat low (by decide)
    have a8 : (Fclose.fp c + 8 : BitVec 64).toNat = (Fclose.fp c).toNat + 8 := toNat_add_ofNat low (by decide)
    unfold NumDisjoint
    rcases hw with rfl | rfl | rfl <;> dsimp only
    · rw [a56]; omega
    · rw [a32]; omega
    · rw [a8]; omega
  rw [afterClose.load b n out, (h.closeAgree flush close).load b n out, clr, g.load b n out]

theorem midLoad (h : FcloseFrame c kind below above) {f cb : Call} {fd inode mid rs}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (post : Close.Post ⟨cb, fd, inode⟩ mid rs) {b : BitVec 64} {n : Nat} (out : Outside c.rsp below above b (n / 8))
    (dis : b.toNat + n / 8 ≤ (Fclose.fp c).toNat + 8 ∨ (Fclose.fp c).toNat + 64 ≤ b.toNat) :
    memLoad mid.store b n = memLoad c.mem b n :=
  h.midLoadOfAgree flush close (h.midAgree flush close post) out dis

theorem midRepOfAgree (h : FcloseFrame c kind below above) {f cb : Call} {m : KernelData}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (afterClose : Agree cb.mem m c.rsp below above) : FileRep m (Fclose.fp c) kind :=
  repAgree (h.closeRep flush close) afterClose h.out

theorem midRep (h : FcloseFrame c kind below above) {f cb : Call} {fd inode mid rs}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (post : Close.Post ⟨cb, fd, inode⟩ mid rs) : FileRep mid.store (Fclose.fp c) kind :=
  h.midRepOfAgree flush close (h.midAgree flush close post)

theorem midWindowOfAgree (h : FcloseFrame c kind below above) {f cb : Call} {m : KernelData}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (afterClose : Agree cb.mem m c.rsp below above) : Window m c.rsp below above :=
  afterClose.window (h.closeWindow flush close)

theorem midWindow (h : FcloseFrame c kind below above) {f cb : Call} {fd inode mid rs}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (post : Close.Post ⟨cb, fd, inode⟩ mid rs) : Window mid.store c.rsp below above :=
  h.midWindowOfAgree flush close (h.midAgree flush close post)

/-- A FILE field at offset ≥ 64 after `close` is the caller's. -/
theorem midFieldOfAgree (h : FcloseFrame c kind below above) {f cb : Call} {m : KernelData}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (afterClose : Agree cb.mem m c.rsp below above) (off bits : Nat) (hi : off + bits / 8 ≤ Musl.Stdio.fileBytes)
    (lo : 0 < bits / 8) (past : 64 ≤ off) :
    field m (Fclose.fp c) off bits = field c.mem (Fclose.fp c) off bits := by
  have low : (Fclose.fp c).toNat + 232 ≤ Memory.userLimit := h.rep.readable.1
  have a := toNat_add_ofNat low (show off < 232 by unfold Musl.Stdio.fileBytes at hi; omega)
  exact h.midLoadOfAgree flush close afterClose (h.out.sub off _ hi (by omega)) (.inr (by rw [a]; omega))

theorem midField (h : FcloseFrame c kind below above) {f cb : Call} {fd inode mid rs}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (post : Close.Post ⟨cb, fd, inode⟩ mid rs) (off bits : Nat) (hi : off + bits / 8 ≤ Musl.Stdio.fileBytes)
    (lo : 0 < bits / 8) (past : 64 ≤ off) :
    field mid.store (Fclose.fp c) off bits = field c.mem (Fclose.fp c) off bits :=
  h.midFieldOfAgree flush close (h.midAgree flush close post) off bits hi lo past

/-- A list global after `close` is the caller's. -/
theorem midGlobalOfAgree (h : FcloseFrame c kind below above) (L : FcloseList c below above) {f cb : Call} {m : KernelData}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (afterClose : Agree cb.mem m c.rsp below above) {x : Range} (hx : x ∈ listGlobals) (bits : Nat) (hb : bits / 8 = x.2) :
    memLoad m x.1 bits = memLoad c.mem x.1 bits := by
  have o := L.out x hx
  have d := L.apart x hx
  unfold NumDisjoint at d; dsimp only at d; unfold Musl.Stdio.fileBytes at d
  exact h.midLoadOfAgree flush close afterClose (hb ▸ o) (by rw [hb]; omega)

theorem midGlobal (h : FcloseFrame c kind below above) (L : FcloseList c below above) {f cb : Call} {fd inode mid rs}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (post : Close.Post ⟨cb, fd, inode⟩ mid rs) {x : Range} (hx : x ∈ listGlobals) (bits : Nat) (hb : bits / 8 = x.2) :
    memLoad mid.store x.1 bits = memLoad c.mem x.1 bits :=
  h.midGlobalOfAgree L flush close (h.midAgree flush close post) hx bits hb

/-- **`ReleaseRoom` after `close`**, for the only FILE on the list. -/
theorem releaseRoomOfAgree (h : FcloseFrame c kind below above) (L : FcloseList c below above) {f cb : Call}
    {m : KernelData}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (afterClose : Agree cb.mem m c.rsp below above) :
    FileRep m (Fclose.fp c) kind ∧ Fclose.ReleaseRoom c m 0 0 (Fclose.fp c) := by
  have deep := h.deep
  have top := h.top
  have W := h.midWindowOfAgree flush close afterClose
  have rep := h.midRepOfAgree flush close afterClose
  have s32 := childSlot_eq c
  have s48 := childSlot16 c
  -- the stores before the unlink
  have g1 : Agree m (Fclose.unlistStore c m) c.rsp below above := by
    unfold Fclose.unlistStore Fclose.called; rw [s32]; exact slotAgree W (by omega) top _
  have W1 := g1.window W
  have g2 : Agree m (Fclose.locked c m) c.rsp below above := by
    have g' : Agree (Fclose.unlistStore c m) (Fclose.called c (Fclose.unlistStore c m) Fclose.Hook.lock.pc)
        c.rsp below above := by
      unfold Fclose.called; rw [s32]; exact slotAgree W1 (by omega) top _
    have g'' := g'.window W1
    unfold Fclose.locked Fclose.lockStore
    rw [s48]
    exact (g1.trans g').trans (slotAgree g'' (by omega) top _)
  have W2 := g2.window W
  have inj2 := W2.injective
  -- the unlink stores `next = 0` into `ofl_head`
  have rm : Fclose.removed c m 0 0 (Fclose.fp c) = memStore (Fclose.locked c m) ListAdd.head (0 : Ptr) := by
    simp [Fclose.removed, Fclose.unlinked, Fclose.neighbor]
  have outH := L.out _ (by simp : (ListAdd.head, 8) ∈ listGlobals)
  have spaceR : Memory.space (Fclose.removed c m 0 0 (Fclose.fp c)) = Memory.space (Fclose.locked c m) := by
    rw [rm]; exact (KeptBytes.store _ _ _).space
  have WR : Window (Fclose.removed c m 0 0 (Fclose.fp c)) c.rsp below above := W2.of_space spaceR
  have pastHead {b : BitVec 64} {n : Nat} (hb : b.toNat + n / 8 ≤ Memory.userLimit)
      (d : NumDisjoint (b, n / 8) (ListAdd.head, 8)) :
      memLoad (Fclose.removed c m 0 0 (Fclose.fp c)) b n = memLoad (Fclose.locked c m) b n := by
    rw [rm]; exact load_store_apart inj2 rfl hb outH.1 d
  have g3 : Agree (Fclose.removed c m 0 0 (Fclose.fp c)) (Fclose.unlocked c m 0 0 (Fclose.fp c))
      c.rsp below above := by
    unfold Fclose.unlocked Fclose.called; rw [s32]; exact slotAgree WR (by omega) top _
  have W3 := g3.window WR
  have W4 : Window (Fclose.dropped c m 0 0 (Fclose.fp c)) c.rsp below above := by
    unfold Fclose.dropped Fclose.called; rw [s32]; exact (slotAgree W3 (by omega) top _).window W3
  -- values of the globals at the release's memories
  have glob {x : Range} (hx : x ∈ listGlobals) (bits : Nat) (hb : bits / 8 = x.2) :
      memLoad (Fclose.locked c m) x.1 bits = memLoad c.mem x.1 bits :=
    (g2.load _ _ (hb ▸ L.out x hx)).trans (h.midGlobalOfAgree L flush close afterClose hx bits hb)
  have gl1 {x : Range} (hx : x ∈ listGlobals) (bits : Nat) (hb : bits / 8 = x.2) :
      memLoad (Fclose.unlistStore c m) x.1 bits = memLoad c.mem x.1 bits :=
    (g1.load _ _ (hb ▸ L.out x hx)).trans (h.midGlobalOfAgree L flush close afterClose hx bits hb)
  have spaceM : Memory.space m = Memory.space c.mem :=
    afterClose.space.trans ((h.closeAgree flush close).space.trans (h.emptySpace flush))
  refine ⟨rep, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- FastRoom .unlist
    refine ⟨?_, ?_, (fun e => nomatch e), (fun e => nomatch e)⟩
    · rw [s32]; exact W.readAt (by omega) (by omega)
    · rw [s32]; exact W.writeAt (by omega) (by omega)
  · -- LockRoom
    have needIn : (ListAdd.need, 1) ∈ listGlobals := by simp
    have needOut := L.out _ needIn
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨readSpace (g1.space.trans spaceM) L.needRead, (gl1 needIn 8 rfl).trans L.need⟩, ?_⟩
    · rw [s32]; exact W1.readAt (by omega) (by omega)
    · rw [s32]; exact W1.writeAt (by omega) (by omega)
    · rw [s48]; exact W1.readAt (by omega) (by omega)
    · rw [s48]; exact W1.writeAt (by omega) (by omega)
    · rw [s48, s32]; exact W1.apartAt (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [s48, s32]
      exact ⟨W1.outApart needOut (inWindowAt 32 (by omega) top), W1.outApart needOut (inWindowAt 48 (by omega) top)⟩
  · -- LinkRoom
    have headIn : (ListAdd.head, 8) ∈ listGlobals := by simp
    have rep2 := repAgree rep g2 h.out
    have sp2 := g2.space.trans spaceM
    refine ⟨fileAccessOf rep2 inj2, ?_, ?_, ⟨readSpace sp2 L.headRead, writableSpace sp2 L.headWrite,
      (glob headIn 64 rfl).trans L.head⟩, fun e => absurd rfl e, fun e => absurd rfl e, ?_⟩
    · exact (g2.load _ _ (h.out.sub 104 8 (by decide) (by decide))).trans
        ((h.midFieldOfAgree flush close afterClose 104 64 (by decide) (by decide) (by decide)).trans L.prev)
    · exact (g2.load _ _ (h.out.sub 112 8 (by decide) (by decide))).trans
        ((h.midFieldOfAgree flush close afterClose 112 64 (by decide) (by decide) (by decide)).trans L.next)
    · simp [Fclose.neighborRange]
  · -- FastRoom .unlock
    have lockIn : ((0x4177b8 : Ptr), 4) ∈ listGlobals := by simp
    have lockOut := L.out _ lockIn
    have spR := spaceR.trans (g2.space.trans spaceM)
    refine ⟨?_, ?_, fun _ => ⟨readSpace spR L.lockRead, ?_, ?_⟩, (fun e => nomatch e)⟩
    · rw [s32]; exact WR.readAt (by omega) (by omega)
    · rw [s32]; exact WR.writeAt (by omega) (by omega)
    · exact (pastHead lockOut.1 (by unfold NumDisjoint; decide)).trans ((glob lockIn 32 rfl).trans L.lock)
    · rw [s32]; exact WR.outApart lockOut (inWindowAt 32 (by omega) top)
  · -- FastRoom .getln
    have low : (Fclose.fp c).toNat + 232 ≤ Memory.userLimit := h.rep.readable.1
    have a168 := toNat_add_ofNat low (show 168 < 232 by decide)
    have dH := L.apart _ (by simp : (ListAdd.head, 8) ∈ listGlobals)
    unfold NumDisjoint at dH; dsimp only at dH; unfold Musl.Stdio.fileBytes at dH
    have sp3 := g3.space.trans (spaceR.trans (g2.space.trans spaceM))
    refine ⟨?_, ?_, (fun e => nomatch e), fun _ => ⟨readSpace sp3 ((fileAccessOf h.rep h.window.injective).readAt 168 8
      (by decide) (by decide)), ?_⟩⟩
    · rw [s32]; exact W3.readAt (by omega) (by omega)
    · rw [s32]; exact W3.writeAt (by omega) (by omega)
    · have o168 := h.out.sub 168 8 (by decide) (by decide)
      refine (g3.load _ 64 o168).trans ((pastHead o168.1 ?_).trans ((g2.load _ 64 o168).trans
        ((h.midFieldOfAgree flush close afterClose 168 64 (by decide) (by decide) (by decide)).trans h.rep.getlnUnused)))
      unfold NumDisjoint; dsimp only; rw [a168]; omega
  · rw [s32]; exact W4.writeAt (by omega) (by omega)

theorem releaseRoom (h : FcloseFrame c kind below above) (L : FcloseList c below above) {f cb : Call}
    {fd inode mid rs}
    (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (post : Close.Post ⟨cb, fd, inode⟩ mid rs) :
    FileRep mid.store (Fclose.fp c) kind ∧ Fclose.ReleaseRoom c mid.store 0 0 (Fclose.fp c) :=
  h.releaseRoomOfAgree L flush close (h.midAgree flush close post)

end FcloseFrame
end ProvableZdr.Llama2c.Calls

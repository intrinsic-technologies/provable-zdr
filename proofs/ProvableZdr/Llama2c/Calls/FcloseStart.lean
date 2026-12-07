import ProvableZdr.Llama2c.Calls.Agree
import ProvableZdr.Llama2c.Musl.Stdio.FcloseInvariantCall

/-!
# `fclose(fp)` call site: the start room

First layer of the generic `fclose` call-site lemma. `FcloseFrame c kind below above`: a stack window
at the call (at least 64 bytes below: `fflush`'s frame at `c.rsp − 32`), the FILE's `FileRep`
numerically outside the window, a consumed read window, a regular kind and the return word.
`FcloseFrame.start` gives `Fclose.StartRoom c`: `fflush`'s entry, its empty room at the child, and
the close callback's FILE access, link and child slot after the empty flush.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

theorem fileAccessOf {m : KernelData} {p : Ptr} {kind} (rep : FileRep m p kind) (inj : AllInjective m) :
    FileAccess m p :=
  ⟨rep.readable, rep.writable, fun x y _ _ => inj x y trivial trivial⟩

theorem writableSpace {k m : KernelData} (hs : Memory.space m = Memory.space k) {p : BitVec 64} {n : Nat}
    (h : Writable code k p n) : Writable code m p n :=
  ⟨h.1, Accessible.of_space' hs h.2.1, fun x hx => Apart.of_space' hs (h.2.2 x hx)⟩

/-- A piece of a range outside the window is outside it. -/
theorem Outside.sub {rsp : BitVec 64} {below above : Nat} {b : BitVec 64} {len : Nat}
    (o : Outside rsp below above b len) (off n : Nat) (h : off + n ≤ len) (pos : off < len) :
    Outside rsp below above (b + BitVec.ofNat 64 off) n := by
  have e := toNat_add_ofNat (show b.toNat + len ≤ Memory.userLimit from o.1) pos
  refine ⟨by rw [e]; have := o.1; omega, ?_⟩
  rw [e]; rcases o.2 with h' | h' <;> omega

theorem inWindowAt {rsp : BitVec 64} {below above : Nat} (k : Nat) (hk : k ≤ below) (top : 8 ≤ above) :
    InWindow rsp below above (rsp - BitVec.ofNat 64 k, 8) := ⟨k, hk, by dsimp; omega, rfl⟩

/-- A five-slot frame at `c.rsp − d`, in terms of the window's RSP. -/
theorem slotBelow {c inner : Call} {d : Nat} (sp : inner.rsp = c.rsp - BitVec.ofNat 64 d) (i : Fin 5) :
    slot inner i = c.rsp - BitVec.ofNat 64 (d + 8 * i.val) := by
  unfold slot; rw [sp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := i.isLt
  omega

structure FcloseFrame (c : Call) (kind : Musl.Stdio.FileKind) (below above : Nat) : Prop where
  window : Window c.mem c.rsp below above
  deep : 64 ≤ below
  top : 8 ≤ above
  rep : FileRep c.mem (Fclose.fp c) kind
  out : Outside c.rsp below above (Fclose.fp c) Musl.Stdio.fileBytes
  ret : c.Returnable
  read : Fflush.consumed c.mem (Fclose.fp c)
  regular : kind = .checkpoint ∨ kind = .tokenizer

namespace FcloseFrame
variable {c : Call} {kind : Musl.Stdio.FileKind} {below above : Nat}

theorem slotIn (h : FcloseFrame c kind below above) (i : Fin 5) : InWindow c.rsp below above (slot c i, 8) := by
  rw [Window.slot_eq c rfl i]; exact inWindowAt _ (by have := i.isLt; have := h.deep; omega) h.top

theorem file (h : FcloseFrame c kind below above) : FileAccess c.mem (Fclose.fp c) :=
  fileAccessOf h.rep h.window.injective

/-- The memory at `fflush`'s entry agrees with the caller's outside the window. -/
theorem flushAgree (h : FcloseFrame c kind below above) :
    Agree c.mem (Fclose.called c (Fclose.pushed c) Fclose.flushPC) c.rsp below above := by
  apply Agree.of_kept h.window ((Fflush.pushFrame c).trans (KeptBytes.store _ _ _))
  intro x hx
  rcases List.mem_append.mp hx with sp | last
  · simp only [ranges, Fflush.spills, List.map, List.mem_cons, List.not_mem_nil, or_false] at sp
    rcases sp with rfl | rfl | rfl <;> exact h.slotIn _
  · obtain rfl := List.mem_singleton.mp last; exact h.slotIn 4

theorem fieldOut (h : FcloseFrame c kind below above) {m : KernelData} (g : Agree c.mem m c.rsp below above)
    (off bits : Nat) (hi : off + bits / 8 ≤ Musl.Stdio.fileBytes) (lo : 0 < bits / 8) :
    field m (Fclose.fp c) off bits = field c.mem (Fclose.fp c) off bits :=
  g.load _ _ (h.out.sub off _ hi (by omega))

/-- **`Fclose.StartRoom`.** -/
theorem start (h : FcloseFrame c kind below above) : Fclose.StartRoom c := by
  have W := h.window
  have fits : 8 * 4 ≤ below := by have := h.deep; omega
  have entry : Fflush.Entry c :=
    ⟨h.file, h.rep.nonnull, h.rep.lock, W.room c rfl rfl fits h.top,
      fun i => (W.apartSlot c rfl fits h.top h.out i).symm⟩
  have g := h.flushAgree
  have wr4 : Writable code (Fclose.pushed c) (Fclose.childSlot c) 8 :=
    (Fflush.pushFrame c).writable (entry.room.write 4 (by decide))
  refine ⟨entry, fun inner child => ?_, fun inner child => ?_⟩
  all_goals
    have sp : inner.rsp = c.rsp - BitVec.ofNat 64 32 := child.sp
    have mem : inner.mem = Fclose.called c (Fclose.pushed c) Fclose.flushPC := child.mem
    have fpEq : Fflush.fp inner = Fclose.fp c := child.file
    have gi : Agree c.mem inner.mem c.rsp below above := mem ▸ g
    have Wi : Window inner.mem inner.rsp (below - 32) (above + 32) := sp ▸ (gi.window W).lower (by omega)
    have outI : Outside inner.rsp (below - 32) (above + 32) (Fflush.fp inner) Musl.Stdio.fileBytes :=
      sp ▸ fpEq ▸ h.out.lower (by omega) W.low
    have fileI : FileAccess inner.mem (Fflush.fp inner) := fpEq ▸ WriteRequest.fileAccessOfSpace h.file gi.space
    have entryI : Fflush.Entry inner :=
      ⟨fileI, fpEq ▸ h.rep.nonnull, by rw [fpEq, h.fieldOut gi 140 32 (by decide) (by decide)]; exact h.rep.lock,
        Wi.room inner rfl rfl (by have := h.deep; omega) (by omega),
        fun i => (Wi.apartSlot inner rfl (by have := h.deep; omega) (by omega) outI i).symm⟩
  · have ret : inner.Returnable := by
      refine ⟨?_, by rw [child.guard wr4]; decide⟩
      rw [sp]; exact gi.readable (W.readAt (by omega) (by omega))
    refine ⟨entryI, ret, ?_, ?_⟩
    · unfold Fflush.drained; rw [fpEq, h.fieldOut gi 40 64 (by decide) (by decide), h.fieldOut gi 56 64 (by decide) (by decide)]
      exact h.rep.noPendingWrite (by rcases h.regular with e | e <;> rw [e] <;> decide)
        (by rcases h.regular with e | e <;> rw [e] <;> decide)
    · unfold Fflush.consumed; rw [fpEq, h.fieldOut gi 8 64 (by decide) (by decide), h.fieldOut gi 16 64 (by decide) (by decide)]
      exact h.read
  · have push := Fflush.pushFrame inner
    have clr := Fflush.clearFrame (Fflush.pushed inner) (Fflush.fp inner)
    have space : Memory.space (Fflush.emptyStore inner) = Memory.space c.mem :=
      clr.space.trans (push.space.trans gi.space)
    have fileE : FileAccess (Fflush.emptyStore inner) (Fclose.fp c) :=
      WriteRequest.fileAccessOfSpace h.file space
    refine ⟨fileE, ?_, ?_⟩
    · have pushed24 : field (Fflush.pushed inner) (Fclose.fp c) 24 64 = field inner.mem (Fclose.fp c) 24 64 := by
        rw [← fpEq]; exact Fflush.pushedField entryI 24 64 (by decide) (by decide)
      have fileP : FileAccess (Fflush.pushed inner) (Fclose.fp c) :=
        WriteRequest.fileAccessOfSpace h.file (push.space.trans gi.space)
      have cleared24 : field (Fflush.emptyStore inner) (Fclose.fp c) 24 64 = field (Fflush.pushed inner) (Fclose.fp c) 24 64 := by
        apply clr.load (fileP.readAt 24 8 (by decide) (by decide)).1
        intro w hw
        rw [fpEq] at hw
        simp only [Fflush.clearWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact fileP.apartAt 24 8 56 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact fileP.apartAt 24 8 32 16 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact fileP.apartAt 24 8 8 16 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [cleared24, pushed24, h.fieldOut gi 24 64 (by decide) (by decide)]
      exact h.rep.callbacks.1
    · exact writableSpace space (entry.room.write 4 (by decide))

end FcloseFrame
end ProvableZdr.Llama2c.Calls

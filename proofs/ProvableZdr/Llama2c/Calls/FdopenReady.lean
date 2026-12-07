import ProvableZdr.Llama2c.Musl.Stdio.FdopenAlloc
import ProvableZdr.Llama2c.Calls.Agree
import ProvableZdr.Llama2c.Calls.HeapApart

/-!
# `fopen`'s caller record, and `Fdopen.Ready` but its success room

`FopenCaller a below above`: what a caller of `fopen(path, "rb")` supplies once: its stack window
(at least 1,120 bytes below the call: `malloc`'s scratch), the heap facts (`HeapHere`), the FS base
as the thread pointer with `errno` outside the window, the window foreign to the heap, the `"rb"`
literals outside the window, and the keep list's stack words.

`FopenCaller.tls` and `errorRoom` give `Fopen.ErrorRoom`; `fdopenReady` gives `Fdopen.Ready` at the
`__fdopen` call from the `allocate` clause's hypotheses, given its `room` (the success geometry
after `malloc`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng

/-- The stack word of `__fdopen`'s frame at slot `i` (inside `fopen`, at `c.rsp − 48 − 8i`). -/
abbrev innerWord (c : Call) (i : Nat) : Range := (c.rsp - BitVec.ofNat 64 (48 + 8 * i), 8)

structure FopenCaller (a : Fopen.Context) (below above : Nat) : Prop where
  window : Window a.caller.mem a.caller.rsp below above
  deep : 1120 ≤ below
  top : 8 ≤ above
  heap : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp below above
  codeEq : a.E.code = code
  tpEq : word a.caller.args 53 = a.tp
  errnoOut : Outside a.caller.rsp below above (errnoAddr a.tp) 4
  foreign : FileHeap.Foreign a.E (a.caller.rsp - BitVec.ofNat 64 below) (below + above)
  lit : ModeSearch.Literals a.caller.mem (OpenEntry.mode a.caller)
  table : Outside a.caller.rsp below above ModeSearch.allowed 8
  str : Outside a.caller.rsp below above (OpenEntry.mode a.caller) 10
  keepOuter : ∀ i : Fopen.Slot, i.val ≤ 4 → (slot a.caller i, 8) ∈ a.keep
  keepInner : ∀ i, i ≤ 3 → innerWord a.caller i ∈ a.keep
  mallocRspAlign : (a.caller.rsp - BitVec.ofNat 64 96).toNat % 16 = 8
  mallocRoom : DataRoom a.caller.mem a.H (Budget.need allocationBytes)
  keepScratch : ∀ x ∈ a.keep, NumDisjoint x (a.caller.rsp - BitVec.ofNat 64 1120, stackScratch)

namespace FopenCaller
variable {a : Fopen.Context} {below above : Nat}

/-- The TLS facts: the FS base is the thread pointer, whose word names `errno`. -/
theorem tls (h : FopenCaller a below above) : Tls a.caller.mem (word a.caller.args 53) a.caller.rsp below above := by
  have e : Musl.errnoSlot a.caller.mem a.tp = errnoAddr a.tp := by
    unfold Musl.errnoSlot errnoAddr; rw [h.heap.errno.2.1]
  have wr := h.heap.errno.2.2.2
  rw [h.codeEq] at wr
  rw [h.tpEq]
  exact ⟨h.heap.errno.1, h.heap.tpOut, e ▸ wr, e ▸ h.errnoOut⟩

/-- **`Fopen.Ready.errno`.** -/
theorem errno (h : FopenCaller a below above) : Fopen.ErrorRoom a.caller :=
  errorRoom h.window (by have := h.deep; omega) h.top h.tls

/-- **`Fdopen.Ready`** at the `__fdopen` call, given its success room. -/
theorem fdopenTimerReady (h : FopenCaller a below above) {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (opened : DescriptorIs m a.kind.fd (.file a.inode))
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) (clear : inner.args[22].get 1 = 0)
    (room : ∀ v, OpenEntry.Live inner true v → ∀ o H', HeapPost ((a.wrap inner).heap v) o H' →
      ∀ p, word o.values 0 = p → FileHeap.Storage o.store p → FileHeap.owns H' o.store p allocationBytes →
      H'.allocs = (p, allocationBytes) :: a.H.allocs → Fdopen.Footer inner o.store →
      Fdopen.SuccessRoom inner p a.old ⟨o.values, o.store⟩) :
    Fdopen.TimerReady (a.wrap inner) := by
  have w := h.window
  have deep := h.deep
  have top := h.top
  have entry := fdopenEntry w (by omega) top h.lit h.table h.str cur r saved child
  have g := fdopenAgree w (by omega) top cur r saved child
  have wi := g.window w
  have sp : inner.rsp = a.caller.rsp - BitVec.ofNat 64 48 := child.sp
  have fr := (KeptBytes.store m (word v 4 - 8) Fopen.normPC).trans
    (KeptBytes.store (Fopen.spilled v m) (slot a.caller (6 : Fopen.Slot)) Fopen.childPC)
  obtain ⟨b, eq⟩ := fr.eq
  have mem : inner.mem = {m with backing := b} := child.mem.trans eq
  have slotI {n : Nat} (i : Fin (n+1)) : slot inner i = a.caller.rsp - BitVec.ofNat 64 (48 + 8 * i.val) := by
    rw [Window.slot_eq inner sp, BitVec.sub_sub, ← BitVec.ofNat_add]
  refine ⟨entry, ⟨?_, ?_⟩, h.codeEq, clear, by cases ht : a.token <;> simp [Fopen.Context.kind, ht], ?_, ?_,
    fdopenHeap h.heap h.mallocRoom h.codeEq deep top h.tpEq h.mallocRspAlign h.errnoOut h.keepScratch cur r saved child entry clear,
    fdopenStart h.heap deep top cur r saved child, fun i hi => ?_, fun i hi => ?_, room⟩
  · rw [sp]; exact wi.readAt (by omega) (by omega)
  · have wr : Writable code (Fopen.spilled v m) (slot a.caller (6 : Fopen.Slot)) (64 / 8) :=
      (KeptBytes.store m (word v 4 - 8) Fopen.normPC).writable ((g.trans (Agree.refl _)).window w |>.writeAt
        (k := 48) (n := 8) (by omega) (by omega) |> fun x => by
          have e : Memory.space m = Memory.space inner.mem := by rw [mem]; rfl
          exact ⟨x.1, Accessible.of_space' e x.2.1, fun y hy => Apart.of_space' e (x.2.2 y hy)⟩)
    change (memLoad inner.mem inner.rsp 64).toNat < _
    rw [child.mem, show inner.rsp = slot a.caller (6 : Fopen.Slot) from child.sp,
      memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr]
    decide
  · change (word inner.args 7).setWidth 32 = _
    rw [child.descriptor]; cases ht : a.token <;> simp [Fopen.fd, Fopen.Context.kind, ht, FileKind.fd]
  · rw [mem]; exact opened
  · change FileHeap.Foreign a.E (slot inner i) 8; rw [slotI]
    exact w.foreignAt h.foreign (by have := i.isLt; omega) (by omega)
  · change (slot inner i, 8) ∈ a.keep; rw [slotI]; exact h.keepInner i.val hi

theorem fdopenReady (h : FopenCaller a below above) {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v) (nt : NoArmedTimer m)
    (opened : DescriptorIs m a.kind.fd (.file a.inode))
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) (clear : inner.args[22].get 1 = 0)
    (room : ∀ v, OpenEntry.Live inner true v → ∀ o H', HeapPost ((a.wrap inner).heap v) o H' →
      ∀ p, word o.values 0 = p → FileHeap.Storage o.store p → FileHeap.owns H' o.store p allocationBytes →
      H'.allocs = (p, allocationBytes) :: a.H.allocs → Fdopen.Footer inner o.store →
      Fdopen.SuccessRoom inner p a.old ⟨o.values, o.store⟩) :
    Fdopen.Ready (a.wrap inner) := by
  have ready := h.fdopenTimerReady cur r saved opened child clear room
  refine {ready with quiet := ?_}
  obtain ⟨b,eq⟩ := ((KeptBytes.store m (word v 4 - 8) Fopen.normPC).trans
    (KeptBytes.store (Fopen.spilled v m) (slot a.caller (6 : Fopen.Slot)) Fopen.childPC)).eq
  change NoArmedTimer inner.mem
  rw [child.mem]
  unfold Fopen.childMem
  rw [eq]
  exact nt.of_openFiles rfl

end FopenCaller

end ProvableZdr.Llama2c.Calls

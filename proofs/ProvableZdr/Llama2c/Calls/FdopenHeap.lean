import ProvableZdr.Llama2c.Calls.HeapHere

/-!
# The allocator precondition inside `fopen`'s `__fdopen`

`fopen` spills its request (slots ≤ 14 of the call), makes the `open` syscall, spills the
normalizer link and the `__fdopen` return address (slot 6), and `__fdopen` spills its own frame
before calling `malloc` at `c.rsp − 96`. All of it lies in the caller's window, so the caller's
`HeapHere` reaches `__fdopen`'s `callMem` (`fdopenHere`) and gives `Fdopen.Ready`'s `start` and
`heap` (`fdopenStart`, `fdopenHeap`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng

variable {a : Fopen.Context} {below above : Nat}

/-- The caller's heap facts at `__fdopen`'s call to `malloc`. -/
theorem fdopenHere (h : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp below above)
    (hb : 1120 ≤ below) (top : 8 ≤ above) {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    HeapHere a.E a.H a.tp a.keep (OpenEntry.callMem inner true) a.caller.rsp below above := by
  let c := a.caller
  have fr1 := save_kept c (OpenEntry.requestSpills c) c.mem
  have h1 := h.kept fr1 (slotsIn c rfl (by omega) top _)
  have curI : (Fopen.input c).current = some tid := by
    obtain ⟨b, e⟩ := fr1.eq; change (save c _ c.mem).current = _; rw [e]; exact cur
  obtain ⟨s, ready, proc⟩ := reply r curI
  have h2 := h1.same s (ready h1.sys.ready) proc
  have sp6 : word v 4 - 8 = c.rsp - BitVec.ofNat 64 48 := by
    rw [saved.sp]; show c.rsp - BitVec.ofNat 64 40 - 8 = c.rsp - BitVec.ofNat 64 48; bv_omega
  have fr3 := KeptBytes.store m (word v 4 - 8) Fopen.normPC
  have h3 := h2.kept fr3 (by rw [sp6]; exact storeIn (by omega) top)
  have fr4 := KeptBytes.store (Fopen.spilled v m) (slot c (6 : Fopen.Slot)) Fopen.childPC
  have h4 := h3.kept fr4 (storeIn (k := 48) (by omega) top)
  have mem : inner.mem = Fopen.childMem c (Fopen.spilled v m) := child.mem
  have fr5 := save_kept inner (OpenEntry.callSpills inner true) inner.mem
  rw [mem] at fr5
  have h5 := h4.kept fr5 (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    have := y.1.isLt
    refine ⟨48 + 8 * y.1.val, by omega, by dsimp only; omega, ?_⟩
    change inner.rsp - _ = _; rw [child.sp]
    show a.caller.rsp - BitVec.ofNat 64 (8 * 6) - _ = _
    rw [BitVec.sub_sub, ← BitVec.ofNat_add])
  change HeapHere _ _ _ _ (save inner (OpenEntry.callSpills inner true) inner.mem) _ _ _
  rw [mem]; exact h5

/-- **`Fdopen.Ready.heap`** at `fopen`'s call of `__fdopen`. -/
theorem fdopenHeap (h : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp below above)
    (room : DataRoom a.caller.mem a.H (Budget.need allocationBytes))
    (codeEq : a.E.code = code) (hb : 1120 ≤ below) (top : 8 ≤ above) (tpEq : word a.caller.args 53 = a.tp)
    (rspAlign : (a.caller.rsp - BitVec.ofNat 64 96).toNat % 16 = 8)
    (errnoOut : Outside a.caller.rsp below above (errnoAddr a.tp) 4)
    (keepScratch : ∀ x ∈ a.keep, NumDisjoint x (a.caller.rsp - BitVec.ofNat 64 1120, stackScratch))
    {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) (entry : OpenEntry.Entry inner)
    (clear : inner.args[22].get 1 = 0) :
    ∀ w, OpenEntry.Live inner true w → w[22] = inner.args[22] →
      HeapPre ((a.wrap inner).heap w) w ((a.wrap inner).heap w).call.mem := by
  intro w live df
  have here := fdopenHere h hb top cur r saved child
  have process : (OpenEntry.callMem inner true).currentProcess? = a.caller.mem.currentProcess? := by
    obtain ⟨b,initial⟩ := (save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
    have input : Fopen.input a.caller = {a.caller.mem with backing := b} := initial
    have same := (reply r (by rw [input]; exact cur)).2.2
    obtain ⟨b',spill⟩ := ((KeptBytes.store m (word v 4 - 8) Fopen.normPC).trans
      (KeptBytes.store (Fopen.spilled v m) (slot a.caller (6 : Fopen.Slot)) Fopen.childPC)).eq
    obtain ⟨b'',push⟩ := (save_kept inner (OpenEntry.callSpills inner true) inner.mem).eq
    change (save inner (OpenEntry.callSpills inner true) inner.mem).currentProcess? = _
    rw [push,child.mem]
    change (Fopen.childMem a.caller (Fopen.spilled v m)).currentProcess? = _
    rw [show Fopen.childMem a.caller (Fopen.spilled v m) = {m with backing:=b'} from spill]
    rw [input] at same
    exact same
  have sp : (⟨w, OpenEntry.callMem inner true⟩ : Call).rsp = a.caller.rsp - BitVec.ofNat 64 96 := by
    change word w 4 = _; rw [live.stack, Window.slot_eq inner child.sp]
    show a.caller.rsp - BitVec.ofNat 64 48 - BitVec.ofNat 64 48 = a.caller.rsp - BitVec.ofNat 64 96; bv_omega
  have pc := Fdopen.mallocPC entry live
  refine here.pre (d := ⟨w, OpenEntry.callMem inner true⟩) (k := 96) (depth := stackScratch)
    codeEq rfl sp (by unfold stackScratch; omega) top ⟨?_, ?_⟩ ?_ ?_ (sp ▸ rspAlign) errnoOut ?room ?_
  case room =>
    intro n eq _
    change some (word w 7).toNat = some n at eq
    have size : (word w 7).toNat = allocationBytes := by rw [live.di]; rfl
    obtain rfl := Option.some.inj eq
    intro proc limit present bound
    rw [size]
    exact room proc limit (process ▸ present) bound
  · change Readable _ (word w 4) 8; rw [show word w 4 = _ from sp]; exact here.window.readAt (by omega) (by omega)
  · change (memLoad (OpenEntry.callMem inner true) (word w 4) 64).toNat < _; rw [pc]; decide
  · change word w 53 = a.tp
    rw [← tpEq]
    exact (congrArg Prod.fst live.ctrl).trans (congrArg Prod.fst child.ctrl)
  · change w[22].get 1 = 0; rw [df]; exact clear
  · intro x hx; have := keepScratch x hx; rwa [show 96 + stackScratch = 1120 from rfl]

/-- **`Fdopen.Ready.start`**: the heap invariant at `__fdopen`'s malloc entry memory. -/
theorem fdopenStart (h : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp below above)
    (hb : 1120 ≤ below) (top : 8 ≤ above) {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    HeapInv a.E (OpenEntry.callMem inner true) a.H :=
  (fdopenHere h hb top cur r saved child).inv

end ProvableZdr.Llama2c.Calls

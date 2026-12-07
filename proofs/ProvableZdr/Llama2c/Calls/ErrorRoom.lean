import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre
import ProvableZdr.Llama2c.Calls.Layout
import ProvableZdr.Llama2c.Musl.Stdio.FopenRoom
import ProvableZdr.Llama2c.Calls.Code

/-!
# The errno geometry of a call, from a window and the thread's TLS facts

`__syscall_ret`'s error path (behind `fopen`'s `open` and `close`) reads the FS-base word, writes
two stack words below its entry and writes the 4-byte `errno` slot. With the FS-base word and the
`errno` slot numerically outside the caller's stack window (`Tls`), every such leaf reduces to
window arithmetic.

`Window.loadOut`: stores inside the window (`InWindow`) keep every load from a range outside it.
`slotsIn`: a call's slot spills are inside the window.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords ProvableZdr.Llama2c.Musl.Stdio

/-- The image's code lies below the user limit. -/
theorem codeLow : ∀ x ∈ image.code, x.1.toNat < Memory.userLimit := code_low

theorem Window.outApart {m rsp below above} (w : Window m rsp below above) {b : BitVec 64} {len : Nat}
    (out : Outside rsp below above b len) {x : Range} (hx : InWindow rsp below above x) : Apart m b len x.1 x.2 := by
  obtain ⟨k, hk, hn, e⟩ := hx
  rw [e]; apply Apart.symm
  exact w.apartOut hk hn out.1 (by have := w.low; rcases out.2 with h | h <;> omega)

/-- **Stores inside the window keep every load outside it.** -/
theorem Window.loadOut {m rsp below above} (w : Window m rsp below above) {m' : KernelData} {W : List Range}
    (fr : KeptBytes m m' W) (inside : ∀ x ∈ W, InWindow rsp below above x) {b : BitVec 64} {n : Nat}
    (out : Outside rsp below above b (n / 8)) : memLoad m' b n = memLoad m b n :=
  fr.load out.1 (fun x hx => w.outApart out (inside x hx))

/-- The spills of a call at the window's RSP are inside the window. -/
theorem slotsIn {rsp : BitVec 64} {below above n : Nat} (c : Call) (hc : c.rsp = rsp) (fits : 8 * n ≤ below)
    (top : 8 ≤ above) (xs : List (Fin (n+1) × BitVec 64)) : ∀ x ∈ ranges c xs, InWindow rsp below above x := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  have := y.1.isLt
  exact ⟨8 * y.1.val, by omega, by dsimp only; omega, by rw [← hc]; rfl⟩

/-- A store of a word at a piece of the window. -/
theorem storeIn {rsp : BitVec 64} {below above : Nat} {k : Nat} (hk : k ≤ below) (top : 8 ≤ above) :
    ∀ x ∈ [(rsp - BitVec.ofNat 64 k, 64 / 8)], InWindow rsp below above x := by
  intro x hx; obtain rfl := List.mem_singleton.mp hx; exact ⟨k, hk, by dsimp only; omega, rfl⟩

theorem inWindow_append {rsp below above} {W W' : List Range} (h : ∀ x ∈ W, InWindow rsp below above x)
    (h' : ∀ x ∈ W', InWindow rsp below above x) : ∀ x ∈ W ++ W', InWindow rsp below above x := by
  intro x hx; rcases List.mem_append.mp hx with a | a
  · exact h x a
  · exact h' x a

/-- **The thread's TLS facts** at a call: the FS-base word readable, the `errno` slot it names
writable, both numerically outside the window. -/
structure Tls (m : KernelData) (fs rsp : BitVec 64) (below above : Nat) : Prop where
  fsRead : Readable m fs 8
  fsOut : Outside rsp below above fs 8
  errnoWrite : Writable code m (Musl.errnoSlot m fs) 4
  errnoOut : Outside rsp below above (Musl.errnoSlot m fs) 4

/-- TLS facts survive stores inside the window. -/
theorem Tls.kept {m rsp below above fs} (w : Window m rsp below above) (t : Tls m fs rsp below above)
    {m' : KernelData} {W : List Range} (fr : KeptBytes m m' W) (inside : ∀ x ∈ W, InWindow rsp below above x) :
    Tls m' fs rsp below above := by
  have e : Musl.errnoSlot m' fs = Musl.errnoSlot m fs := by
    unfold Musl.errnoSlot; rw [w.loadOut fr inside t.fsOut]
  exact ⟨fr.readable t.fsRead, t.fsOut, e ▸ fr.writable t.errnoWrite, e ▸ t.errnoOut⟩

/-- `__syscall_ret`'s error geometry at a stack pointer `sp = rsp − k` inside the window. -/
theorem syscallRetOk {m rsp below above fs} (w : Window m rsp below above) (t : Tls m fs rsp below above)
    {k : Nat} (hk : k + 32 ≤ below) (top : 8 ≤ above) (u : Regs) (sp : word u 4 = rsp - BitVec.ofNat 64 k)
    (hfs : word u 53 = fs) : Musl.SyscallRetErrorOk image.code (u, m) := by
  have e16 : word u 4 - 16 = rsp - BitVec.ofNat 64 (k + 16) := by
    rw [sp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
  have e32 : word u 4 - 32 = rsp - BitVec.ofNat 64 (k + 32) := by
    rw [sp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
  change word u 4 = _ at sp
  change word u 53 = _ at hfs
  have fsA {k' : Nat} (hk' : k' ≤ below) : Apart m fs 8 (rsp - BitVec.ofNat 64 k') 8 :=
    w.outApart t.fsOut (x := (rsp - BitVec.ofNat 64 k', 8)) ⟨k', hk', by show 8 ≤ _; omega, rfl⟩
  refine ⟨codeLow, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Writable _ _ (word u 4 - 16) 8 ∧ Readable _ (word u 4 - 16) 8
    rw [e16]; exact ⟨w.writeAt (by omega) (by omega), w.readAt (by omega) (by omega)⟩
  · change Writable _ _ (word u 4 - 32) 8 ∧ Readable _ (word u 4 - 32) 8
    rw [e32]; exact ⟨w.writeAt (by omega) (by omega), w.readAt (by omega) (by omega)⟩
  · change Readable _ (word u 53) 8; rw [hfs]; exact t.fsRead
  · change Writable _ _ (Musl.errnoSlot _ (word u 53)) 4; rw [hfs]; exact t.errnoWrite
  · intro a ha x hx
    change a ∈ [word u 53, word u 4] at ha; change x ∈ [(word u 4 - 16, 8)] at hx
    rw [hfs, sp] at ha; rw [e16] at hx
    obtain rfl := List.mem_singleton.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact fsA (by omega)
    · exact w.apartAt (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro a ha x hx
    change a ∈ [word u 53, word u 4 - 16, word u 4] at ha; change x ∈ [(word u 4 - 32, 8)] at hx
    rw [e16, hfs, sp] at ha; rw [e32] at hx
    obtain rfl := List.mem_singleton.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact fsA (by omega)
    · exact w.apartAt (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact w.apartAt (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro a ha x hx
    change a ∈ [word u 4] at ha; change x ∈ [(Musl.errnoSlot m (word u 53), 4)] at hx
    rw [sp] at ha; rw [hfs] at hx
    obtain rfl := List.mem_singleton.mp ha; obtain rfl := List.mem_singleton.mp hx
    exact (w.outApart t.errnoOut (x := (rsp - BitVec.ofNat 64 k, 8)) ⟨k, by omega, by show 8 ≤ _; omega, rfl⟩).symm

/-- **`fopen`'s `ErrorRoom`** from a window of 120 bytes below the call's RSP and the TLS facts. -/
theorem errorRoom {c : Call} {below above : Nat} (w : Window c.mem c.rsp below above) (hb : 120 ≤ below)
    (top : 8 ≤ above) (t : Tls c.mem (word c.args 53) c.rsp below above) : Fopen.ErrorRoom c := by
  have fr1 := save_kept c (OpenEntry.requestSpills c) c.mem
  have fr2 := KeptBytes.store (Fopen.input c) (slot c (6 : Fopen.Slot)) Fopen.normPC
  have in1 := slotsIn (below := below) (above := above) c rfl (by omega) top (OpenEntry.requestSpills c)
  have in2 : ∀ x ∈ [(slot c (6 : Fopen.Slot), 64 / 8)], InWindow c.rsp below above x :=
    storeIn (k := 48) (by omega) top
  have fr := fr1.trans fr2
  have t' : Tls (Fopen.normalInput c) (word c.args 53) c.rsp below above := t.kept w fr (inWindow_append in1 in2)
  have w' : Window (Fopen.normalInput c) c.rsp below above := w.of_space fr.space
  have t1 : Tls (Fopen.input c) (word c.args 53) c.rsp below above := t.kept w fr1 in1
  have e : Musl.errnoSlot (Fopen.normalInput c) (word c.args 53) = Musl.errnoSlot (Fopen.input c) (word c.args 53) := by
    unfold Musl.errnoSlot; rw [(w.of_space fr1.space).loadOut fr2 in2 t1.fsOut]
  refine ⟨fun u sp fs => syscallRetOk w' t' (k := 48) (by omega) top u sp fs, fun i hi => ?_⟩
  rw [e]
  exact ((w.of_space fr1.space).outApart t1.errnoOut
    (x := (slot c i, 8)) ⟨8 * i.val, by omega, by show 8 ≤ _; omega, rfl⟩).symm

end ProvableZdr.Llama2c.Calls

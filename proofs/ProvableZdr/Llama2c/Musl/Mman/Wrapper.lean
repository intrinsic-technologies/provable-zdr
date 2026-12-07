import ProvableZdr.Llama2c.Basic.Common
import LinuxUserProofs.Musl.WrapperCompose

/-!
# What a raw-syscall wrapper's contract shares

`__mprotect` and `__mmap` make their call with their own `syscall`, then pass the result to
`__syscall_ret`. Their calls change the caller's address space, so the musl wrapper facts at the
entry (`WrapperEntry`) reach the continuation through the bytes the call leaves mapped as they
were (`MapsOn`), not through an unchanged address space.

- `MapsOn m k S`: the current address space of `k` maps every byte of `S` as `m`'s does; readable,
  writable, apart and injective ranges covered by `S` stay so, and so do the loads of a backing
  store that is the same.
- `tail_returned`: a pure run to the function's return, under the caller's frames, ends the
  contract's segment (`CallsEnd`) when its postcondition holds of the output and survives a timer
  expiry at the output store.
-/

namespace ProvableZdr.Llama2c.Musl.Mman

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c

/-! ## Bytes mapped as they were -/

/-- The current address space of `k` maps every byte of `S` as `m`'s does. -/
def MapsOn (m k : KernelData) (S : Nat → Prop) : Prop :=
  ∀ x, S x → (Memory.space k).mappingAt? x = (Memory.space m).mappingAt? x

/-- Every byte of a range belongs to `S`. -/
def Covers (S : Nat → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, S (a.toNat + i)

namespace MapsOn

variable {m k k' : KernelData} {S : Nat → Prop}

theorem of_space (h : Memory.space k = Memory.space m) : MapsOn m k S :=
  fun _ _ => by rw [h]

theorem trans (h : MapsOn m k S) (h' : MapsOn k k' S) : MapsOn m k' S :=
  fun x hx => (h' x hx).trans (h x hx)

theorem location (h : MapsOn m k S) {x : Nat} (hx : S x) :
    Memory.location (Memory.space k) x = Memory.location (Memory.space m) x := by
  simp only [Memory.location, AddressSpace.resolve, h x hx]

theorem accessible (h : MapsOn m k S) {access a n} (covered : Covers S a n)
    (ha : Accessible access m a n) : Accessible access k a n := by
  intro i hi
  rw [h _ (covered i hi)]
  exact ha i hi

theorem readable (h : MapsOn m k S) {a n} (covered : Covers S a n) (hr : Readable m a n) :
    Readable k a n :=
  ⟨hr.1, h.accessible covered hr.2⟩

theorem apart (h : MapsOn m k S) {a b : BitVec 64} {n n' : Nat}
    (la : a.toNat + n ≤ Memory.userLimit) (lb : b.toNat + n' ≤ Memory.userLimit)
    (ha : Covers S a n) (hb : Covers S b n') (hap : Apart m a n b n') : Apart k a n b n' := by
  intro i hi j hj cell
  have left := h.location (ha i hi)
  have right := h.location (hb j hj)
  rw [← toNat_add_ofNat la hi] at left
  rw [← toNat_add_ofNat lb hj] at right
  rw [left, right]
  exact hap i hi j hj cell

theorem writable (h : MapsOn m k S) {code a n}
    (text : ∀ x ∈ code, x.1.toNat + 1 ≤ Memory.userLimit ∧ Covers S x.1 1)
    (covered : Covers S a n) (hw : Writable code m a n) : Writable code k a n :=
  ⟨hw.1, h.accessible covered hw.2.1, fun x hx =>
    h.apart (text x hx).1 hw.1 (text x hx).2 covered (hw.2.2 x hx)⟩

theorem injective (h : MapsOn m k S) {T : Nat → Prop} (sub : ∀ x, T x → S x)
    (inj : Injective m T) : Injective k T := by
  intro x y hx hy ne cell
  rw [h.location (sub x hx), h.location (sub y hy)]
  exact inj x y hx hy ne cell

theorem load (h : MapsOn m k S) (backing : k.backing = m.backing) {a : BitVec 64} {n : Nat}
    (low : a.toNat + n / 8 ≤ Memory.userLimit) (covered : Covers S a (n / 8)) :
    memLoad k a n = memLoad m a n := by
  apply memLoad_congr
  intro i hi
  have atByte := toNat_add_ofNat low hi
  have lim : (a + BitVec.ofNat 64 i).toNat < Memory.userLimit := by omega
  rw [memByte_kernel _ _ lim, memByte_kernel _ _ lim, atByte]
  unfold Memory.byte
  rw [h.location (covered i hi), backing]

end MapsOn

theorem Covers.mono {S : Nat → Prop} {a : BitVec 64} {n : Nat} (h : Covers S a n)
    {b : BitVec 64} {n' : Nat} (lo : a.toNat ≤ b.toNat) (hi : b.toNat + n' ≤ a.toNat + n) :
    Covers S b n' :=
  fun i hi' => by
    have := h (b.toNat - a.toNat + i) (by omega)
    rwa [show a.toNat + (b.toNat - a.toNat + i) = b.toNat + i by omega] at this

/-! ## Stores, byte by byte -/

/-- **Stores, byte by byte, then timer expiries**: `m` is `m₀` with stores into the ranges `W`
(`KeptBytes`: the other bytes, the backing store's other cells and its next page kept), then timer
expiries. What a wrapper's own writes leave, at the precision a caller's byte frame and backing
store need (`Musl.CallsKeptApart` keeps only 8-byte loads). -/
def StoredThen (m₀ m : KernelData) (W : List Range) : Prop :=
  ∃ k, KeptBytes m₀ k W ∧ TimersExpired k m

/-- Every range of `W` lies inside a range of `A`. -/
def InRanges (W A : List Range) : Prop :=
  ∀ w ∈ W, ∃ a ∈ A, a.1.toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ a.1.toNat + a.2

theorem StoredThen.expiredKernel {m₀ m : KernelData} {W : List Range} (h : StoredThen m₀ m W)
    {file : OpenFileId} {opened : OpenFile} {state : Timerfd.State} {deadline : Deadline}
    (time : TimeState) (hf : m.openFiles.openFiles.get? file = some opened)
    (ht : opened.target = .timerfd state) (hd : state.timer = .armed deadline) :
    StoredThen m₀ (expiredKernel m file state deadline time) W := by
  obtain ⟨k, kb, times⟩ := h
  refine ⟨k, kb, ?_⟩
  clear kb
  induction times with
  | refl => exact .expire time hf ht hd (.refl _)
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih hf)

/-! ## The pure run to the return -/

section Tail

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type}
  {obs : KernelState → Decision → List α}

/-- **A pure run to the return ends the contract's segment.** From a thread `t` with no frames whose
pure run returns `o` within `B` steps, under the caller's frames `s`: if `o` meets the
postcondition with the calls `rs`, at every store an expiry reaches from it, the run is a segment
of budget `B` ending where the contract does. -/
theorem tail_returned {S : CallsSpec} {c : S.Ctx} {s : List (Frame KernelData)} {acc : List α}
    {rs : List (KernelState × Decision)} {t : Thread KernelData} {B : Nat}
    {o : CFG.Output Value KernelData Reg.count} (h : ExecWithin img B t o) (ht : t.stack = [])
    (loc : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body) (post : S.post c o rs)
    (kept : ∀ out : CFG.Output Value KernelData Reg.count,
      ExpiryKeeps (fun k => S.post c {out with store := k} rs)) :
    CallsSegment L tid obs (CallsEnd img S c s tid obs acc) B (acc ++ callsObserved obs rs)
      (t.withStack s) := by
  obtain ⟨n, u, hn, hs, hu⟩ := h
  obtain ⟨F, hF⟩ := Thread.step_func hu (by simp)
  have last : ¬u.index + 1 < (F.counts u.label).length := by
    intro inside
    rw [Thread.step_inside hF inside] at hu
    cases hadv : u.cursor.advance (dialect img.code) (F.counts u.label)[u.index] with
    | none => rw [hadv] at hu; cases hu
    | some c => rw [hadv] at hu; cases hu
  rw [Thread.step_last hF last] at hu
  obtain ⟨hus, hout⟩ := Thread.transfer_eq_done hu
  have path := hs.append s
  rw [ht, List.nil_append, hus, List.nil_append] at path
  have locEnd : ExpiryLocalImage img → ExpiryLocal img.code (u.withStack s).cursor.body :=
    fun hi => (stepsN_expiredKernel (th := t.withStack s) hi (loc hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1
  have ending := Musl.segment_returned (L := L) (tid := tid) (obs := obs) (acc := acc)
    (u := u.withStack s) (c := c) (rs := rs) hF last locEnd rfl hout post kept
  exact (CallsInvariant.steps (t := t.withStack s) loc path ending).mono (by omega)

end Tail

end ProvableZdr.Llama2c.Musl.Mman

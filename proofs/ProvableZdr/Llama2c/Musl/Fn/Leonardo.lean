import ProvableZdr.Llama2c.Img.Evals477
import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img


namespace Leonardo

set_option maxRecDepth 8192 in
private theorem lookup___qsort_r : image.func "__qsort_r" = some (Fn.__qsort_r.ir place___qsort_r) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__qsort_r.fn, place___qsort_r⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__qsort_r")) rfl

private noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__qsort_r", b, 0, ⟨v, body place___qsort_r, m⟩, s⟩

/-- Consecutive Leonardo numbers. The first two entries of musl's table both represent one record. -/
def pair : Nat → Nat × Nat
  | 0 => (1, 1)
  | n+1 => let (a, b) := pair n; (b, 1 + b + a)

/-- Entries 2 through 21 of the release table, scaled by sizeof(TokenIndex). -/
def tailValues : List (BitVec 64) := (List.range 20).map (fun i => BitVec.ofNat 64 (16 * (pair (i+1)).2))

def writeWords (m : KernelData) (p : BitVec 64) : List (BitVec 64) → KernelData
  | [] => m
  | x :: xs => writeWords (memStore m p x) (p+8) xs

private def checks (old last : BitVec 64) : List (BitVec 64) → Bool
  | [] => false
  | x :: xs => (x == 16 + last + old) &&
      if xs.isEmpty then decide (512000 ≤ x.toNat)
      else decide (x.toNat < 512000) && checks last x xs

theorem release_count : tailValues.length = 20 ∧ (pair 19).2 = 21891 ∧ (pair 20).2 = 35421 := by decide +kernel

private theorem reference : checks 16 16 tailValues = true := by decide +kernel

/-- Registers carried into the first sorting block, including the address of
the local table and both ends of the vocabulary array. -/
structure Ready (entry v : Regs) : Prop where
  stack : v[4] = entry[4]
  base : v[7] = entry[7]
  lastElement : word v 5 = word entry 7 + (512000 - 16)
  width : word v 14 = 16
  rbx : v[3] = entry[3]
  r12 : v[12] = entry[12]
  r13 : v[13] = entry[13]
  r15 : v[15] = entry[15]
  controls : savedControls v = savedControls entry
  df : v[22] = entry[22]

private structure At (entry v : Regs) (p old last : BitVec 64) : Prop where
  ptr : word v 2 = p
  lastWord : word v 0 = last
  oldWord : word v 8 = old
  width : word v 14 = 16
  bytes : word v 6 = 512000
  ready : Ready entry v

private theorem iteration (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    {entry : Regs} {p old last x : BitVec 64} (state : At entry v p old last) (write : Writable code m p 8)
    (value : 16 + last + old = x) :
    ∃ w, (block 2 Fn.__qsort_r.b2 v m s).blockStep image = .next
      (if x.toNat < 512000 then block 2 Fn.__qsort_r.b2 w (memStore m p x) s
       else block 3 Fn.__qsort_r.b3 w (memStore m p x) s) ∧ At entry w (p+8) last x := by
  obtain ⟨ptr, lw, ow, width, bytes, ready⟩ := state
  unfold word at ptr lw ow width bytes
  rw [Thread.blockStep_enter lookup___qsort_r, Fn.__qsort_r.b2_eval]
  dsimp only
  simp only [ptr, lw, ow, width, bytes, value, image_code, write, ↓reduceIte, Refine.cmpSpec_CF, decide_eq_true_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if x.toNat < 512000 then _ else _) = _ ∧ _
  by_cases h : x.toNat < 512000
  all_goals
    simp only [h, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func lookup___qsort_r,
      Fn.__qsort_r.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, rfl, rfl, rfl, width, bytes, ready.stack, ready.base, ready.lastElement, ready.width,
      ready.rbx, ready.r12, ready.r13, ready.r15, ready.controls, ready.df⟩

private theorem run (xs : List (BitVec 64)) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    {entry : Regs} {p old last} (state : At entry v p old last) (write : Writable code m p (8*xs.length))
    (good : checks old last xs = true) :
    ∃ w, StepsLe image (8*xs.length) (block 2 Fn.__qsort_r.b2 v m s) (block 3 Fn.__qsort_r.b3 w (writeWords m p xs) s) ∧ Ready entry w := by
  induction xs generalizing v m p old last with
  | nil => contradiction
  | cons x xs ih =>
    have size := write.1
    have wx : Writable code m p 8 := write.sub (by omega) (by simp at size ⊢; omega)
    have val : x = 16 + last + old := by
      unfold checks at good
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp good).1
    obtain ⟨u, step, nextState⟩ := iteration v m s state wx val.symm
    cases xs with
    | nil =>
      have end_ : 512000 ≤ x.toNat := by simpa [checks, val] using good
      rw [ite_eq_right (by omega)] at step
      exact ⟨u, StepsLe.blockAt lookup___qsort_r step (by decide : max 1 (Fn.__qsort_r.counts 2).length ≤ 8), nextState.ready⟩
    | cons y ys =>
      have rest : x.toNat < 512000 ∧ checks last x (y::ys) = true := by
        change ((x == 16 + last + old) && (decide (x.toNat < 512000) && checks last x (y::ys))) = true at good
        obtain ⟨_, hs⟩ := Bool.and_eq_true_iff.mp good
        exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1, (Bool.and_eq_true_iff.mp hs).2⟩
      rw [ite_eq_left rest.1] at step
      have addr := toNat_add_ofNat size (by simp <;> omega : 8 < 8 * (x :: y :: ys).length)
      change (p+8).toNat = p.toNat+8 at addr
      have wz : Writable code m (p+8) (8*(y::ys).length) := by
        apply write.sub <;> rw [addr] <;> (try simp only [List.length_cons]) <;> omega
      obtain ⟨w, rem, ready⟩ := ih u (memStore m p x) nextState ((KeptBytes.store m p x).writable wz) rest.2
      exact ⟨w, ((StepsLe.blockAt lookup___qsort_r step (by decide : max 1 (Fn.__qsort_r.counts 2).length ≤ 8)).trans rem).mono
        (by simp only [List.length_cons]; omega), ready⟩

/-- From the post-prologue block which seeds the table, through its last scaled
word. Only the first 176 of the allocated 768 table bytes are written. -/
theorem release_table (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (width : word v 2 = 16) (size : word v 6 = 512000)
    (write : Writable code m (word v 4 + 64) 176)
    (align : Nat.mod (word v 4 + 64).toNat 16 = 0) :
    let first := word v 4 + 64
    let seeded := memStore m first (BitVec.ofNat 128 (16 * 2^64 + 16))
    ∃ w, StepsLe image 172 (block 1 Fn.__qsort_r.b1 v m s)
      (block 3 Fn.__qsort_r.b3 w (writeWords seeded (word v 4 + 80) tailValues) s) ∧ Ready v w := by
  let first := word v 4 + 64
  let seeded := memStore m first (BitVec.ofNat 128 (16 * 2^64 + 16))
  have start : ∃ u, (block 1 Fn.__qsort_r.b1 v m s).blockStep image = .next (block 2 Fn.__qsort_r.b2 u seeded s) ∧
      At v u (word v 4 + 80) 16 16 := by
    have w : Writable code m first 16 := write.sub (Nat.le_refl _) (by unfold first; omega)
    have packed : punpcklSpec 64 (movdSpec 64 128 (16 : BitVec 64)) (movdSpec 64 128 (16 : BitVec 64)) =
        BitVec.ofNat 128 (16 * 2^64 + 16) := by decide +kernel
    unfold word at width
    rw [Thread.blockStep_enter lookup___qsort_r, Fn.__qsort_r.b1_eval]
    dsimp only
    simp only [width, packed, image_code]
    erw [ite_eq_left ⟨w, align⟩]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup___qsort_r, Fn.__qsort_r.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, size, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change word v 7 + (word v 6 - 16) = _
    rw [size]
  obtain ⟨u, step, state⟩ := start
  have addr : first + 16 = word v 4 + 80 := by unfold first; bv_omega
  have offset := toNat_add_ofNat write.1 (by decide : 16 < 176)
  change (first + 16).toNat = first.toNat + 16 at offset
  rw [addr] at offset
  have wt : Writable code m (word v 4 + 80) (8 * tailValues.length) := by
    rw [release_count.1]
    change Writable code m first 176 at write
    apply write.sub <;> omega
  obtain ⟨w, rest, ready⟩ := run tailValues u seeded s state ((KeptBytes.store m first _).writable wt) reference
  exact ⟨w, ((StepsLe.blockAt lookup___qsort_r step (by decide : max 1 (Fn.__qsort_r.counts 1).length ≤ 12)).trans rest).mono
    (by rw [release_count.1]; decide), ready⟩

end Leonardo
end ProvableZdr.Llama2c

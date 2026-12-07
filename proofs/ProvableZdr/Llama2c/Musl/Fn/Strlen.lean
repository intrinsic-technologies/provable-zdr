import ProvableZdr.Llama2c.Img.Evals345
import ProvableZdr.Llama2c.Img.Evals346
import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Musl.Fn.WordScan

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img


namespace Strlen

set_option maxRecDepth 8192 in
private theorem lookup_strlen : image.func "strlen" = some (Fn.strlen.ir place_strlen) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.strlen.fn, place_strlen⟩)
    (i := entries.findIdx (fun e => e.fn.name == "strlen")) rfl

private noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"strlen", b, 0, ⟨v, body place_strlen, m⟩, []⟩

def aligned (p : BitVec 64) : Prop := p.setWidth 8 &&& 7 = 0

private theorem aligned_iff (p : BitVec 64) : aligned p ↔ p.toNat % 8 = 0 := by
  unfold aligned
  rw [← BitVec.toNat_inj]
  change (p.toNat % 256 &&& (2^3-1)) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem aligned_next {p : BitVec 64} (h : aligned p) : aligned (p + 8) := by
  rw [aligned_iff] at h ⊢
  rw [BitVec.toNat_add]
  change Nat.mod ((p.toNat + 8) % (2 ^ 61 * 8)) 8 = 0
  exact (Nat.mod_mul_left_mod (p.toNat + 8) (2^61) 8).trans ((Nat.add_mod_right p.toNat 8).trans h)

/-- The final aligned load may include bytes after NUL. No byte of a later
word needs to be mapped. The result counts bytes before the first NUL. -/
structure Span (m : KernelData) (p : BitVec 64) (n : Nat) : Prop where
  byte : ∀ i ≤ n, Readable m (p + BitVec.ofNat 64 i) 1
  wide : ∀ i ≤ n, aligned (p + BitVec.ofNat 64 i) → Readable m (p + BitVec.ofNat 64 i) 8
  nonzero : ∀ i < n, memLoad m (p + BitVec.ofNat 64 i) 8 ≠ 0
  nul : memLoad m (p + BitVec.ofNat 64 n) 8 = 0

private theorem Span.skip {m p n} (h : Span m p n) (d : Nat) (hd : d ≤ n) :
    Span m (p + BitVec.ofNat 64 d) (n - d) := by
  have addr (i : Nat) : p + BitVec.ofNat 64 d + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (d + i) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨fun i hi => ?_, fun i hi a => ?_, fun i hi => ?_, ?_⟩
  · rw [addr]; exact h.byte _ (by omega)
  · rw [addr] at *; exact h.wide _ (by omega) a
  · rw [addr]; exact h.nonzero _ (by omega)
  · rw [addr, Nat.add_sub_of_le hd]; exact h.nul

def marker (x : BitVec 64) : BitVec 64 := (~~~x &&& (x + 0xfefefefefefefeff)) &&& 0x8080808080808080

private theorem Span.marker_zero {m p n} (h : Span m p n) :
    marker (memLoad m p 64) = 0 ↔ 8 ≤ n := by
  rw [show marker (memLoad m p 64) = 0 ↔ _ from WordScan.clear_iff (memLoad m p 64)]
  have byte (i : Nat) (hi : i < 8) :
      (memLoad m p 64).extractLsb' (8 * i) 8 = memLoad m (p + BitVec.ofNat 64 i) 8 := by
    simpa using extractLsb'_memLoad m p (n := 64) (8 * i) 8 (by omega) (by decide) (by omega)
  constructor
  · intro nz
    by_cases hn : 8 ≤ n
    · exact hn
    · have nn := nz n (by omega)
      rw [byte _ (by omega), h.nul] at nn
      contradiction
  · intro hn i hi
    rw [byte _ hi]
    exact h.nonzero _ (by omega)

structure Context extends Call where
  length : Nat

def spec : FnSpec KernelData where
  Ctx := Context
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Span m (word v 7) c.length
  post c o := c.Returns o ∧ o.store = c.mem ∧ word o.values 0 = BitVec.ofNat 64 c.length

private def Live (c : Context) (v : Regs) (p : BitVec 64) : Prop :=
  Keep c.args v ∧ word v 7 = word c.args 7 ∧ word v 0 = p

private def Masks (v : Regs) : Prop := word v 8 = 0xfefefefefefefeff ∧ word v 6 = 0x8080808080808080

private def Run (c : Context) (b : Nat) (body : Placement → Body KernelData) (v : Regs) (steps : Nat) :=
  ∃ o, ExecWithin image steps (block b body v c.mem) o ∧ spec.post c o

private theorem prior {c : Context} {b d : Nat} {src dst : Placement → Body KernelData}
    {v w : Regs} {n k : Nat} (cost : max 1 (Fn.strlen.counts b).length ≤ n)
    (step : (block b src v c.mem).blockStep image = .next (block d dst w c.mem))
    (run : Run c d dst w k) : Run c b src v (n + k) := by
  obtain ⟨o, h, post⟩ := run
  exact ⟨o, (StepsLe.blockAt lookup_strlen step cost).exec h, post⟩

private theorem Run.weaken {c b f v n k} (run : Run c b f v n) (h : n ≤ k) : Run c b f v k := by
  obtain ⟨o, r, post⟩ := run
  exact ⟨o, r.mono h, post⟩

local macro "localJump" : tactic =>
  `(tactic| simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_strlen, Fn.strlen.ir,
    Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some])

private theorem entryBlock (c : Context) :
    ∃ w, (block 0 Fn.strlen.b0 c.args c.mem).blockStep image = .next (block 2 Fn.strlen.b2 w c.mem) ∧
      Live c w (word c.args 7) := by
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b0_eval]
  localJump
  exact ⟨_, rfl, Keep.refl _, rfl, rfl⟩

private theorem advancePrefix {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p) :
    ∃ w, (block 1 Fn.strlen.b1 v c.mem).blockStep image = .next (block 2 Fn.strlen.b2 w c.mem) ∧
      Live c w (p + 1) := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b1_eval]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  change word v 0 + 1 = p + 1
  rw [ptr]

private theorem alignedPrefix {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p)
    (align : aligned p) :
    ∃ w, (block 2 Fn.strlen.b2 v c.mem).blockStep image = .next (block 5 Fn.strlen.b5 w c.mem) ∧
      Live c w p := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b2_eval]
  unfold word at ptr
  unfold aligned at align
  simp only [ptr, testFlags, Option.getD_some, beq_iff_eq, ite_eq_left align]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  exact ptr

private theorem unalignedPrefix {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p)
    (align : ¬ aligned p) :
    ∃ w, (block 2 Fn.strlen.b2 v c.mem).blockStep image = .next (block 3 Fn.strlen.b3 w c.mem) ∧
      Live c w p := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b2_eval]
  unfold word at ptr
  unfold aligned at align
  simp only [ptr, testFlags, Option.getD_some, beq_iff_eq, ite_eq_right align]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  exact ptr

private theorem prefixNonzero {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p)
    (read : Readable c.mem p 1) (byte : memLoad c.mem p 8 ≠ 0) :
    ∃ w, (block 3 Fn.strlen.b3 v c.mem).blockStep image = .next (block 1 Fn.strlen.b1 w c.mem) ∧
      Live c w p := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b3_eval]
  unfold word at ptr
  simp only [ptr, read, ↓reduceIte, cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne, ite_eq_left byte]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  exact ptr

private theorem prefixNul {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p)
    (read : Readable c.mem p 1) (byte : memLoad c.mem p 8 = 0) :
    ∃ w, (block 3 Fn.strlen.b3 v c.mem).blockStep image = .next (block 4 Fn.strlen.b4 w c.mem) ∧
      Live c w p := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b3_eval]
  unfold word at ptr
  simp only [ptr, read, ↓reduceIte, cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne, byte, ne_self_iff_false, ↓reduceIte]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  exact ptr

private theorem foundPrefix {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p) :
    ∃ w, (block 4 Fn.strlen.b4 v c.mem).blockStep image = .next (block 11 Fn.strlen.b11 w c.mem) ∧
      Live c w p := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b4_eval]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  exact ptr

private theorem loadMasks {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p) :
    ∃ w, (block 5 Fn.strlen.b5 v c.mem).blockStep image = .next (block 7 Fn.strlen.b7 w c.mem) ∧
      Live c w p ∧ Masks w := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b5_eval]
  localJump
  refine ⟨_, rfl, ⟨keep, base, ?_⟩, ?_⟩
  · exact ptr
  · exact ⟨rfl, rfl⟩

private theorem advanceWord {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p) (masks : Masks v) :
    ∃ w, (block 6 Fn.strlen.b6 v c.mem).blockStep image = .next (block 7 Fn.strlen.b7 w c.mem) ∧
      Live c w (p + 8) ∧ Masks w := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b6_eval]
  localJump
  refine ⟨_, rfl, ⟨keep, base, ?_⟩, ?_⟩
  · change word v 0 + 8 = p + 8
    rw [ptr]
  · exact masks

private theorem wordClear {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p) (masks : Masks v)
    (read : Readable c.mem p 8) (mark : marker (memLoad c.mem p 64) = 0) :
    ∃ w, (block 7 Fn.strlen.b7 v c.mem).blockStep image = .next (block 6 Fn.strlen.b6 w c.mem) ∧
      Live c w p ∧ Masks w := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b7_eval]
  unfold word at ptr
  obtain ⟨subtr, high⟩ := masks
  unfold word at subtr high
  unfold marker at mark
  simp only [ptr, read, ↓reduceIte, subtr, high, testFlags, Option.getD_some, beq_iff_eq, ite_eq_left mark]
  localJump
  refine ⟨_, rfl, ⟨keep, base, ?_⟩, ?_⟩
  · exact ptr
  · exact ⟨subtr, high⟩

private theorem wordMarked {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p) (masks : Masks v)
    (read : Readable c.mem p 8) (mark : marker (memLoad c.mem p 64) ≠ 0) :
    ∃ w, (block 7 Fn.strlen.b7 v c.mem).blockStep image = .next (block 8 Fn.strlen.b8 w c.mem) ∧
      Live c w p := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b7_eval]
  unfold word at ptr
  obtain ⟨subtr, high⟩ := masks
  unfold word at subtr high
  unfold marker at mark
  simp only [ptr, read, ↓reduceIte, subtr, high, testFlags, Option.getD_some, beq_iff_eq, ite_eq_right mark]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  exact ptr

private theorem beginTail {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p) :
    ∃ w, (block 8 Fn.strlen.b8 v c.mem).blockStep image = .next (block 10 Fn.strlen.b10 w c.mem) ∧
      Live c w p := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b8_eval]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  exact ptr

private theorem advanceTail {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p) :
    ∃ w, (block 9 Fn.strlen.b9 v c.mem).blockStep image = .next (block 10 Fn.strlen.b10 w c.mem) ∧
      Live c w (p + 1) := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b9_eval]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  change word v 0 + 1 = p + 1
  rw [ptr]

private theorem tailNonzero {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p)
    (read : Readable c.mem p 1) (byte : memLoad c.mem p 8 ≠ 0) :
    ∃ w, (block 10 Fn.strlen.b10 v c.mem).blockStep image = .next (block 9 Fn.strlen.b9 w c.mem) ∧
      Live c w p := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b10_eval]
  unfold word at ptr
  simp only [ptr, read, ↓reduceIte, cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne, ite_eq_left byte]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  exact ptr

private theorem tailNul {c : Context} {v : Regs} {p : BitVec 64} (h : Live c v p)
    (read : Readable c.mem p 1) (byte : memLoad c.mem p 8 = 0) :
    ∃ w, (block 10 Fn.strlen.b10 v c.mem).blockStep image = .next (block 11 Fn.strlen.b11 w c.mem) ∧
      Live c w p := by
  obtain ⟨keep, base, ptr⟩ := h
  rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b10_eval]
  unfold word at ptr
  simp only [ptr, read, ↓reduceIte, cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne, byte, ne_self_iff_false, ↓reduceIte]
  localJump
  refine ⟨_, rfl, keep, base, ?_⟩
  exact ptr

private theorem finish {c : Context} {v : Regs} {p : BitVec 64} (ret : c.Returnable)
    (h : Live c v p) (endPtr : p = word c.args 7 + BitVec.ofNat 64 c.length) :
    Run c 11 Fn.strlen.b11 v 2 := by
  obtain ⟨keep, base, ptr⟩ := h
  have read : Readable c.mem (v[4].get 64) 8 := by rw [keep.2.1]; exact ret.1
  have low : (memLoad c.mem (v[4].get 64) 64).toNat < Memory.userLimit := by rw [keep.2.1]; exact ret.2
  refine ⟨?_, ExecWithin.doneAt lookup_strlen ?step (by decide : (Fn.strlen.counts 11).length ≤ 2), ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup_strlen, Fn.strlen.b11_eval]
    simp only [read, low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  refine ⟨(leaf_returns keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1, rfl, ?_⟩
  change word v 0 - word v 7 = _
  rw [ptr, base, endPtr]; bv_omega

private theorem endAfter {c : Context} {p : BitVec 64} {n d : Nat} (hd : d ≤ n)
    (endPtr : p + BitVec.ofNat 64 n = word c.args 7 + BitVec.ofNat 64 c.length) :
    p + BitVec.ofNat 64 d + BitVec.ofNat 64 (n - d) = word c.args 7 + BitVec.ofNat 64 c.length := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hd, endPtr]

private theorem tailRun {c : Context} (ret : c.Returnable) {p : BitVec 64} {v : Regs} {n : Nat}
    (h : Live c v p) (span : Span c.mem p n)
    (endPtr : p + BitVec.ofNat 64 n = word c.args 7 + BitVec.ofNat 64 c.length) :
    Run c 10 Fn.strlen.b10 v (3 * n + 4) := by
  induction n generalizing p v with
  | zero =>
    obtain ⟨u, step, live⟩ := tailNul h (by simpa using span.byte 0 (by decide)) (by simpa using span.nul)
    exact prior (n := 2) (by decide) step (finish ret live (by simpa using endPtr))
  | succ n ih =>
    obtain ⟨u, step, live⟩ := tailNonzero h (by simpa using span.byte 0 (by omega))
      (by simpa using span.nonzero 0 (by omega))
    obtain ⟨w, next_, ready⟩ := advanceTail live
    have rest := ih ready (by simpa using span.skip 1 (by omega))
      (by simpa using endAfter (d := 1) (by omega) endPtr)
    exact (prior (n := 2) (by decide) step (prior (n := 1) (by decide) next_ rest)).weaken (by omega)

private theorem wordRun {c : Context} (ret : c.Returnable) {p : BitVec 64} {v : Regs} {n : Nat}
    (h : Live c v p) (span : Span c.mem p n) (masks : Masks v) (align : aligned p)
    (endPtr : p + BitVec.ofNat 64 n = word c.args 7 + BitVec.ofNat 64 c.length) :
    Run c 7 Fn.strlen.b7 v (3 * n + 11) := by
  induction n using Nat.strongRecOn generalizing p v with
  | ind n ih =>
    have read : Readable c.mem p 8 := by simpa using span.wide 0 (by omega) (by simpa using align)
    by_cases fits : 8 ≤ n
    · obtain ⟨u, step, live, m⟩ := wordClear h masks read (span.marker_zero.mpr fits)
      obtain ⟨w, next_, ready, m'⟩ := advanceWord live m
      have align' := aligned_next align
      have rest := ih (n - 8) (by omega) ready (span.skip 8 fits) m' align' (endAfter fits endPtr)
      exact (prior (n := 6) (by decide) step (prior (n := 1) (by decide) next_ rest)).weaken (by omega)
    · obtain ⟨u, step, live⟩ := wordMarked h masks read (fun z => fits (span.marker_zero.mp z))
      obtain ⟨w, next_, ready⟩ := beginTail live
      have rest := tailRun ret ready span endPtr
      exact (prior (n := 6) (by decide) step (prior (n := 1) (by decide) next_ rest)).weaken (by omega)

private theorem prefixRun {c : Context} (ret : c.Returnable) {p : BitVec 64} {v : Regs} {n : Nat}
    (h : Live c v p) (span : Span c.mem p n)
    (endPtr : p + BitVec.ofNat 64 n = word c.args 7 + BitVec.ofNat 64 c.length) :
    Run c 2 Fn.strlen.b2 v (5 * n + 16) := by
  induction n using Nat.strongRecOn generalizing p v with
  | ind n ih =>
    by_cases align : aligned p
    · obtain ⟨u, step, live⟩ := alignedPrefix h align
      obtain ⟨w, next_, ready, masks⟩ := loadMasks live
      have rest := wordRun ret ready span masks align endPtr
      exact (prior (n := 2) (by decide) step (prior (n := 3) (by decide) next_ rest)).weaken (by omega)
    · obtain ⟨u, step, live⟩ := unalignedPrefix h align
      have read : Readable c.mem p 1 := by simpa using span.byte 0 (by omega)
      cases n with
      | zero =>
        obtain ⟨w, cmp, ready⟩ := prefixNul live read (by simpa using span.nul)
        obtain ⟨z, jump, done_⟩ := foundPrefix ready
        have rest := finish ret done_ (by simpa using endPtr)
        exact (prior (n := 2) (by decide) step (prior (n := 2) (by decide) cmp
          (prior (n := 1) (by decide) jump rest))).weaken (by decide)
      | succ n =>
        obtain ⟨w, cmp, ready⟩ := prefixNonzero live read (by simpa using span.nonzero 0 (by omega))
        obtain ⟨z, jump, nextLive⟩ := advancePrefix ready
        have rest := ih n (by omega) nextLive (by simpa using span.skip 1 (by omega))
          (by simpa using endAfter (d := 1) (by omega) endPtr)
        exact (prior (n := 2) (by decide) step (prior (n := 2) (by decide) cmp
          (prior (n := 1) (by decide) jump rest))).weaken (by omega)

theorem within : SatisfiesWithin image "strlen" spec (fun c => 5 * c.length + 18) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, span⟩
  obtain ⟨u, step, live⟩ := entryBlock c
  have run := prefixRun ret live span rfl
  obtain ⟨o, exec, post⟩ := prior (n := 2) (by decide) step run
  refine ⟨_, o, ?_, exec.mono (by change 2 + (5 * c.length + 16) ≤ 5 * c.length + 18; omega), post⟩
  rw [Thread.enterFn_of_func lookup_strlen]; rfl

end Strlen
end ProvableZdr.Llama2c


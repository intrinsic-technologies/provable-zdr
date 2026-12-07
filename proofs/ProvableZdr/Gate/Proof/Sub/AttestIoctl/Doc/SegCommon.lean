import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Segments
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Exit
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Record
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKept
import ProvableZdr.Gate.Proof.ReceiveWeightsWord

/-! # Tools for the decode segments

Shared by `Seg1`..`Seg5` (`Doc/Segments.lean`), all between two decoder CALLs of `gate_phase`:
* `seg_from`: a data row anchored at the decoder's RETs (under `site :: ch`) gives `SegFrom`;
* `JccStep`, `jcc32_step`, `jcc8_step`, `jcc_fell`: a check row anchored at the `cmp`/`test`
  before a `jcc` whose target is off the row; PID 1's next own step after the anchor is the
  `jcc` (`SealSite.next_own`), and since PID 1 is still on the row it fell through;
* `little_get`, `load_of_word`, `word_of_load`, `byte_of_load`: words and bytes of PID 1's BSS
  read by a load at one state, related to `wordAt`/`gateByte` at another state through equal
  bytes (for any `n`, not only `n < 2^64`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase

namespace SegC

/-! ### The data row gives `SegFrom` -/

/-- A row anchored at the decoder RETs `rets` (single PCs under `site :: ch`), with no SYSCALL on
it, gives `SegFrom` from its `Since` at the current state. -/
theorem seg_from {r : Row} {site : Nat} {rets : List Nat}
    (anchors : r.anchors.all (fun p => decide (p.lo = p.hi) && decide (p.lo ∈ rets) &&
      decide (p.chain = site :: ch)) = true)
    (ret : r.returns = []) (off : NoSyscall r)
    {h s w} (inv : Invariant installed h s w) {val : X86.Syntax.Reg → BitVec 64}
    (since : r.Since h s val) {F : KernelState → Prop}
    (hF : ∀ {h0 e0 w0 rest i}, h = h0 ++ e0 :: rest → Invariant installed h0 e0.before w0 →
      e0.decision = .run i → Control.selected e0.before → e0.before.RIP.toNat ∈ rets →
      (∀ reg ∈ r.regs, val reg = e0.after.regValue reg) →
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte e0.after a) → F e0.after) :
    SegFrom site rets h F := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, bytes, stay, _⟩ := since
  obtain ⟨p, pm, lo, hi, chain⟩ := anchored_at ret anch
  have pa := List.all_eq_true.mp anchors p pm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at pa
  obtain ⟨⟨same, mem⟩, pch⟩ := pa
  have rip : e0.before.RIP.toNat = p.lo := by
    have : (ThreadContext.capture e0.before).RIP.toNat = p.lo := by omega
    exact this
  rw [← rip] at mem
  rw [pch] at chain
  exact ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, mem, chain,
    row_quiet' off (by rw [← eq]; exact inv) sel0 stay, hF eq inv0 dec sel0 mem regs bytes⟩

/-! ### Conditional jumps -/

/-- PID 1's step at the `jcc` at `pc` (condition `cc`, target `tgt`) keeps the kernel state, and
goes to `tgt` when the condition holds. -/
def JccStep (pc : Nat) (cc : BitVec 4) (tgt : Nat) : Prop :=
  ∀ {g t w' i u es}, Invariant installed g t w' → Control.selected t → t.RIP.toNat = pc →
    Engine.step P t (.run i) = .next u es →
    u.external = t.external ∧ (condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) = true → u.RIP.toNat = tgt)

theorem jcc32_step {pc : Nat} (cc : BitVec 4) (d : BitVec 32) {tgt : Nat}
    (lo : 0x400000 ≤ pc) (hi : pc < 0x407000)
    (checked : (JumpForm.jcc32 cc d).check (BitVec.ofNat 64 pc) = true)
    (target : ((JumpForm.jcc32 cc d).target (BitVec.ofNat 64 pc)).toNat = tgt) :
    JccStep pc cc tgt := by
  intro g t w' i u es inv sel ip st
  have ipB : t.RIP = BitVec.ofNat 64 pc :=
    BitVec.eq_of_toNat_eq (by change t.RIP.toNat = pc % 2^64; rw [ip, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨_, ext, _, rip⟩ := Receive.jumpForm_step_exact (.jcc32 cc d) inv.endpoint.refined.machine
    sel (by rw [ip]; exact lo) (by rw [ip]; exact hi) (by rw [ipB]; exact checked) st
  refine ⟨ext, fun c => ?_⟩
  have rip' : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS)
      then (JumpForm.jcc32 cc d).target t.RIP
      else BitVec.add t.RIP (BitVec.ofNat 64 (JumpForm.jcc32 cc d).length) := rip
  rw [if_pos c, ipB] at rip'
  rw [rip', target]

/-- The stay of a row, cut after a later edge `z` of its stretch. -/
theorem stay_cut {r : Row} {h2 : List Edge} {e2 : Edge} {rest2 mid rest' : List Edge} {z : Edge}
    (eqR : rest2 = mid ++ z :: rest')
    (stay : ∀ pre x post, rest2 = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h2 ++ e2 :: pre) ctx' p) :
    ∀ pre x post, rest' = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan ((h2 ++ e2 :: mid) ++ z :: pre) ctx' p := by
  intro pre x post e ctx' here re
  have st := stay (mid ++ z :: pre) x post (by rw [eqR, e]; simp) ctx' here re
  have e' : (h2 ++ e2 :: mid) ++ z :: pre = h2 ++ e2 :: (mid ++ z :: pre) := by simp
  rw [e']
  exact st

/-- **The jump fell through.** `e2` is a row's anchor step (PID 1 selected after it, at the `jcc`
at `pc`), the current state `s` is on the row but not at `pc`, and the jump target is off the row:
the jump's condition was false on the flags after `e2`. -/
theorem jcc_fell {r : Row} {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ r.live, onSpan h (ctxOf s) p)
    {h2 : List Edge} {e2 : Edge} {rest2 : List Edge} (eq : h = h2 ++ e2 :: rest2)
    (stay : ∀ pre x post, rest2 = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h2 ++ e2 :: pre) ctx' p)
    (selA : Control.selected e2.after) {pc : Nat} (ripA : e2.after.RIP.toNat = pc)
    (notS : s.RIP.toNat ≠ pc) {cc : BitVec 4} {tgt : Nat} (jump : JccStep pc cc tgt)
    (reachT : ReleasePC.reached tgt = true)
    (offT : (r.live ++ r.anchors).all
      (fun p => !(decide (p.lo ≤ tgt) && decide (tgt ≤ p.hi))) = true) :
    condHolds cc (StatusFlags.ofRFLAGS e2.after.RFLAGS) = false := by
  cases hc : condHolds cc (StatusFlags.ofRFLAGS e2.after.RFLAGS) with
  | false => rfl
  | true =>
    exfalso
    rcases SealSite.next_own (fun inv => parts_of_inv inv) inv rest2 eq
        (Control.activeContext selA.1 selA.2) with same | ⟨mid, z, rest', eqR, _, selZ, ⟨j, decZ⟩, capZ⟩
    · have c := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans same)
      have rr := congrArg ThreadContext.RIP c
      change s.RIP = e2.after.RIP at rr
      exact notS (by rw [rr]; exact ripA)
    · have split : h = (h2 ++ e2 :: mid) ++ z :: rest' := by rw [eq, eqR]; simp
      obtain ⟨_, invZ⟩ := inv_split inv split
      have stZ := anchor_step inv split decZ
      have ipZ : z.before.RIP = e2.after.RIP := congrArg ThreadContext.RIP capZ
      have flZ : z.before.RFLAGS = e2.after.RFLAGS := congrArg ThreadContext.RFLAGS capZ
      obtain ⟨extZ, tgtZ⟩ := jump invZ selZ (by rw [ipZ]; exact ripA) stZ
      have selZA := Key.selected_ext extZ selZ
      have tz := tgtZ (by rw [flZ]; exact hc)
      obtain ⟨p, mem, plo, phi⟩ := Key.after_on inv on split (stay_cut eqR stay) selZA
        (by rw [tz]; exact reachT)
      rw [tz] at plo phi
      have o := List.all_eq_true.mp offT p mem
      simp [plo, phi] at o

theorem cond3 (f : StatusFlags) : condHolds 3 f = !f.CF := by cases f; rfl
theorem cond4 (f : StatusFlags) : condHolds 4 f = f.ZF := by cases f; rfl
theorem cond5 (f : StatusFlags) : condHolds 5 f = !f.ZF := by cases f; rfl

theorem cmp_zf {n : Nat} (a b : BitVec n) : (cmpSpec a b).ZF = (a == b) := Receive.cmpSpec_zf a b
theorem cmp_cf {n : Nat} (x y : BitVec n) : (cmpSpec x y).CF = decide (x.toNat < y.toNat) := rfl

/-! ### Words and bytes -/

/-- Copy of `Receive.byteArray_toList_eq_data_toList` (private, `LoadSym`). -/
private theorem byteArray_toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  have go : ∀ k i r, i + k = b.size → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r hik
      have hge : ¬ (i < b.size) := by omega
      unfold ByteArray.toList.loop
      simp only [hge, ↓reduceIte]
      have hdrop : b.data.toList.drop i = [] :=
        List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hge)
      simp [hdrop]
    | succ k ih =>
      intro i r hik
      have hlt : i < b.size := by omega
      unfold ByteArray.toList.loop
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (b.get! i :: r) (by omega)]
      have hget : b.get! i = b.data.toList[i]'(by rw [Array.length_toList]; exact hlt) := by
        change b.data.getD i 0 = _
        simp [Array.getD, hlt, Array.getElem_toList]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget, ← List.drop_eq_getElem_cons]
  have h := go b.size 0 [] (by omega)
  simpa [ByteArray.toList] using h

/-- Copy of `Receive.littleBytes8_list` (private, `LoadSym`). -/
private theorem littleBytes8_list (n : Nat) :
    (littleBytes 8 n).data.toList =
      [UInt8.ofNat (n / 256 ^ 0 % 256), UInt8.ofNat (n / 256 ^ 1 % 256),
       UInt8.ofNat (n / 256 ^ 2 % 256), UInt8.ofNat (n / 256 ^ 3 % 256),
       UInt8.ofNat (n / 256 ^ 4 % 256), UInt8.ofNat (n / 256 ^ 5 % 256),
       UInt8.ofNat (n / 256 ^ 6 % 256), UInt8.ofNat (n / 256 ^ 7 % 256)] := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [littleBytes, octets, Hpke.be, Standards.SECG.ECC.Encoding.natToOctets,
    byteArray_toList_eq_data_toList, Array.toList_map, hr]

theorem little_size (n : Nat) : (littleBytes 8 n).size = 8 := by
  rw [show (littleBytes 8 n).size = (littleBytes 8 n).data.toList.length from Array.length_toList.symm,
    littleBytes8_list n]
  rfl

/-- The bytes of `littleBytes 8 n` are those of `n` as a 64-bit word, for every `n`. -/
theorem little_get (n : Nat) (k : Nat) (hk : k < 8) :
    (littleBytes 8 n).data[k]'(by
      rw [show (littleBytes 8 n).data.size = (littleBytes 8 n).size from rfl, little_size]; exact hk) =
      storedByte (BitVec.ofNat 64 n) k := by
  have hlt' : k < (littleBytes 8 n).data.toList.length := by rw [littleBytes8_list]; exact hk
  rw [← Array.getElem_toList hlt']
  have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [littleBytes8_list n, List.getElem_cons_zero, List.getElem_cons_succ, storedByte,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat _).toNat = (UInt8.ofNat _).toNat
    simp only [UInt8.toNat_ofNat', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMul, Nat.div_one]
    omega

/-- A word at `a` in PID 1's BSS, loaded at `t` whose bytes there are those of `u`. -/
theorem load_of_word {h t} (m : Control.MachineControl h t) (sel : Control.selected t)
    {a n : Nat} (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728) {u : KernelState} (w : wordAt u a n)
    (same : ∀ j < 8, Control.gateByte t (a + j) = Control.gateByte u (a + j)) :
    memLoad t.external (BitVec.ofNat 64 a) 64 = BitVec.ofNat 64 n := by
  have ta : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply storedByte_injective rfl
  intro j hj
  have mine := Receive.weights_bss_word_byte m sel (BitVec.ofNat 64 a)
    (memLoad t.external (BitVec.ofNat 64 a) 64) rfl j hj (by rw [ta]; omega) (by rw [ta]; omega)
  have g := Receive.gateByte_of_bytesAt w j (by rw [little_size]; omega)
  rw [little_get n j (by omega)] at g
  rw [ta, same j (by omega), g] at mine
  exact (Option.some.inj mine).symm

/-- A word loaded at `t` is the word at `u` when the bytes there are equal (`u` needs no machine
facts). -/
theorem word_of_load {h t} (m : Control.MachineControl h t) (sel : Control.selected t)
    {a n : Nat} (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728)
    (load : memLoad t.external (BitVec.ofNat 64 a) 64 = BitVec.ofNat 64 n) {u : KernelState}
    (same : ∀ j < 8, Control.gateByte u (a + j) = Control.gateByte t (a + j)) :
    wordAt u a n := by
  have ta : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have wt : wordAt t a n := by
    apply Receive.bytesAt_of_gateBytes m sel
    intro i
    have hi8 : i.val < 8 := Nat.lt_of_lt_of_eq i.isLt (little_size n)
    have b := Receive.weights_bss_word_byte m sel (BitVec.ofNat 64 a) _ load i.val hi8
      (by rw [ta]; omega) (by rw [ta]; omega)
    rw [ta] at b
    rw [b, little_get n i.val hi8]
  exact SealSite.bytesAt_of_same wt (by rw [little_size]; decide)
    (fun k hk => same k (by rw [little_size] at hk; exact hk))

/-- A byte loaded at `t`. -/
theorem byte_of_load {h t} (m : Control.MachineControl h t) (sel : Control.selected t)
    {a : Nat} (lo : 0x408000 ≤ a) (hi : a + 1 ≤ 0x554728) :
    Control.gateByte t a = some (UInt8.ofNat (memLoad t.external (BitVec.ofNat 64 a) 8).toNat) := by
  have ta : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have b := Receive.weights_bss_word_byte m sel (BitVec.ofNat 64 a)
    (memLoad t.external (BitVec.ofNat 64 a) 8) rfl 0 (by decide) (by rw [ta]; omega)
    (by rw [ta]; omega)
  rw [ta, Nat.add_zero] at b
  rw [b]
  simp [storedByte]

/-- A byte that is not `1` as a loaded 8-bit word. -/
theorem byte_ne_one {v : BitVec 8} (ne : v ≠ 1) : UInt8.ofNat v.toNat ≠ 1 := by
  intro e
  apply ne
  apply BitVec.eq_of_toNat_eq
  have := congrArg UInt8.toNat e
  change v.toNat % 256 = 1 at this
  have lt := v.isLt
  change v.toNat = 1
  omega

end SegC
end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc

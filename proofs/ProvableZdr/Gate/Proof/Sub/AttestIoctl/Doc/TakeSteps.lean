import ProvableZdr.Gate.Census.Rows.F406010
import ProvableZdr.Gate.Census.Rows.F405e70
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W406010
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W405e70
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R406010
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R405e70
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderHead
import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.LegCore
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DecSolo

/-! # `Dec::take` (`0x406010`): the body, one step at a time

`take(n)` reads `len` and `pos` from `Dec` (`rsi`), and either stores `None` (byte `1` at
`o+8`, word `0` at `o`, RET `0x40602e`), or panics (`pos + n` overflows or passes `len`: CALL
`slice_index_fail` at `0x406055`), or advances `Dec.pos` to `pos + n` and stores the slice
`(buf + pos, n)` at `o` (RET `0x40604a`).

The body fact `TBody s (snap t)` (`s` the CALL state) is on `snap t`, the part of a state a
PID-1 view keeps (`RIP`, registers, flags, PID 1's bytes), so a peer step keeps it (`snap_of_view`).
At each position `TPos`: the callee-saved registers, `rdi rsi rdx` until the panic path, and for
every argument tuple with `TOk s o d b raw pos n` the position's facts (`TPos.holds`): bytes as at
the CALL outside the CALL's return slot (`Slot`) and what has been stored, and the loaded values.

`take_step` is one PID-1 step that is not a RET (`Take.lean` has the CALL edge and the RET). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Take
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess X86.Helpers CallSetup
open ProvableZdr.Gate.Proof.AttestEnc CryptoBridge
open Census.F406010 Sub.Kept.RegRows.R406010 WriteCensus.W406010

/-! ### Words -/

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
      have hdrop : b.data.toList.drop i = [] := List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hge)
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

theorem littleBytes8_size (n : Nat) : (littleBytes 8 n).size = 8 := by
  rw [show (littleBytes 8 n).size = (littleBytes 8 n).data.toList.length from Array.length_toList.symm,
    littleBytes8_list n]
  rfl

/-- Copy of `Receive.littleBytes8_get` (private, `LoadSym`). -/
private theorem littleBytes8_get (n : Nat) (k : Nat) (hk : k < 8) (hlt : n < 2 ^ 64) :
    (littleBytes 8 n).data[k]'(by rw [show (littleBytes 8 n).data.size = (littleBytes 8 n).size from rfl, littleBytes8_size]; exact hk) =
      storedByte (BitVec.ofNat 64 n) k := by
  have hlt' : k < (littleBytes 8 n).data.toList.length := by rw [littleBytes8_list]; exact hk
  rw [← Array.getElem_toList hlt']
  have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [littleBytes8_list n, List.getElem_cons_zero, List.getElem_cons_succ, storedByte,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat _).toNat = (UInt8.ofNat _).toNat
    simp

theorem attest_of_word {s : KernelState} {a n : Nat} (lt : n < 2 ^ 64) (w : wordAt s a n) :
    AttestWord s a (BitVec.ofNat 64 n) := by
  intro j hj
  have g := Receive.gateByte_of_bytesAt w j (by rw [littleBytes8_size]; exact hj)
  rw [littleBytes8_get n j hj lt] at g
  exact g

theorem word_of_attest {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    {a n : Nat} (lt : n < 2 ^ 64) (w : AttestWord s a (BitVec.ofNat 64 n)) : wordAt s a n :=
  Receive.wordAt_of_gateBytes m sel lt (fun k => w k.val k.isLt)

/-- Bytes read through equal bytes. -/
theorem bytesAt_of_same {h t s} (m : Control.MachineControl h t) (sel : Control.selected t)
    {a : Nat} {bs : ByteArray} (src : bytesAt s a bs)
    (same : ∀ j < bs.size, Control.gateByte t (a + j) = Control.gateByte s (a + j)) :
    bytesAt t a bs :=
  Receive.bytesAt_of_gateBytes m sel fun i =>
    (same i.val i.isLt).trans (Receive.gateByte_of_bytesAt src i.val i.isLt)

theorem word_of_same {h t s} (m : Control.MachineControl h t) (sel : Control.selected t)
    {a v : Nat} (src : wordAt s a v)
    (same : ∀ j < 8, Control.gateByte t (a + j) = Control.gateByte s (a + j)) : wordAt t a v :=
  bytesAt_of_same m sel src fun j hj => same j (by rw [littleBytes8_size] at hj; exact hj)

/-- `bytesAt` reads only the kernel data. -/
theorem bytesAt_of_ext {t u : KernelState} (e : u.external = t.external) {a : Nat} {bs : ByteArray}
    (src : bytesAt t a bs) : bytesAt u a bs := by
  unfold bytesAt memory at *
  rw [e]
  exact src

/-- No byte at or above `2^47` is PID 1's. -/
theorem gateByte_high (s : KernelState) {a : Nat} (high : 2 ^ 47 ≤ a) : Control.gateByte s a = none := by
  have user : AddressSpace.isUserAddress a = false := by
    unfold AddressSpace.isUserAddress AddressSpace.userAddressLimit BackingStore.pageSize
    exact decide_eq_false (by omega)
  unfold Control.gateByte
  cases h1 : s.external.task? pid1 with
  | none => simp
  | some t => simp [user]

theorem addr_toNat {x : BitVec 64} {a : Nat} (k : Nat) (hx : x.toNat = a) (hk : a + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = a + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hx, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt hk

theorem ofNat_toNat {n : Nat} (lt : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

theorem sub_ofNat {a b : Nat} (le : b ≤ a) (lt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, ofNat_toNat lt, ofNat_toNat (by omega), ofNat_toNat (by omega)]
  omega

theorem add_ofNat {a b : Nat} : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem condHolds_6 (f : StatusFlags) : condHolds 6 f = (f.CF || f.ZF) := by
  cases f; rfl

theorem or_decide (a b : Nat) : (decide (a < b) || decide (a = b)) = decide (a ≤ b) := by
  by_cases h1 : a < b
  · simp [h1, Nat.le_of_lt h1]
  · by_cases h2 : a = b
    · simp [h2]
    · simp only [h1, h2, decide_false, Bool.or_false]
      exact (decide_eq_false (by omega)).symm

/-! ### What a step reads and writes -/

/-- The view of a state the body fact reads. -/
structure Snap where
  rip : BitVec 64
  reg : X86.Syntax.Reg → BitVec 64
  flags : StatusFlags
  mem : Nat → Option UInt8

def snap (t : KernelState) : Snap :=
  ⟨t.RIP, fun r => t.regValue r, StatusFlags.ofRFLAGS t.RFLAGS, Control.gateByte t⟩

theorem snap_of_view {t u : KernelState} (v : SameProcessView t u) : snap u = snap t := by
  have rip : u.RIP = t.RIP := (congrArg (fun x : KernelState => x.RIP) v.cpu).trans rfl
  have flg : u.RFLAGS = t.RFLAGS := (congrArg (fun x : KernelState => x.RFLAGS) v.cpu).trans rfl
  have rg : (fun r => u.regValue r) = fun r => t.regValue r :=
    funext fun r => (congrArg (fun k : KernelState => k.regValue r) v.cpu).trans rfl
  have mem : Control.gateByte u = Control.gateByte t := funext (gateByte_of_view v)
  unfold snap
  rw [rip, flg, rg, mem]

def calleeRegs : List X86.Syntax.Reg := [.rbx, .rbp, .r12, .r13, .r14, .r15]

theorem keepRegs {s t u : KernelState} {assigned : List X86.Syntax.Reg}
    (regs : ∀ r, r ∉ assigned → u.regValue r = t.regValue r)
    (apart : ∀ r ∈ calleeRegs, r ∉ assigned)
    (old : ∀ r ∈ calleeRegs, t.regValue r = s.regValue r) :
    ∀ r ∈ calleeRegs, (snap u).reg r = s.regValue r :=
  fun r mem => (regs r (apart r mem)).trans (old r mem)

/-- The argument registers, unchanged. -/
def Args3 (s : KernelState) (x : Snap) : Prop :=
  x.reg .rdi = s.regValue .rdi ∧ x.reg .rsi = s.regValue .rsi ∧ x.reg .rdx = s.regValue .rdx

theorem keep3 {s t u : KernelState} {assigned : List X86.Syntax.Reg}
    (regs : ∀ r, r ∉ assigned → u.regValue r = t.regValue r)
    (h1 : X86.Syntax.Reg.rdi ∉ assigned) (h2 : X86.Syntax.Reg.rsi ∉ assigned)
    (h3 : X86.Syntax.Reg.rdx ∉ assigned) (old : Args3 s (snap t)) : Args3 s (snap u) :=
  ⟨(regs _ h1).trans old.1, (regs _ h2).trans old.2.1, (regs _ h3).trans old.2.2⟩

/-- The CALL's return-address slot. -/
def Slot (s : KernelState) (a : Nat) : Prop := ∃ j < 8, a = (pushAddr s + BitVec.ofNat 64 j).toNat

theorem pushAddr_eq (s : KernelState) : pushAddr s = s.regValue .rsp - 8 := by
  unfold pushAddr stackPtr; rfl

theorem not_slot {s : KernelState} {a : Nat} (lo : (s.regValue .rsp).toNat ≤ a) (hi : a + 8 < 2 ^ 64) :
    ¬ Slot s a := by
  rintro ⟨j, hj, rfl⟩
  rw [pushAddr_eq] at lo hi
  have := (s.regValue .rsp).isLt
  have e8 : (8 : BitVec 64).toNat = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, e8, Nat.reducePow] at lo hi
  rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at lo hi
  omega

/-- A slot byte is in the stack window `[rsp - k, rsp)` or not PID 1's. -/
theorem slot_window {s : KernelState} {a k : Nat} (hk : 8 ≤ k) (slot : Slot s a) :
    ((s.regValue .rsp).toNat - k ≤ a ∧ a < (s.regValue .rsp).toNat) ∨ 2 ^ 47 ≤ a := by
  obtain ⟨j, hj, rfl⟩ := slot
  rw [pushAddr_eq]
  have := (s.regValue .rsp).isLt
  have e8 : (8 : BitVec 64).toNat = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, e8, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  omega

/-- A `regDisp` store's bytes. -/
theorem regDisp_in {t : KernelState} {k : Fin 16} {r : X86.Syntax.Reg} {disp : BitVec 64}
    {w base dn a : Nat} (gk : WriteCensus.gpr64 t k = t.regValue r) (hb : (t.regValue r).toNat = base)
    (hd : disp.toNat = dn) (room : base + dn + w ≤ 2 ^ 64)
    (hw : (WriteCensus.WriteKind.regDisp k disp w).MayWrite t a) :
    base + dn ≤ a ∧ a < base + dn + w := by
  obtain ⟨j, hj, rfl⟩ := hw
  rw [gk, BitVec.toNat_add, BitVec.toNat_add, hb, hd, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show base + dn < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base + dn + j < 2 ^ 64 by omega)]
  omega

/-! ### The body fact -/

/-- The arguments of `take` at the CALL (output `o`, `Dec` at `d`, reply `raw` at `b`, `pos`,
`n`), with the separation the stores need. -/
structure TOk (s : KernelState) (o d b : Nat) (raw : ByteArray) (pos n : Nat) : Prop where
  rdi : (s.regValue .rdi).toNat = o
  rsi : (s.regValue .rsi).toNat = d
  rdx : s.regValue .rdx = BitVec.ofNat 64 n
  small : n ≤ 8
  dec : DecAt s d b raw pos
  inside : pos ≤ raw.size
  spD : (s.regValue .rsp).toNat ≤ d
  spB : (s.regValue .rsp).toNat ≤ b
  oLo : 0x408000 ≤ o
  oHi : o + 0x10 ≤ 0x554728
  dLo : 0x408000 ≤ d
  dHi : d + 0x20 ≤ 0x554728
  bHi : b + raw.size ≤ 0x554728
  od : o + 0x10 ≤ d ∨ d + 0x20 ≤ o
  bo : b + raw.size ≤ o ∨ o + 0x10 ≤ b
  bd : b + raw.size ≤ d ∨ d + 0x20 ≤ b

theorem TOk.len_lt {s o d b raw pos n} (ok : TOk s o d b raw pos n) : raw.size < 2 ^ 64 := by
  have := ok.bHi; omega

theorem TOk.pos_lt {s o d b raw pos n} (ok : TOk s o d b raw pos n) : pos < 2 ^ 64 := by
  have := ok.bHi; have := ok.inside; omega

theorem TOk.b_lt {s o d b raw pos n} (ok : TOk s o d b raw pos n) : b < 2 ^ 64 := by
  have := ok.bHi; omega

def InO (o a : Nat) : Prop := o ≤ a ∧ a < o + 0x10
def InP (d a : Nat) : Prop := d + 0x10 ≤ a ∧ a < d + 0x18

/-- Bytes as at the CALL, outside the return slot. -/
def M0 (s : KernelState) (x : Snap) : Prop := ∀ a, ¬ Slot s a → x.mem a = Control.gateByte s a
/-- ... and outside the output. -/
def MO (s : KernelState) (o : Nat) (x : Snap) : Prop :=
  ∀ a, ¬ Slot s a → ¬ InO o a → x.mem a = Control.gateByte s a
/-- ... and outside `Dec.pos`. -/
def M1 (s : KernelState) (d : Nat) (x : Snap) : Prop :=
  ∀ a, ¬ Slot s a → ¬ InP d a → x.mem a = Control.gateByte s a
/-- ... outside both. -/
def M2 (s : KernelState) (o d : Nat) (x : Snap) : Prop :=
  ∀ a, ¬ Slot s a → ¬ InO o a → ¬ InP d a → x.mem a = Control.gateByte s a

def SWord (x : Snap) (a : Nat) (v : BitVec 64) : Prop := ∀ j < 8, x.mem (a + j) = some (storedByte v j)

/-- The positions of `take`. -/
inductive TPos where
  | p10 | p14 | p18 | p1b | p1e | p21 | p23 | p27 | p2e | p2f | p32 | p35 | p37 | p3a | p3c | p3f
  | p43 | p46 | p4a | p4b | p4c | p4f | p52 | p55

def TPos.pc : TPos → BitVec 64
  | .p10 => 0x406010 | .p14 => 0x406014 | .p18 => 0x406018 | .p1b => 0x40601b
  | .p1e => 0x40601e | .p21 => 0x406021 | .p23 => 0x406023 | .p27 => 0x406027
  | .p2e => 0x40602e | .p2f => 0x40602f | .p32 => 0x406032 | .p35 => 0x406035
  | .p37 => 0x406037 | .p3a => 0x40603a | .p3c => 0x40603c | .p3f => 0x40603f
  | .p43 => 0x406043 | .p46 => 0x406046 | .p4a => 0x40604a | .p4b => 0x40604b
  | .p4c => 0x40604c | .p4f => 0x40604f | .p52 => 0x406052 | .p55 => 0x406055

/-- `rdi rsi rdx` are the CALL's (all but the panic call's argument moves). -/
def TPos.early : TPos → Bool
  | .p4c | .p4f | .p52 | .p55 => false
  | _ => true

/-- The facts at each position, for one argument tuple. -/
def TPos.holds (s : KernelState) (o d b : Nat) (raw : ByteArray) (pos n : Nat) : TPos → Snap → Prop
  | .p10, x => M0 s x
  | .p14, x => M0 s x ∧ x.reg .rcx = BitVec.ofNat 64 raw.size
  | .p18, x => M0 s x ∧ x.reg .rcx = BitVec.ofNat 64 raw.size ∧ x.reg .rax = BitVec.ofNat 64 pos
  | .p1b, x => M0 s x ∧ x.reg .rcx = BitVec.ofNat 64 raw.size ∧
      x.reg .rax = BitVec.ofNat 64 pos ∧ x.reg .r8 = BitVec.ofNat 64 raw.size
  | .p1e, x => M0 s x ∧ x.reg .rcx = BitVec.ofNat 64 raw.size ∧
      x.reg .rax = BitVec.ofNat 64 pos ∧ x.reg .r8 = BitVec.ofNat 64 (raw.size - pos)
  | .p21, x => M0 s x ∧ x.reg .rcx = BitVec.ofNat 64 raw.size ∧
      x.reg .rax = BitVec.ofNat 64 pos ∧ condHolds 6 x.flags = decide (n ≤ raw.size - pos)
  | .p23, x => M0 s x
  | .p27, x => MO s o x
  | .p2e, x => MO s o x ∧ SWord x o 0
  | .p2f, x => M0 s x ∧ x.reg .rcx = BitVec.ofNat 64 raw.size ∧
      x.reg .rax = BitVec.ofNat 64 pos ∧ n ≤ raw.size - pos
  | .p32, x => M0 s x ∧ x.reg .rcx = BitVec.ofNat 64 raw.size ∧
      x.reg .rax = BitVec.ofNat 64 pos ∧ x.reg .r8 = BitVec.ofNat 64 pos ∧
      n ≤ raw.size - pos
  | .p35, x => M0 s x ∧ x.reg .rcx = BitVec.ofNat 64 raw.size ∧
      x.reg .rax = BitVec.ofNat 64 pos ∧ x.reg .r8 = BitVec.ofNat 64 (pos + n) ∧
      pos + n ≤ raw.size ∧ condHolds 2 x.flags = false
  | .p37, x => M0 s x ∧ x.reg .rcx = BitVec.ofNat 64 raw.size ∧
      x.reg .rax = BitVec.ofNat 64 pos ∧ x.reg .r8 = BitVec.ofNat 64 (pos + n) ∧
      pos + n ≤ raw.size
  | .p3a, x => M0 s x ∧ x.reg .rax = BitVec.ofNat 64 pos ∧
      x.reg .r8 = BitVec.ofNat 64 (pos + n) ∧ pos + n ≤ raw.size ∧
      condHolds 7 x.flags = false
  | .p3c, x => M0 s x ∧ x.reg .rax = BitVec.ofNat 64 pos ∧
      x.reg .r8 = BitVec.ofNat 64 (pos + n) ∧ pos + n ≤ raw.size
  | .p3f, x => M0 s x ∧ x.reg .rax = BitVec.ofNat 64 (b + pos) ∧
      x.reg .r8 = BitVec.ofNat 64 (pos + n) ∧ pos + n ≤ raw.size
  | .p43, x => M1 s d x ∧ SWord x (d + 0x10) (BitVec.ofNat 64 (pos + n)) ∧
      x.reg .rax = BitVec.ofNat 64 (b + pos) ∧ pos + n ≤ raw.size
  | .p46, x => M2 s o d x ∧ SWord x (d + 0x10) (BitVec.ofNat 64 (pos + n)) ∧
      SWord x o (BitVec.ofNat 64 (b + pos)) ∧ pos + n ≤ raw.size
  | .p4a, x => M2 s o d x ∧ SWord x (d + 0x10) (BitVec.ofNat 64 (pos + n)) ∧
      SWord x o (BitVec.ofNat 64 (b + pos)) ∧ SWord x (o + 8) (BitVec.ofNat 64 n) ∧
      pos + n ≤ raw.size
  | _, _ => True

/-- **The body fact** of `take` entered from the CALL state `s`. -/
def TBody (s : KernelState) (x : Snap) : Prop :=
  ∃ p : TPos, x.rip = p.pc ∧ (∀ r ∈ calleeRegs, x.reg r = s.regValue r) ∧
    (p.early = true → Args3 s x) ∧ ∀ o d b raw pos n, TOk s o d b raw pos n → p.holds s o d b raw pos n x

theorem TPos.dec (p : TPos) : DecPC p.pc.toNat = true := by
  cases p <;> decide

def takeRets : List Nat := [0x40602e, 0x40604a]

/-! ### Loads -/

theorem load_dec {h s t} (m : Control.MachineControl h t) (sel : Control.selected t) {o d b raw pos n}
    (ok : TOk s o d b raw pos n) (m0 : M0 s (snap t)) (rsi : t.regValue .rsi = s.regValue .rsi) {k v : Nat}
    (hk : k + 8 ≤ 0x20) (word : wordAt s (d + k) v) (lt : v < 2 ^ 64) :
    memLoad t.external (t.regValue .rsi + BitVec.ofNat 64 k) 64 = BitVec.ofNat 64 v := by
  have dHi := ok.dHi
  have dLo := ok.dLo
  have spD := ok.spD
  have addr : (t.regValue .rsi + BitVec.ofNat 64 k).toNat = d + k := by
    rw [rsi]; exact addr_toNat k ok.rsi (by omega)
  apply AttestWord.memLoad_eq m sel _ (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr]
  intro j hj
  exact (m0 _ (not_slot (by omega) (by omega))).trans (attest_of_word lt word j hj)

/-- A 64-bit store's word, read back. -/
theorem store_word {u : KernelState} {g} (mu : Control.MachineControl g u) (selU : Control.selected u)
    {r v : BitVec 64} {a : Nat} (w : memLoad u.external r 64 = v) (addr : r.toNat = a)
    (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728) : SWord (snap u) a v := by
  have aw := AttestWord.of_memLoad mu selU w (by rw [addr]; exact lo) (by rw [addr]; exact hi)
  rw [addr] at aw
  exact aw

theorem rdi_toNat {s t : KernelState} {o d b raw pos n} (ok : TOk s o d b raw pos n) (early : Args3 s (snap t)) :
    (t.regValue .rdi).toNat = o := by
  rw [show t.regValue .rdi = s.regValue .rdi from early.1]; exact ok.rdi

theorem rsi_toNat {s t : KernelState} {o d b raw pos n} (ok : TOk s o d b raw pos n) (early : Args3 s (snap t)) :
    (t.regValue .rsi).toNat = d := by
  rw [show t.regValue .rsi = s.regValue .rsi from early.2.1]; exact ok.rsi

theorem rdx_eq {s t : KernelState} {o d b raw pos n} (ok : TOk s o d b raw pos n) (early : Args3 s (snap t)) :
    (snap t).reg .rdx = BitVec.ofNat 64 n :=
  early.2.2.trans ok.rdx

/-- A store through `rdi` writes the output only. -/
theorem rdi_store_in {s t : KernelState} {o d b raw pos n} (ok : TOk s o d b raw pos n) (early : Args3 s (snap t))
    {disp : BitVec 64} {dn w a : Nat} (hd : disp.toNat = dn) (room : dn + w ≤ 0x10)
    (hw : (WriteCensus.WriteKind.regDisp 7 disp w).MayWrite t a) : InO o a := by
  have oHi := ok.oHi
  have := regDisp_in (k := 7) (r := .rdi) rfl (rdi_toNat ok early) hd (by omega) hw
  unfold InO; omega

/-- The store through `rsi` writes `Dec.pos` only. -/
theorem rsi_store_in {s t : KernelState} {o d b raw pos n} (ok : TOk s o d b raw pos n) (early : Args3 s (snap t)) {a : Nat}
    (hw : (WriteCensus.WriteKind.regDisp 6 0x10 8).MayWrite t a) : InP d a := by
  have dHi := ok.dHi
  have := regDisp_in (k := 6) (r := .rsi) (dn := 16) rfl (rsi_toNat ok early) rfl (by omega) hw
  unfold InP; omega

/-! ### One step -/

/-- **One PID-1 step of `take`** (not a RET): it keeps the stack and the body fact, or calls
`slice_index_fail`. -/
theorem take_step {s : KernelState} {h t w h' w' i u es} (inv : Invariant installed h t w)
    (invU : Invariant installed h' u w') (sel : Control.selected t) (body : TBody s (snap t))
    (notRet : t.RIP.toNat ∉ takeRets) (st : Engine.step P t (.run i) = .next u es) :
    (stackChange ⟨t, .run i, u, es⟩ = .keep ∧ Control.selected u ∧ TBody s (snap u)) ∨
      ∃ g, stackChange ⟨t, .run i, u, es⟩ = .push g ∧ PanicDead u := by
  have m := inv.endpoint.refined.machine
  have mu := invU.endpoint.refined.machine
  obtain ⟨p, rip, saved, early, hold⟩ := body
  cases p with
  | p10 =>
    have ip : t.RIP = 0x406010 := rip
    obtain ⟨tbl, eff, same⟩ := row_step_quiet row406010 m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406010 inv sel ip st
    have regs := reg406010 inv sel (by rw [ip]; rfl) st
    have rcx : (snap u).reg .rcx = memLoad t.external (t.regValue .rsi + 8) 64 := eff.writes
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p14, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    have m0 : M0 s (snap t) := hold o d b raw pos n ok
    exact ⟨fun a ns => (same a).trans (m0 a ns),
      rcx.trans (load_dec m sel ok m0 (early rfl).2.1 (k := 8) (by decide) ok.dec.2.1 ok.len_lt)⟩
  | p14 =>
    have ip : t.RIP = 0x406014 := rip
    obtain ⟨tbl, eff, same⟩ := row_step_quiet row406014 m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406014 inv sel ip st
    have regs := reg406014 inv sel (by rw [ip]; rfl) st
    have rax : (snap u).reg .rax = memLoad t.external (t.regValue .rsi + 16) 64 := eff.writes
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p18, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m0, rcx⟩ := hold o d b raw pos n ok
    exact ⟨fun a ns => (same a).trans (m0 a ns), (regs .rcx (by decide)).trans rcx,
      rax.trans (load_dec m sel ok m0 (early rfl).2.1 (k := 16) (by decide) ok.dec.2.2.1 ok.pos_lt)⟩
  | p18 =>
    have ip : t.RIP = 0x406018 := rip
    obtain ⟨tbl, eff, same⟩ := row_step_quiet row406018 m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406018 inv sel ip st
    have regs := reg406018 inv sel (by rw [ip]; rfl) st
    have r8 : (snap u).reg .r8 = (snap t).reg .rcx := eff.writes
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p1b, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m0, rcx, rax⟩ := hold o d b raw pos n ok
    exact ⟨fun a ns => (same a).trans (m0 a ns), (regs .rcx (by decide)).trans rcx,
      (regs .rax (by decide)).trans rax, r8.trans rcx⟩
  | p1b =>
    have ip : t.RIP = 0x40601b := rip
    obtain ⟨tbl, eff, same⟩ := row_step_quiet row40601b m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step40601b inv sel ip st
    have regs := reg40601b inv sel (by rw [ip]; rfl) st
    have r8 : (snap u).reg .r8 = (snap t).reg .r8 - (snap t).reg .rax := eff.writes
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p1e, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m0, rcx, rax, r8t⟩ := hold o d b raw pos n ok
    refine ⟨fun a ns => (same a).trans (m0 a ns), (regs .rcx (by decide)).trans rcx,
      (regs .rax (by decide)).trans rax, ?_⟩
    rw [r8, r8t, rax]
    exact sub_ofNat ok.inside ok.len_lt
  | p1e =>
    have ip : t.RIP = 0x40601e := rip
    obtain ⟨tbl, eff, same⟩ := row_step_quiet row40601e m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step40601e inv sel ip st
    have regs := reg40601e inv sel (by rw [ip]; rfl) st
    have c : (snap u).flags.CF = (cmpSpec ((snap t).reg .rdx) ((snap t).reg .r8)).CF := eff.flags.1
    have z : (snap u).flags.ZF = (cmpSpec ((snap t).reg .rdx) ((snap t).reg .r8)).ZF :=
      eff.flags.2.2.2.1
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p21, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m0, rcx, rax, r8t⟩ := hold o d b raw pos n ok
    refine ⟨fun a ns => (same a).trans (m0 a ns), (regs .rcx (by decide)).trans rcx,
      (regs .rax (by decide)).trans rax, ?_⟩
    have small := ok.small
    have lt := ok.len_lt
    rw [condHolds_6, c, z, cmp_cf_eq, cmp_zf_eq, rdx_eq ok (early rfl), r8t, ofNat_toNat (by omega),
      ofNat_toNat (by omega)]
    exact or_decide _ _
  | p21 =>
    have ip : t.RIP = 0x406021 := rip
    obtain ⟨ext, _, taken, fall⟩ := attest_jcc8_step 6 0x0c m sel (by rw [ip]; decide)
      (by rw [ip]; decide) (by rw [ip]; decide +kernel) st
    have tbl : KernelTables t u := by unfold KernelTables; rw [ext]
    obtain ⟨_, ⟨_, keep⟩, _, _⟩ := step406021 inv sel ip st
    have regs := reg406021 inv sel (by rw [ip]; rfl) st
    cases hc : condHolds 6 (StatusFlags.ofRFLAGS t.RFLAGS) with
    | true =>
      have next : u.RIP = 0x40602f := by rw [taken hc, ip]; rfl
      refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p2f, next, keepRegs regs (by decide) saved,
        fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
      obtain ⟨m0, rcx, rax, flg⟩ := hold o d b raw pos n ok
      exact ⟨fun a ns => (gateByte_of_ext ext a).trans (m0 a ns), (regs .rcx (by decide)).trans rcx,
        (regs .rax (by decide)).trans rax, of_decide_eq_true (flg.symm.trans hc)⟩
    | false =>
      have next : u.RIP = 0x406023 := by rw [fall hc, ip]; rfl
      refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p23, next, keepRegs regs (by decide) saved,
        fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
      obtain ⟨m0, _⟩ := hold o d b raw pos n ok
      exact fun a ns => (gateByte_of_ext ext a).trans (m0 a ns)
  | p23 =>
    have ip : t.RIP = 0x406023 := rip
    obtain ⟨tbl, _, _, _⟩ := row_step_mem row406023 m sel ip st
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406023 inv sel ip st
    have regs := reg406023 inv sel (by rw [ip]; rfl) st
    have wr := (write406023 inv sel ip st).1
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p27, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    have m0 : M0 s (snap t) := hold o d b raw pos n ok
    exact fun a ns no => (wr a fun hw => no (rdi_store_in ok (early rfl) (dn := 8) rfl (by decide) hw)).trans
      (m0 a ns)
  | p27 =>
    have ip : t.RIP = 0x406027 := rip
    obtain ⟨tbl, eff, _, _⟩ := row_step_mem row406027 m sel ip st
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406027 inv sel ip st
    have regs := reg406027 inv sel (by rw [ip]; rfl) st
    have wr := (write406027 inv sel ip st).1
    have word : memLoad u.external (t.regValue .rdi + 0) 64 = (0x0 : BitVec 32).signExtend 64 :=
      eff.writes
    have selU := AttestEnc.selected_of_tables tbl sel
    refine .inl ⟨keep, selU, .p2e, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    have mo : MO s o (snap t) := hold o d b raw pos n ok
    have oHi := ok.oHi
    have oLo := ok.oLo
    refine ⟨fun a ns no => (wr a fun hw => no (rdi_store_in ok (early rfl) (dn := 0) rfl (by decide) hw)).trans
      (mo a ns no), ?_⟩
    exact store_word mu selU word (addr_toNat 0 (rdi_toNat ok (early rfl)) (by omega)) (by omega) (by omega)
  | p2e => exact (notRet (by rw [show t.RIP = 0x40602e from rip]; decide)).elim
  | p2f =>
    have ip : t.RIP = 0x40602f := rip
    obtain ⟨tbl, eff, same⟩ := row_step_quiet row40602f m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step40602f inv sel ip st
    have regs := reg40602f inv sel (by rw [ip]; rfl) st
    have r8 : (snap u).reg .r8 = (snap t).reg .rax := eff.writes
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p32, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m0, rcx, rax, le⟩ := hold o d b raw pos n ok
    exact ⟨fun a ns => (same a).trans (m0 a ns), (regs .rcx (by decide)).trans rcx,
      (regs .rax (by decide)).trans rax, r8.trans rax, le⟩
  | p32 =>
    have ip : t.RIP = 0x406032 := rip
    obtain ⟨tbl, eff, same⟩ := row_step_quiet row406032 m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406032 inv sel ip st
    have regs := reg406032 inv sel (by rw [ip]; rfl) st
    have r8 : (snap u).reg .r8 = (snap t).reg .r8 + (snap t).reg .rdx := eff.writes
    have c : (snap u).flags.CF = (addSpec ((snap t).reg .r8) ((snap t).reg .rdx)).2.CF := eff.flags.1
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p35, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m0, rcx, rax, r8t, le⟩ := hold o d b raw pos n ok
    have inside := ok.inside
    have lt := ok.len_lt
    have small := ok.small
    refine ⟨fun a ns => (same a).trans (m0 a ns), (regs .rcx (by decide)).trans rcx,
      (regs .rax (by decide)).trans rax, ?_, by omega, ?_⟩
    · rw [r8, r8t, rdx_eq ok (early rfl)]; exact add_ofNat
    · rw [X86Proofs.condHolds_2, c, r8t, rdx_eq ok (early rfl)]
      simp only [addSpec, add_ofNat, ofNat_toNat (show pos + n < 2 ^ 64 by omega),
        ofNat_toNat (show pos < 2 ^ 64 by omega), ofNat_toNat (show n < 2 ^ 64 by omega)]
      simp
  | p35 =>
    have ip : t.RIP = 0x406035 := rip
    obtain ⟨ext, _, taken, fall⟩ := attest_jcc8_step 2 0x14 m sel (by rw [ip]; decide)
      (by rw [ip]; decide) (by rw [ip]; decide +kernel) st
    have tbl : KernelTables t u := by unfold KernelTables; rw [ext]
    obtain ⟨_, ⟨_, keep⟩, _, _⟩ := step406035 inv sel ip st
    have regs := reg406035 inv sel (by rw [ip]; rfl) st
    cases hc : condHolds 2 (StatusFlags.ofRFLAGS t.RFLAGS) with
    | true =>
      have next : u.RIP = 0x40604b := by rw [taken hc, ip]; rfl
      exact .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p4b, next, keepRegs regs (by decide) saved,
        fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun _ _ _ _ _ _ _ => trivial⟩
    | false =>
      have next : u.RIP = 0x406037 := by rw [fall hc, ip]; rfl
      refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p37, next, keepRegs regs (by decide) saved,
        fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
      obtain ⟨m0, rcx, rax, r8t, le, _⟩ := hold o d b raw pos n ok
      exact ⟨fun a ns => (gateByte_of_ext ext a).trans (m0 a ns), (regs .rcx (by decide)).trans rcx,
        (regs .rax (by decide)).trans rax, (regs .r8 (by decide)).trans r8t, le⟩
  | p37 =>
    have ip : t.RIP = 0x406037 := rip
    obtain ⟨tbl, eff, same⟩ := row_step_quiet row406037 m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406037 inv sel ip st
    have regs := reg406037 inv sel (by rw [ip]; rfl) st
    have c : (snap u).flags.CF = (cmpSpec ((snap t).reg .r8) ((snap t).reg .rcx)).CF := eff.flags.1
    have z : (snap u).flags.ZF = (cmpSpec ((snap t).reg .r8) ((snap t).reg .rcx)).ZF :=
      eff.flags.2.2.2.1
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p3a, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m0, rcx, rax, r8t, le⟩ := hold o d b raw pos n ok
    have lt := ok.len_lt
    refine ⟨fun a ns => (same a).trans (m0 a ns), (regs .rax (by decide)).trans rax,
      (regs .r8 (by decide)).trans r8t, le, ?_⟩
    rw [X86Proofs.condHolds_7, c, z, cmp_cf_eq, cmp_zf_eq, r8t, rcx, ofNat_toNat (by omega),
      ofNat_toNat (by omega), or_decide]
    simp [le]
  | p3a =>
    have ip : t.RIP = 0x40603a := rip
    obtain ⟨ext, _, taken, fall⟩ := attest_jcc8_step 7 0x0f m sel (by rw [ip]; decide)
      (by rw [ip]; decide) (by rw [ip]; decide +kernel) st
    have tbl : KernelTables t u := by unfold KernelTables; rw [ext]
    obtain ⟨_, ⟨_, keep⟩, _, _⟩ := step40603a inv sel ip st
    have regs := reg40603a inv sel (by rw [ip]; rfl) st
    cases hc : condHolds 7 (StatusFlags.ofRFLAGS t.RFLAGS) with
    | true =>
      have next : u.RIP = 0x40604b := by rw [taken hc, ip]; rfl
      exact .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p4b, next, keepRegs regs (by decide) saved,
        fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun _ _ _ _ _ _ _ => trivial⟩
    | false =>
      have next : u.RIP = 0x40603c := by rw [fall hc, ip]; rfl
      refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p3c, next, keepRegs regs (by decide) saved,
        fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
      obtain ⟨m0, rax, r8t, le, _⟩ := hold o d b raw pos n ok
      exact ⟨fun a ns => (gateByte_of_ext ext a).trans (m0 a ns), (regs .rax (by decide)).trans rax,
        (regs .r8 (by decide)).trans r8t, le⟩
  | p3c =>
    have ip : t.RIP = 0x40603c := rip
    obtain ⟨tbl, eff, same⟩ := row_step_quiet row40603c m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step40603c inv sel ip st
    have regs := reg40603c inv sel (by rw [ip]; rfl) st
    have rax : (snap u).reg .rax = (snap t).reg .rax + memLoad t.external (t.regValue .rsi + 0) 64 :=
      eff.writes
    refine .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p3f, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m0, raxt, r8t, le⟩ := hold o d b raw pos n ok
    refine ⟨fun a ns => (same a).trans (m0 a ns), ?_, (regs .r8 (by decide)).trans r8t, le⟩
    have ld : memLoad t.external (t.regValue .rsi + 0) 64 = BitVec.ofNat 64 b :=
      load_dec m sel ok m0 (early rfl).2.1 (k := 0) (by decide) ok.dec.1 ok.b_lt
    rw [rax, raxt, ld, add_ofNat, Nat.add_comm]
  | p3f =>
    have ip : t.RIP = 0x40603f := rip
    obtain ⟨tbl, eff, _, _⟩ := row_step_mem row40603f m sel ip st
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step40603f inv sel ip st
    have regs := reg40603f inv sel (by rw [ip]; rfl) st
    have wr := (write40603f inv sel ip st).1
    have word : memLoad u.external (t.regValue .rsi + 16) 64 = (snap t).reg .r8 := eff.writes
    have selU := AttestEnc.selected_of_tables tbl sel
    refine .inl ⟨keep, selU, .p43, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m0, rax, r8t, le⟩ := hold o d b raw pos n ok
    have dHi := ok.dHi
    have dLo := ok.dLo
    refine ⟨fun a ns np => (wr a fun hw => np (rsi_store_in ok (early rfl) hw)).trans (m0 a ns), ?_,
      (regs .rax (by decide)).trans rax, le⟩
    rw [r8t] at word
    exact store_word mu selU word (addr_toNat 16 (rsi_toNat ok (early rfl)) (by omega)) (by omega) (by omega)
  | p43 =>
    have ip : t.RIP = 0x406043 := rip
    obtain ⟨tbl, eff, _, _⟩ := row_step_mem row406043 m sel ip st
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406043 inv sel ip st
    have regs := reg406043 inv sel (by rw [ip]; rfl) st
    have wr := (write406043 inv sel ip st).1
    have word : memLoad u.external (t.regValue .rdi + 0) 64 = (snap t).reg .rax := eff.writes
    have selU := AttestEnc.selected_of_tables tbl sel
    refine .inl ⟨keep, selU, .p46, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m1, wPos, rax, le⟩ := hold o d b raw pos n ok
    have oHi := ok.oHi
    have oLo := ok.oLo
    have od := ok.od
    have keepO : ∀ a, ¬ InO o a → Control.gateByte u a = Control.gateByte t a := fun a no =>
      wr a fun hw => no (rdi_store_in ok (early rfl) (dn := 0) rfl (by decide) hw)
    refine ⟨fun a ns no np => (keepO a no).trans (m1 a ns np), fun j hj => ?_, ?_, le⟩
    · exact (keepO _ (by unfold InO; omega)).trans (wPos j hj)
    · rw [rax] at word
      exact store_word mu selU word (addr_toNat 0 (rdi_toNat ok (early rfl)) (by omega)) (by omega) (by omega)
  | p46 =>
    have ip : t.RIP = 0x406046 := rip
    obtain ⟨tbl, eff, _, _⟩ := row_step_mem row406046 m sel ip st
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406046 inv sel ip st
    have regs := reg406046 inv sel (by rw [ip]; rfl) st
    have wr := (write406046 inv sel ip st).1
    have word : memLoad u.external (t.regValue .rdi + 8) 64 = (snap t).reg .rdx := eff.writes
    have selU := AttestEnc.selected_of_tables tbl sel
    refine .inl ⟨keep, selU, .p4a, next, keepRegs regs (by decide) saved,
      fun _ => keep3 regs (by decide) (by decide) (by decide) (early rfl), fun o d b raw pos n ok => ?_⟩
    obtain ⟨m2, wPos, wO, le⟩ := hold o d b raw pos n ok
    have oHi := ok.oHi
    have oLo := ok.oLo
    have od := ok.od
    have keepO : ∀ a, ¬ (o + 8 ≤ a ∧ a < o + 0x10) →
        Control.gateByte u a = Control.gateByte t a := fun a no =>
      wr a fun hw => no (by
        have := rdi_store_in ok (early rfl) (dn := 8) rfl (by decide) hw
        have := regDisp_in (k := 7) (r := .rdi) (dn := 8) rfl (rdi_toNat ok (early rfl)) rfl
          (by omega) hw
        omega)
    refine ⟨fun a ns no np => (keepO a (fun h => no ⟨by omega, h.2⟩)).trans (m2 a ns no np),
      fun j hj => (keepO _ (by omega)).trans (wPos j hj), fun j hj => (keepO _ (by omega)).trans (wO j hj),
      ?_, le⟩
    rw [rdx_eq ok (early rfl)] at word
    exact store_word mu selU word (addr_toNat 8 (rdi_toNat ok (early rfl)) (by omega)) (by omega) (by omega)
  | p4a => exact (notRet (by rw [show t.RIP = 0x40604a from rip]; decide)).elim
  | p4b =>
    have ip : t.RIP = 0x40604b := rip
    obtain ⟨tbl, _, _, _⟩ := row_step_mem row40604b m sel ip st
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step40604b inv sel ip st
    have regs := reg40604b inv sel (by rw [ip]; rfl) st
    exact .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p4c, next, keepRegs regs (by decide) saved,
      (fun h => by cases h), fun _ _ _ _ _ _ _ => trivial⟩
  | p4c =>
    have ip : t.RIP = 0x40604c := rip
    obtain ⟨tbl, _, _⟩ := row_step_quiet row40604c m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step40604c inv sel ip st
    have regs := reg40604c inv sel (by rw [ip]; rfl) st
    exact .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p4f, next, keepRegs regs (by decide) saved,
      (fun h => by cases h), fun _ _ _ _ _ _ _ => trivial⟩
  | p4f =>
    have ip : t.RIP = 0x40604f := rip
    obtain ⟨tbl, _, _⟩ := row_step_quiet row40604f m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step40604f inv sel ip st
    have regs := reg40604f inv sel (by rw [ip]; rfl) st
    exact .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p52, next, keepRegs regs (by decide) saved,
      (fun h => by cases h), fun _ _ _ _ _ _ _ => trivial⟩
  | p52 =>
    have ip : t.RIP = 0x406052 := rip
    obtain ⟨tbl, _, _⟩ := row_step_quiet row406052 m sel ip st rfl
    obtain ⟨_, ⟨_, keep⟩, next, _⟩ := step406052 inv sel ip st
    have regs := reg406052 inv sel (by rw [ip]; rfl) st
    exact .inl ⟨keep, AttestEnc.selected_of_tables tbl sel, .p55, next, keepRegs regs (by decide) saved,
      (fun h => by cases h), fun _ _ _ _ _ _ _ => trivial⟩
  | p55 =>
    have ip : t.RIP = 0x406055 := rip
    have solo := dec_solo inv sel (by rw [ip]; decide)
    exact .inr (panic_call (pc := 0x406055) (dest := 0x405e40) inv sel solo ip st (by decide +kernel)
      (by decide +kernel) (by decide))

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Take

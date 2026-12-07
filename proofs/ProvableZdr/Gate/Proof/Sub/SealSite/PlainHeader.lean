import ProvableZdr.Gate.Proof.Sub.SealSite.PlainView
import ProvableZdr.Gate.Census.Rows.F4011a0P19
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P19
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRbx

/-! The reply plaintext: the reply header on the child path.

After the last read of the child's output the gate joins at 0x405cf0 and completes the record: if
the marker read returned a byte (`exec` failed) it leaves the unstarted record as it is, otherwise
it stores the ending byte, the overflow flag and the length word, and both paths meet at 0x405d66.
`ChildJoin` is the fact at the join: the session waits to send the seal of a plaintext `m`, and
the record holds `m` (marker path) or holds `m` outside its bytes 3 to 8, which the header's three
stores are about to write. `entry_child` walks the header from the join and gives the child
entry of `replySealPlaintext`. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census ProvableZdr.Gate.Proof.WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept ProvableZdr.Gate.Proof.Launch ProvableZdr.Gate.CryptoBridge X86Proofs.Lift

/-! ### One instruction -/

/-- The status flags are not among the components. -/
def keepsFlags (cs : List Component) : Bool :=
  cs.all fun c => match c with
    | .flags => false
    | _ => true

theorem flags_of_effect {e : X86Proofs.Effect} {s u : KernelState} (eff : e.Holds s u)
    (ok : keepsFlags e.components = true) :
    StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS := by
  refine eff.agrees.agree .flags (fun mem => ?_) rfl
  have := List.all_eq_true.mp ok _ mem
  simp at this

/-- PID 1's step at an instruction that stores nothing and assigns at most the register `d`. -/
theorem reg_step (row : FastEffectSite) {d : Syntax.Reg}
    (only : ∀ t, writesOnly (row.effect t).components d = true) (spec : WriteSpec row.pc .none)
    {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState} {es : List Event}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (attemptState s i.bits)).Holds s u ∧ Control.selected u ∧
      (∀ r, r ≠ d → u.regValue r = s.regValue r) ∧
      ∀ a, Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨eff, _⟩ := row.step inv.endpoint.refined.machine sel ip run
  have kept := kept_of_effect (d := d) eff (only _)
  exact ⟨eff, Receive.selected_of_tables sel kept.tables, kept.regs,
    fun a => (spec inv sel ip run).1 a (fun write => write)⟩

/-- PID 1's step at a store of `width` bytes at `%rbx + disp`. -/
theorem store_step (row : FastEffectSite) {disp : BitVec 64} {width : Nat}
    (only : ∀ t, writesOnly (row.effect t).components .r8 = true)
    (only' : ∀ t, writesOnly (row.effect t).components .r9 = true)
    (spec : WriteSpec row.pc (.regDisp 3 disp width))
    {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState} {es : List Event}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) {base : BitVec 64} (rbx : s.regValue .rbx = base)
    {lo : Nat} (place : (base + disp).toNat = lo) (fits : lo + width ≤ 2^64) :
    (row.effect (attemptState s i.bits)).Holds s u ∧ Control.selected u ∧
      (∀ r, u.regValue r = s.regValue r) ∧
      ∀ a, a < lo ∨ lo + width ≤ a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨eff, _⟩ := row.step inv.endpoint.refined.machine sel ip run
  have kept := kept_of_effect (d := .r8) eff (only _)
  have other := kept_of_effect (d := .r9) eff (only' _)
  refine ⟨eff, Receive.selected_of_tables sel kept.tables, fun r => ?_, fun a apart => ?_⟩
  · by_cases e : r = .r8
    · subst e; exact other.regs _ (by decide)
    · exact kept.regs r e
  · exact (spec inv sel ip run).1 a
      (store_misses (lo := lo) (by change (s.regValue .rbx + disp).toNat = _; rw [rbx]; exact place) fits apart)

/-- A jump keeps PID 1 selected, the registers and the flags. -/
theorem jump_view {s u : KernelState} (sel : Control.selected s) (ext : u.external = s.external)
    (gpr : u.GPR = s.GPR) (fl : Component.Agrees s u .flags) :
    Control.selected u ∧ (∀ r, u.regValue r = s.regValue r) ∧
      StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS := by
  refine ⟨⟨by rw [ext]; exact sel.1, by rw [ext]; exact sel.2⟩, fun r => ?_, fl⟩
  unfold X86.State.regValue
  simp only [gpr]

/-- The zero flag after a compare. -/
theorem zf_cmp {n : Nat} {u : KernelState} {a b : BitVec n}
    (hf : (StatusFlagsOutcome.ofStatusFlags (cmpSpec a b)).Allows (StatusFlags.ofRFLAGS u.RFLAGS)) :
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (a == b) := by
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (a - b == 0) := hf.2.2.2.1
  rw [z, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro e
    have back := BitVec.sub_add_cancel a b
    rw [e] at back
    simpa using back.symm
  · rintro rfl
    exact BitVec.sub_self _

/-- The zero flag after a `test` of a register with itself. -/
theorem zf_test {n : Nat} {u : KernelState} {a : BitVec n}
    (hf : (testFlags (a &&& a)).Allows (StatusFlags.ofRFLAGS u.RFLAGS)) :
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (a == 0) := by
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (a &&& a == 0) := hf.2.2.2.1
  rw [z, BitVec.and_self]

theorem low32_zext (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem low8_zext (x : BitVec 32) : (x.setWidth 64).setWidth 8 = x.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-! ### The row and the join -/

/-- The header, from the join at 0x405cf0 to the cleanup call's argument at 0x405d66. The anchors
are the two instructions that enter the join: the jump of the marker path's `xor` and the `bswap`
of the output path. The eight bytes 0x405d3e to 0x405d47 belong to other arms. -/
def Hdr : Row where
  anchors := [.at 0x405cec, .at 0x405cee]
  live := [⟨0x405cf0, 0x405d3c, []⟩, ⟨0x405d48, 0x405d66, []⟩]

theorem Hdr_quiet : quietSpans (Hdr.live ++ Hdr.anchors) = true := by decide +kernel
theorem Hdr_free : callFree (Hdr.live ++ Hdr.anchors) = true := by decide +kernel

/-- The signal number of a wait status. -/
def sigOf (st : BitVec 32) : BitVec 32 := st &&& 0x7f

/-- The exit code of a wait status. -/
def exitOf (st : BitVec 32) : BitVec 8 := (st >>> 8).setWidth 8

/-- The ending byte the header stores for the wait status `st`: `K` for SIGKILL, `S` for another
signal, `0`, `1` for these exit codes and `E` for any other. -/
def endByte (st : BitVec 32) : BitVec 8 :=
  if sigOf st = 9 then 0x4b else if sigOf st ≠ 0 then 0x53 else
    if exitOf st = 0 then 0x30 else if exitOf st = 1 then 0x31 else 0x45

/-- The header bytes of the plaintext `m` against the gate's locals: the wait status `st`, the
count `ov` of output bytes read past the record's capacity, and the length word `n` as the gate
stores it. -/
structure Shape (m : ByteArray) (ov : BitVec 64) (st n : BitVec 32) : Prop where
  ending : m.data[3]? = some (storedByte (endByte st) 0)
  over : m.data[4]? = some (storedByte (if ov = 0 then (0 : BitVec 8) else 1) 0)
  length : ∀ k, k < 4 → m.data[5 + k]? = some (storedByte n k)

/-- The state at the join. `c` is the marker count at 0x447ba8, `st` the wait status at
0x447ac4, `ov` the overflow count at 0x447a98; the slot at 0x447fb0 holds the session base. -/
def Joined (h : List Edge) (s : KernelState) : Prop :=
  ∃ (keys : Keys) (i r : Nat) (f : Frame) (m : ByteArray) (c ov : BitVec 64) (st n : BitVec 32),
    W keys i r f (monAt installed h) ∧ sealRep keys i m = some f ∧
    Word s 0x447ba8 c ∧ Word s 0x447ac4 st ∧ Word s 0x447fb0 (0x44e040 : BitVec 64) ∧
    (c = 1 → Rec s m) ∧
    (c ≠ 1 → Word s 0x447a98 ov ∧ (s.regValue .rsi).setWidth 32 = n ∧ Shape m ov st n ∧
      ∀ k, k < 0x3621 → k < 3 ∨ 9 ≤ k → Control.gateByte s (0x5510f1 + k) = m.data[k]?)

/-- The child path up to the join: `wait4`, the marker read, the read loop of either path. -/
def ChildJoin : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x405cf0 → Joined h s

/-! ### The walk -/

/-- The registers of the output path past the branch at 0x405d01. -/
structure Fill (c : BitVec 64) (n : BitVec 32) (reg : Syntax.Reg → BitVec 64) : Prop where
  path : c ≠ 1
  rbx : reg .rbx = 0x44e040
  rsi : (reg .rsi).setWidth 32 = n

theorem Fill.keep {c : BitVec 64} {n : BitVec 32} {reg reg' : Syntax.Reg → BitVec 64} (fill : Fill c n reg)
    (rbx : reg' .rbx = reg .rbx) (rsi : reg' .rsi = reg .rsi) : Fill c n reg' :=
  ⟨fill.path, rbx.trans fill.rbx, by rw [rsi]; exact fill.rsi⟩

/-- PID 1's registers and zero flag at each instruction of the header. The index counts the
header's stores already made. -/
inductive Stage (c ov : BitVec 64) (st n : BitVec 32) (pc : BitVec 64) (reg : Syntax.Reg → BitVec 64)
    (zf : Bool) : Nat → Prop where
  | cmp (ip : pc = 0x405cf0) (len : c ≠ 1 → (reg .rsi).setWidth 32 = n) : Stage c ov st n pc reg zf 0
  | load (ip : pc = 0x405cf9) (len : c ≠ 1 → (reg .rsi).setWidth 32 = n) (z : zf = (c == 1)) :
      Stage c ov st n pc reg zf 0
  | je (ip : pc = 0x405d01) (len : c ≠ 1 → (reg .rsi).setWidth 32 = n) (z : zf = (c == 1))
      (rbx : reg .rbx = 0x44e040) : Stage c ov st n pc reg zf 0
  | doneA (ip : pc = 0x405d66) (path : c = 1) : Stage c ov st n pc reg zf 0
  | b03 (ip : pc = 0x405d03) (fill : Fill c n reg) : Stage c ov st n pc reg zf 0
  | b0a (ip : pc = 0x405d0a) (fill : Fill c n reg) (ecx : (reg .rcx).setWidth 32 = st) :
      Stage c ov st n pc reg zf 0
  | b0d (ip : pc = 0x405d0d) (fill : Fill c n reg) (ecx : (reg .rcx).setWidth 32 = sigOf st) :
      Stage c ov st n pc reg zf 0
  | b10 (ip : pc = 0x405d10) (fill : Fill c n reg) (ecx : (reg .rcx).setWidth 32 = sigOf st)
      (z : zf = (sigOf st == 9)) : Stage c ov st n pc reg zf 0
  | b12 (ip : pc = 0x405d12) (fill : Fill c n reg) (ecx : (reg .rcx).setWidth 32 = sigOf st)
      (sig : sigOf st ≠ 9) : Stage c ov st n pc reg zf 0
  | b14 (ip : pc = 0x405d14) (fill : Fill c n reg) (ecx : (reg .rcx).setWidth 32 = sigOf st)
      (sig : sigOf st ≠ 9) (al : (reg .rax).setWidth 8 = 0x53) : Stage c ov st n pc reg zf 0
  | b16 (ip : pc = 0x405d16) (fill : Fill c n reg) (sig : sigOf st ≠ 9)
      (al : (reg .rax).setWidth 8 = 0x53) (z : zf = (sigOf st == 0)) : Stage c ov st n pc reg zf 0
  | b18 (ip : pc = 0x405d18) (fill : Fill c n reg) (sig : sigOf st = 0) : Stage c ov st n pc reg zf 0
  | b1f (ip : pc = 0x405d1f) (fill : Fill c n reg) (sig : sigOf st = 0)
      (edx : (reg .rdx).setWidth 32 = st) : Stage c ov st n pc reg zf 0
  | b22 (ip : pc = 0x405d22) (fill : Fill c n reg) (sig : sigOf st = 0)
      (dl : (reg .rdx).setWidth 8 = exitOf st) : Stage c ov st n pc reg zf 0
  | b25 (ip : pc = 0x405d25) (fill : Fill c n reg) (sig : sigOf st = 0)
      (dl : (reg .rdx).setWidth 8 = exitOf st) (z : zf = (exitOf st == 1)) : Stage c ov st n pc reg zf 0
  | b2a (ip : pc = 0x405d2a) (fill : Fill c n reg) (sig : sigOf st = 0)
      (dl : (reg .rdx).setWidth 8 = exitOf st) (z : zf = (exitOf st == 1))
      (eax : (reg .rax).setWidth 32 = 0x31) : Stage c ov st n pc reg zf 0
  | b2f (ip : pc = 0x405d2f) (fill : Fill c n reg) (sig : sigOf st = 0)
      (dl : (reg .rdx).setWidth 8 = exitOf st) (z : zf = (exitOf st == 1))
      (eax : (reg .rax).setWidth 32 = 0x31) (ecx : (reg .rcx).setWidth 32 = 0x45) :
      Stage c ov st n pc reg zf 0
  | b32 (ip : pc = 0x405d32) (fill : Fill c n reg) (sig : sigOf st = 0)
      (dl : (reg .rdx).setWidth 8 = exitOf st)
      (ecx : (reg .rcx).setWidth 32 = if exitOf st = 1 then 0x31 else 0x45) : Stage c ov st n pc reg zf 0
  | b34 (ip : pc = 0x405d34) (fill : Fill c n reg) (sig : sigOf st = 0)
      (ecx : (reg .rcx).setWidth 32 = if exitOf st = 1 then 0x31 else 0x45)
      (z : zf = (exitOf st == 0)) : Stage c ov st n pc reg zf 0
  | b39 (ip : pc = 0x405d39) (fill : Fill c n reg) (sig : sigOf st = 0)
      (ecx : (reg .rcx).setWidth 32 = if exitOf st = 1 then 0x31 else 0x45)
      (z : zf = (exitOf st == 0)) (eax : (reg .rax).setWidth 32 = 0x30) : Stage c ov st n pc reg zf 0
  | b3c (ip : pc = 0x405d3c) (fill : Fill c n reg) (al : (reg .rax).setWidth 8 = endByte st) :
      Stage c ov st n pc reg zf 0
  | b48 (ip : pc = 0x405d48) (fill : Fill c n reg) (sig : sigOf st = 9) : Stage c ov st n pc reg zf 0
  | b4a (ip : pc = 0x405d4a) (fill : Fill c n reg) (al : (reg .rax).setWidth 8 = endByte st) :
      Stage c ov st n pc reg zf 0
  | b50 (ip : pc = 0x405d50) (fill : Fill c n reg) : Stage c ov st n pc reg zf 1
  | b59 (ip : pc = 0x405d59) (fill : Fill c n reg) (z : zf = (ov == 0)) : Stage c ov st n pc reg zf 1
  | b60 (ip : pc = 0x405d60) (fill : Fill c n reg) : Stage c ov st n pc reg zf 2
  | doneB (ip : pc = 0x405d66) (path : c ≠ 1) : Stage c ov st n pc reg zf 3
  | gone (ip : pc = 0x405d69) (j : Nat) : Stage c ov st n pc reg zf j

/-- The gate's locals and the record once `j` of the header's stores are made: byte 3 is final
after the first, byte 4 after the second, bytes 5 to 8 after the third. On the marker path the
whole record is final. -/
structure Mem (c ov : BitVec 64) (st : BitVec 32) (m : ByteArray) (j : Nat) (s : KernelState) : Prop where
  count : Word s 0x447ba8 c
  status : Word s 0x447ac4 st
  saved : Word s 0x447fb0 (0x44e040 : BitVec 64)
  over : c ≠ 1 → Word s 0x447a98 ov
  body : ∀ k, k < 0x3621 → c = 1 ∨ k < 3 ∨ 9 ≤ k ∨ (k = 3 ∧ 1 ≤ j) ∨ (k = 4 ∧ 2 ≤ j) ∨ (5 ≤ k ∧ 3 ≤ j) →
    Control.gateByte s (0x5510f1 + k) = m.data[k]?

theorem Mem.of_same {c ov : BitVec 64} {st : BitVec 32} {m : ByteArray} {j : Nat} {s u : KernelState}
    (mem : Mem c ov st m j s)
    (same : ∀ a, 0x408000 ≤ a → a < 0x554728 → Control.gateByte u a = Control.gateByte s a) :
    Mem c ov st m j u where
  count := mem.count.of_bytes fun k hk => same _ (by omega) (by change k < 8 at hk; omega)
  status := mem.status.of_bytes fun k hk => same _ (by omega) (by change k < 4 at hk; omega)
  saved := mem.saved.of_bytes fun k hk => same _ (by omega) (by change k < 8 at hk; omega)
  over := fun p => (mem.over p).of_bytes fun k hk => same _ (by omega) (by change k < 8 at hk; omega)
  body := fun k hk final => (same _ (by omega) (by omega)).trans (mem.body k hk final)

/-- One of the header's stores, into the record's bytes `[3 + lo, 3 + lo + width)`. -/
theorem Mem.store {c ov : BitVec 64} {st : BitVec 32} {m : ByteArray} {j : Nat} {s u : KernelState}
    (mem : Mem c ov st m j s) {lo width : Nat} (inside : 0x5510f4 ≤ lo ∧ lo + width ≤ 0x5510fa)
    (frame : ∀ a, a < lo ∨ lo + width ≤ a → Control.gateByte u a = Control.gateByte s a)
    (new : ∀ k, lo ≤ 0x5510f1 + k → 0x5510f1 + k < lo + width →
      Control.gateByte u (0x5510f1 + k) = m.data[k]?)
    (old : ∀ k, 0x5510f1 + k < lo ∨ lo + width ≤ 0x5510f1 + k →
      (k = 3 ∧ 1 ≤ j + 1) ∨ (k = 4 ∧ 2 ≤ j + 1) ∨ (5 ≤ k ∧ 3 ≤ j + 1) →
      (k = 3 ∧ 1 ≤ j) ∨ (k = 4 ∧ 2 ≤ j) ∨ (5 ≤ k ∧ 3 ≤ j) ∨ 9 ≤ k) :
    Mem c ov st m (j + 1) u where
  count := mem.count.of_bytes fun k hk => frame _ (by change k < 8 at hk; omega)
  status := mem.status.of_bytes fun k hk => frame _ (by change k < 4 at hk; omega)
  saved := mem.saved.of_bytes fun k hk => frame _ (by change k < 8 at hk; omega)
  over := fun p => (mem.over p).of_bytes fun k hk => frame _ (by change k < 8 at hk; omega)
  body := by
    intro k hk final
    by_cases hit : lo ≤ 0x5510f1 + k ∧ 0x5510f1 + k < lo + width
    · exact new k hit.1 hit.2
    · have apart : 0x5510f1 + k < lo ∨ lo + width ≤ 0x5510f1 + k := by omega
      refine (frame _ apart).trans (mem.body k hk ?_)
      rcases final with one | low | high | rest
      · exact .inl one
      · exact .inr (.inl low)
      · exact .inr (.inr (.inl high))
      · rcases old k apart rest with a | b | d | e
        · exact .inr (.inr (.inr (.inl a)))
        · exact .inr (.inr (.inr (.inr (.inl b))))
        · exact .inr (.inr (.inr (.inr (.inr d))))
        · exact .inr (.inr (.inl e))

section
variable {c ov : BitVec 64} {st n : BitVec 32} {m : ByteArray}

/-- One instruction of the header. -/
theorem stage_step (shape : c ≠ 1 → Shape m ov st n) {h : List Edge} {s : KernelState} {w w1 : Cursor}
    {i : StepInputs} {u : KernelState} {es : List Event} (inv : Invariant installed h s w)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (inv1 : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w1) (on : s.RIP ≠ 0x405d69) {j : Nat}
    (stage : Stage c ov st n s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).ZF j)
    (mem : Mem c ov st m j s) :
    Control.selected u ∧ ∃ j', Stage c ov st n u.RIP u.regValue (StatusFlags.ofRFLAGS u.RFLAGS).ZF j' ∧
      Mem c ov st m j' u := by
  have mc := inv.endpoint.refined.machine
  have mu := inv1.endpoint.refined.machine
  have rspAt : ∀ {pc : BitVec 64}, s.RIP = pc → 0x4057f6 ≤ pc.toNat ∧ pc.toNat < 0x405e1f →
      s.regValue .rsp = 0x4479d0 := fun ip range => phaseRsp_eq mc sel ip (.inr range)
  cases stage with
  | cmp ip len =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405cf0 (d := .r8) (fun _ => rfl)
      W4011a0P19.write405cf0 inv sel ip run
    have rsp := rspAt ip (by decide)
    have f : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (memLoad s.external (s.regValue .rsp + 0x1d8) 64) 1)).Allows
        (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
    have place : (s.regValue .rsp + 0x1d8).toNat = 0x447ba8 := by rw [rsp]; decide
    have load : memLoad s.external (s.regValue .rsp + 0x1d8) 64 = c :=
      Word.load mc sel (by decide) (by rw [place]; exact mem.count) (by omega) (by omega)
    rw [load] at f
    exact ⟨selU, 0, .load eff.rip (fun p => by rw [regs .rsi (by decide)]; exact len p) (zf_cmp f),
      mem.of_same fun a _ _ => same a⟩
  | load ip len z =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405cf9 (d := .rbx) (fun _ => rfl)
      W4011a0P19.write405cf9 inv sel ip run
    have rsp := rspAt ip (by decide)
    have v : u.regValue .rbx = memLoad s.external (s.regValue .rsp + 0x5e0) 64 := eff.writes
    have place : (s.regValue .rsp + 0x5e0).toNat = 0x447fb0 := by rw [rsp]; decide
    have load : memLoad s.external (s.regValue .rsp + 0x5e0) 64 = 0x44e040 :=
      Word.load mc sel (by decide) (by rw [place]; exact mem.saved) (by omega) (by omega)
    exact ⟨selU, 0, .je eff.rip (fun p => by rw [regs .rsi (by decide)]; exact len p)
      (by rw [flags_of_effect eff rfl]; exact z) (v.trans load), mem.of_same fun a _ _ => same a⟩
  | je ip len z rbx =>
    obtain ⟨ext, gpr, fl, _, _, br⟩ := jcc8_exact_step 4 0x63 mc sel ip (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) run
    obtain ⟨selU, regs, flags⟩ := jump_view sel ext gpr fl
    have same := fun a => (W4011a0P19.write405d01 inv sel ip run).1 a (fun write => write)
    rcases br with ⟨taken, rip⟩ | ⟨not, rip⟩
    · have one : c = 1 := beq_iff_eq.mp (z.symm.trans taken)
      exact ⟨selU, 0, .doneA (rip.trans (by decide +kernel)) one, mem.of_same fun a _ _ => same a⟩
    · have ne : c ≠ 1 := ne_of_beq_false (z.symm.trans not)
      exact ⟨selU, 0, .b03 (rip.trans (by decide +kernel))
        ⟨ne, (regs .rbx).trans rbx, by rw [regs .rsi]; exact len ne⟩, mem.of_same fun a _ _ => same a⟩
  | doneA ip path =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d66 (d := .rdi) (fun _ => rfl)
      W4011a0P19.write405d66 inv sel ip run
    exact ⟨selU, 0, .gone eff.rip 0, mem.of_same fun a _ _ => same a⟩
  | b03 ip fill =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d03 (d := .rcx) (fun _ => rfl)
      W4011a0P19.write405d03 inv sel ip run
    have rsp := rspAt ip (by decide)
    have v : u.regValue .rcx = (memLoad s.external (s.regValue .rsp + 0xf4) 32).setWidth 64 := eff.writes
    have place : (s.regValue .rsp + 0xf4).toNat = 0x447ac4 := by rw [rsp]; decide
    have load : memLoad s.external (s.regValue .rsp + 0xf4) 32 = st :=
      Word.load mc sel (by decide) (by rw [place]; exact mem.status) (by omega) (by omega)
    exact ⟨selU, 0, .b0a eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide)))
      (by rw [v, load, low32_zext]), mem.of_same fun a _ _ => same a⟩
  | b0a ip fill ecx =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d0a (d := .rcx) (fun _ => rfl)
      W4011a0P19.write405d0a inv sel ip run
    have v : u.regValue .rcx = ((s.regValue .rcx).setWidth 32 &&& 0x7f).setWidth 64 := eff.writes
    exact ⟨selU, 0, .b0d eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide)))
      (by rw [v, low32_zext, ecx]; rfl), mem.of_same fun a _ _ => same a⟩
  | b0d ip fill ecx =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d0d (d := .r8) (fun _ => rfl)
      W4011a0P19.write405d0d inv sel ip run
    have f : (StatusFlagsOutcome.ofStatusFlags (cmpSpec ((s.regValue .rcx).setWidth 32) (9 : BitVec 32))).Allows
        (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
    rw [ecx] at f
    exact ⟨selU, 0, .b10 eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide)))
      (by rw [regs .rcx (by decide)]; exact ecx) (zf_cmp f), mem.of_same fun a _ _ => same a⟩
  | b10 ip fill ecx z =>
    obtain ⟨ext, gpr, fl, _, _, br⟩ := jcc8_exact_step 4 0x36 mc sel ip (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) run
    obtain ⟨selU, regs, flags⟩ := jump_view sel ext gpr fl
    have same := fun a => (W4011a0P19.write405d10 inv sel ip run).1 a (fun write => write)
    have fill' := fill.keep (regs .rbx) (regs .rsi)
    rcases br with ⟨taken, rip⟩ | ⟨not, rip⟩
    · exact ⟨selU, 0, .b48 (rip.trans (by decide +kernel)) fill' (beq_iff_eq.mp (z.symm.trans taken)),
        mem.of_same fun a _ _ => same a⟩
    · exact ⟨selU, 0, .b12 (rip.trans (by decide +kernel)) fill' (by rw [regs .rcx]; exact ecx)
        (ne_of_beq_false (z.symm.trans not)), mem.of_same fun a _ _ => same a⟩
  | b12 ip fill ecx sig =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d12 (d := .rax) (fun _ => rfl)
      W4011a0P19.write405d12 inv sel ip run
    have v : u.regValue .rax = mergeGPR 8 (0x53 : BitVec 8) (s.regValue .rax) := eff.writes
    exact ⟨selU, 0, .b14 eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide)))
      (by rw [regs .rcx (by decide)]; exact ecx) sig (by rw [v, setWidth_mergeGPR8]),
      mem.of_same fun a _ _ => same a⟩
  | b14 ip fill ecx sig al =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d14 (d := .r8) (fun _ => rfl)
      W4011a0P19.write405d14 inv sel ip run
    have f : (testFlags ((s.regValue .rcx).setWidth 32 &&& (s.regValue .rcx).setWidth 32)).Allows
        (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
    have z := zf_test f
    rw [ecx] at z
    exact ⟨selU, 0, .b16 eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) sig
      (by rw [regs .rax (by decide)]; exact al) z, mem.of_same fun a _ _ => same a⟩
  | b16 ip fill sig al z =>
    obtain ⟨ext, gpr, fl, _, _, br⟩ := jcc8_exact_step 5 0x32 mc sel ip (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) run
    obtain ⟨selU, regs, flags⟩ := jump_view sel ext gpr fl
    have same := fun a => (W4011a0P19.write405d16 inv sel ip run).1 a (fun write => write)
    have fill' := fill.keep (regs .rbx) (regs .rsi)
    rcases br with ⟨taken, rip⟩ | ⟨not, rip⟩
    · have off : (sigOf st == 0) = false := by
        have t : (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true := taken
        rw [z] at t
        simpa using t
      have other : sigOf st ≠ 0 := ne_of_beq_false off
      exact ⟨selU, 0, .b4a (rip.trans (by decide +kernel)) fill'
        (by rw [regs .rax, al]; unfold endByte; rw [ite_eq_right sig, ite_eq_left other]),
        mem.of_same fun a _ _ => same a⟩
    · have zero : (sigOf st == 0) = true := by
        have t : (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = false := not
        rw [z] at t
        simpa using t
      exact ⟨selU, 0, .b18 (rip.trans (by decide +kernel)) fill' (beq_iff_eq.mp zero),
        mem.of_same fun a _ _ => same a⟩
  | b18 ip fill sig =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d18 (d := .rdx) (fun _ => rfl)
      W4011a0P19.write405d18 inv sel ip run
    have rsp := rspAt ip (by decide)
    have v : u.regValue .rdx = (memLoad s.external (s.regValue .rsp + 0xf4) 32).setWidth 64 := eff.writes
    have place : (s.regValue .rsp + 0xf4).toNat = 0x447ac4 := by rw [rsp]; decide
    have load : memLoad s.external (s.regValue .rsp + 0xf4) 32 = st :=
      Word.load mc sel (by decide) (by rw [place]; exact mem.status) (by omega) (by omega)
    exact ⟨selU, 0, .b1f eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) sig
      (by rw [v, load, low32_zext]), mem.of_same fun a _ _ => same a⟩
  | b1f ip fill sig edx =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d1f (d := .rdx) (fun _ => rfl)
      W4011a0P19.write405d1f inv sel ip run
    have v : u.regValue .rdx = ((s.regValue .rdx).setWidth 32 >>> 8).setWidth 64 := eff.writes
    exact ⟨selU, 0, .b22 eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) sig
      (by rw [v, low8_zext, edx]; rfl), mem.of_same fun a _ _ => same a⟩
  | b22 ip fill sig dl =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d22 (d := .r8) (fun _ => rfl)
      W4011a0P19.write405d22 inv sel ip run
    have f : (StatusFlagsOutcome.ofStatusFlags (cmpSpec ((s.regValue .rdx).setWidth 8) (1 : BitVec 8))).Allows
        (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
    rw [dl] at f
    exact ⟨selU, 0, .b25 eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) sig
      (by rw [regs .rdx (by decide)]; exact dl) (zf_cmp f), mem.of_same fun a _ _ => same a⟩
  | b25 ip fill sig dl z =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d25 (d := .rax) (fun _ => rfl)
      W4011a0P19.write405d25 inv sel ip run
    have v : u.regValue .rax = 0x31 := eff.writes
    exact ⟨selU, 0, .b2a eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) sig
      (by rw [regs .rdx (by decide)]; exact dl) (by rw [flags_of_effect eff rfl]; exact z)
      (by rw [v]; rfl), mem.of_same fun a _ _ => same a⟩
  | b2a ip fill sig dl z eax =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d2a (d := .rcx) (fun _ => rfl)
      W4011a0P19.write405d2a inv sel ip run
    have v : u.regValue .rcx = 0x45 := eff.writes
    exact ⟨selU, 0, .b2f eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) sig
      (by rw [regs .rdx (by decide)]; exact dl) (by rw [flags_of_effect eff rfl]; exact z)
      (by rw [regs .rax (by decide)]; exact eax) (by rw [v]; rfl), mem.of_same fun a _ _ => same a⟩
  | b2f ip fill sig dl z eax ecx =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d2f (d := .rcx) (fun _ => rfl)
      W4011a0P19.write405d2f inv sel ip run
    have v : u.regValue .rcx = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then (s.regValue .rax).setWidth 32
        else (s.regValue .rcx).setWidth 32).setWidth 64 := eff.writes
    have zz : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = (exitOf st == 1) := z
    exact ⟨selU, 0, .b32 eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) sig
      (by rw [regs .rdx (by decide)]; exact dl)
      (by rw [v, low32_zext, zz, eax, ecx]; simp only [beq_iff_eq]),
      mem.of_same fun a _ _ => same a⟩
  | b32 ip fill sig dl ecx =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d32 (d := .r8) (fun _ => rfl)
      W4011a0P19.write405d32 inv sel ip run
    have f : (testFlags ((s.regValue .rdx).setWidth 8 &&& (s.regValue .rdx).setWidth 8)).Allows
        (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
    have z := zf_test f
    rw [dl] at z
    exact ⟨selU, 0, .b34 eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) sig
      (by rw [regs .rcx (by decide)]; exact ecx) z, mem.of_same fun a _ _ => same a⟩
  | b34 ip fill sig ecx z =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d34 (d := .rax) (fun _ => rfl)
      W4011a0P19.write405d34 inv sel ip run
    have v : u.regValue .rax = 0x30 := eff.writes
    exact ⟨selU, 0, .b39 eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) sig
      (by rw [regs .rcx (by decide)]; exact ecx) (by rw [flags_of_effect eff rfl]; exact z)
      (by rw [v]; rfl), mem.of_same fun a _ _ => same a⟩
  | b39 ip fill sig ecx z eax =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d39 (d := .rax) (fun _ => rfl)
      W4011a0P19.write405d39 inv sel ip run
    have v : u.regValue .rax = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then (s.regValue .rcx).setWidth 32
        else (s.regValue .rax).setWidth 32).setWidth 64 := eff.writes
    have zz : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = !(exitOf st == 0) := congrArg (!·) z
    have al : (u.regValue .rax).setWidth 8 = endByte st := by
      rw [v, zz, ecx, eax]
      have n9 : ¬ sigOf st = 9 := by rw [sig]; decide
      have n0 : ¬ sigOf st ≠ 0 := fun other => other sig
      unfold endByte
      rw [ite_eq_right n9, ite_eq_right n0]
      by_cases e0 : exitOf st = 0
      · rw [e0]; decide
      · by_cases e1 : exitOf st = 1
        · rw [e1]; decide
        · rw [ite_eq_right e0, ite_eq_right e1, ite_eq_right e1, beq_eq_false_iff_ne.mpr e0]; decide
    exact ⟨selU, 0, .b3c eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) al,
      mem.of_same fun a _ _ => same a⟩
  | b3c ip fill al =>
    obtain ⟨ext, gpr, fl, _, _, rip⟩ := jmp8_exact_step 0x0c mc sel ip (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) run
    obtain ⟨selU, regs, flags⟩ := jump_view sel ext gpr fl
    have same := fun a => (W4011a0P19.write405d3c inv sel ip run).1 a (fun write => write)
    exact ⟨selU, 0, .b4a (rip.trans (by decide +kernel)) (fill.keep (regs .rbx) (regs .rsi))
      (by rw [regs .rax]; exact al), mem.of_same fun a _ _ => same a⟩
  | b48 ip fill sig =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d48 (d := .rax) (fun _ => rfl)
      W4011a0P19.write405d48 inv sel ip run
    have v : u.regValue .rax = mergeGPR 8 (0x4b : BitVec 8) (s.regValue .rax) := eff.writes
    exact ⟨selU, 0, .b4a eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide)))
      (by rw [v, setWidth_mergeGPR8]; unfold endByte; rw [ite_eq_left sig]), mem.of_same fun a _ _ => same a⟩
  | b4a ip fill al =>
    obtain ⟨eff, selU, regs, frame⟩ := store_step F4011a0P19.row405d4a (fun _ => rfl) (fun _ => rfl)
      W4011a0P19.write405d4a inv sel ip run fill.rbx (lo := 0x5510f4) (by decide) (by decide)
    have stored : memLoad u.external (s.regValue .rbx + (0x1030b4 : BitVec 32).signExtend 64) 8 =
        (s.regValue .rax).setWidth 8 := eff.writes
    have place : s.regValue .rbx + (0x1030b4 : BitVec 32).signExtend 64 = 0x5510f4 := by
      rw [fill.rbx]; decide
    rw [place, al] at stored
    have word := Word.stored mu selU stored (by decide) (by decide)
    refine ⟨selU, 1, .b50 eff.rip (fill.keep (regs .rbx) (regs .rsi)),
      mem.store (lo := 0x5510f4) (width := 1) (by omega) frame ?_ (fun k _ _ => by omega)⟩
    intro k lo hi
    obtain rfl : k = 3 := by omega
    exact (word 0 (by decide)).trans (shape fill.path).ending.symm
  | b50 ip fill =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d50 (d := .r8) (fun _ => rfl)
      W4011a0P19.write405d50 inv sel ip run
    have rsp := rspAt ip (by decide)
    have f : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (memLoad s.external (s.regValue .rsp + 0xc8) 64) 0)).Allows
        (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
    have place : (s.regValue .rsp + 0xc8).toNat = 0x447a98 := by rw [rsp]; decide
    have load : memLoad s.external (s.regValue .rsp + 0xc8) 64 = ov :=
      Word.load mc sel (by decide) (by rw [place]; exact mem.over fill.path) (by omega) (by omega)
    rw [load] at f
    exact ⟨selU, 1, .b59 eff.rip (fill.keep (regs .rbx (by decide)) (regs .rsi (by decide))) (zf_cmp f),
      mem.of_same fun a _ _ => same a⟩
  | b59 ip fill z =>
    obtain ⟨eff, selU, regs, frame⟩ := store_step F4011a0P19.row405d59 (fun _ => rfl) (fun _ => rfl)
      W4011a0P19.write405d59 inv sel ip run fill.rbx (lo := 0x5510f5) (by decide) (by decide)
    have stored : memLoad u.external (s.regValue .rbx + (0x1030b5 : BitVec 32).signExtend 64) 8 =
        (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0) := eff.writes
    have place : s.regValue .rbx + (0x1030b5 : BitVec 32).signExtend 64 = 0x5510f5 := by
      rw [fill.rbx]; decide
    have zz : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = !(ov == 0) := congrArg (!·) z
    have value : (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then (1 : BitVec 8) else 0) =
        if ov = 0 then (0 : BitVec 8) else 1 := by
      rw [zz]
      by_cases e : ov = 0
      · rw [e]; decide
      · rw [ite_eq_right e, beq_eq_false_iff_ne.mpr e]; decide
    rw [place, value] at stored
    have word := Word.stored mu selU stored (by decide) (by decide)
    refine ⟨selU, 2, .b60 eff.rip (fill.keep (regs .rbx) (regs .rsi)),
      mem.store (lo := 0x5510f5) (width := 1) (by omega) frame ?_ (fun k _ _ => by omega)⟩
    intro k lo hi
    obtain rfl : k = 4 := by omega
    exact (word 0 (by decide)).trans (shape fill.path).over.symm
  | b60 ip fill =>
    obtain ⟨eff, selU, regs, frame⟩ := store_step F4011a0P19.row405d60 (fun _ => rfl) (fun _ => rfl)
      W4011a0P19.write405d60 inv sel ip run fill.rbx (lo := 0x5510f6) (by decide) (by decide)
    have stored : memLoad u.external (s.regValue .rbx + (0x1030b6 : BitVec 32).signExtend 64) 32 =
        (s.regValue .rsi).setWidth 32 := eff.writes
    have place : s.regValue .rbx + (0x1030b6 : BitVec 32).signExtend 64 = 0x5510f6 := by
      rw [fill.rbx]; decide
    rw [place, fill.rsi] at stored
    have word := Word.stored mu selU stored (by decide) (by decide)
    refine ⟨selU, 3, .doneB eff.rip fill.path,
      mem.store (lo := 0x5510f6) (width := 4) (by omega) frame ?_ (fun k _ _ => by omega)⟩
    intro k lo hi
    obtain ⟨t, rfl⟩ : ∃ t, k = 5 + t := ⟨k - 5, by omega⟩
    have at_ : 0x5510f1 + (5 + t) = 0x5510f6 + t := by omega
    rw [at_]
    exact (word t (by change t < 4; omega)).trans ((shape fill.path).length t (by omega)).symm
  | doneB ip path =>
    obtain ⟨eff, selU, regs, same⟩ := reg_step F4011a0P19.row405d66 (d := .rdi) (fun _ => rfl)
      W4011a0P19.write405d66 inv sel ip run
    exact ⟨selU, 3, .gone eff.rip 3, mem.of_same fun a _ _ => same a⟩
  | gone ip j => exact (on ip).elim

/-- At 0x405d66 the header is done: on the marker path nothing was stored, on the output path all
three stores were made. -/
theorem Stage.at_end {pc : BitVec 64} {reg : Syntax.Reg → BitVec 64} {zf : Bool} {j : Nat}
    (stage : Stage c ov st n pc reg zf j) (ip : pc = 0x405d66) : (c = 1 ∧ j = 0) ∨ (c ≠ 1 ∧ j = 3) := by
  subst ip
  cases stage
  case doneA _ path => exact .inl ⟨path, rfl⟩
  case doneB _ path => exact .inr ⟨path, rfl⟩
  all_goals (exfalso; revert ‹(0x405d66 : BitVec 64) = _›; decide)

end

section
variable (machine : Receive.ReachedMachineInv) (source : ReachedSource) (hdr : RowHolds Hdr)
  (joined : ChildJoin)
include machine source hdr joined

/-- The step at the child join: the header is complete, the record holds the reply plaintext. -/
theorem entry_child : Entry 0x405d66 := by
  intro h s w i u es inv sel pc run
  have ip : s.RIP = 0x405d66 := BitVec.toNat_inj.mp pc
  have since := hdr inv (ThreadContext.capture s) (here_capture sel)
    ⟨⟨0x405d48, 0x405d66, []⟩, by simp [Hdr], by change 0x405d48 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x405d66; omega, List.nil_prefix⟩
  obtain ⟨h0, s0, u0, i0, es0, w0, w1, inv0, sel0, anchor, step0, inv1, wait, carry⟩ :=
    since_frame machine rfl Hdr_quiet inv since
  have landed : Control.selected u0 ∧ u0.RIP = 0x405cf0 := by
    obtain ⟨p, mem, lo, hi, _⟩ := anchor
    change p.lo ≤ s0.RIP.toNat at lo
    change s0.RIP.toNat ≤ p.hi at hi
    simp only [Hdr, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have ip0 : s0.RIP = 0x405cec := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
      obtain ⟨ext, gpr, fl, _, _, rip⟩ := jmp8_exact_step 0x02 inv0.endpoint.refined.machine sel0 ip0
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) step0
      exact ⟨(jump_view sel0 ext gpr fl).1, rip.trans (by decide +kernel)⟩
    · have ip0 : s0.RIP = 0x405cee := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
      obtain ⟨eff, selU, _, _⟩ := reg_step F4011a0P19.row405cee (d := .rsi) (fun _ => rfl)
        W4011a0P19.write405cee inv0 sel0 ip0 step0
      exact ⟨selU, eff.rip⟩
  obtain ⟨keys, j, r, f, m, c, ov, st, n, waiting, sealed, count, status, saved, pathA, pathB⟩ :=
    joined inv1 landed.1 landed.2
  have walked : ∀ v, Here s v →
      ∃ j, Stage c ov st n v.RIP v.get (StatusFlags.ofRFLAGS v.RFLAGS).ZF j ∧ Mem c ov st m j s := by
    refine carry (J := fun t => ∀ v, Here t v →
      ∃ j, Stage c ov st n v.RIP v.get (StatusFlags.ofRFLAGS v.RFLAGS).ZF j ∧ Mem c ov st m j t) ?_ ?_
    · intro v here
      cases here_selected landed.1 here
      refine ⟨0, .cmp landed.2 (fun p => (pathB p).2.1),
        ⟨count, status, saved, fun p => (pathB p).1, fun k hk final => ?_⟩⟩
      by_cases one : c = 1
      · exact pathA one k hk
      · rcases final with a | rest
        · exact absurd a one
        · exact (pathB one).2.2.2 k hk (by omega)
    · intro h1 x wa wb ia ib stay prev
      have step := reached_edge ib.reached x (by simp)
      by_cases own : ∃ i, x.decision = .run i ∧ Control.selected x.before
      · obtain ⟨i1, dec, selX⟩ := own
        obtain ⟨sx, dx, ux, ex⟩ := x
        have dec' : dx = .run i1 := dec
        subst dec'
        obtain ⟨j1, stage, mem⟩ := prev _ (here_capture selX)
        have on : sx.RIP ≠ 0x405d69 := by
          intro at69
          have nat : sx.RIP.toNat = 0x405d69 := by rw [at69]; rfl
          obtain ⟨p, mem, lo, hi, _⟩ := stay _ (here_capture selX)
            (by change ReleasePC.reached sx.RIP.toNat = true; rw [nat]; decide +kernel)
          change sx.RIP.toNat ≤ p.hi at hi
          rw [nat] at hi
          simp only [Hdr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl <;> exact absurd hi (by decide)
        obtain ⟨selU, j2, stage2, mem2⟩ := stage_step (fun p => (pathB p).2.2.1) ia selX step ib on stage mem
        intro v here
        cases here_selected selU here
        exact ⟨j2, stage2, mem2⟩
      · have free := free_of_stay source Hdr_free ia stay
        obtain ⟨back, bytes⟩ := peer_view source ia step (fun i dec selX => own ⟨i, dec, selX⟩) free
        intro v here
        obtain ⟨j1, stage, mem⟩ := prev v (back v here)
        exact ⟨j1, stage, mem.of_same bytes⟩
  obtain ⟨j1, stage, mem⟩ := walked _ (here_capture sel)
  have record : Rec s m := by
    rcases stage.at_end ip with ⟨path, _⟩ | ⟨path, rfl⟩
    · exact fun k hk => mem.body k hk (.inl path)
    · exact fun k hk => mem.body k hk (.inr (by omega))
  exact ⟨keys, j, r, f, m, wait waiting, sealed, record.unwritten W4011a0P19.write405d66 inv sel ip run⟩

end

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain

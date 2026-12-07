import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxSteps
import ProvableZdr.Gate.Proof.ReceiveWeightsWord

/-! # `Dec::map_max` after `head` returns: one PID-1 step at each position

`H` is the state after `head`'s RET (`RIP = 0x4062c2`). `head`'s result is the local at
`0x4479a8` (tag), `0x4479b0` (major), `0x4479b8` (value). Until `map_max` stores its result the
bytes are `H`'s (`Same`); after, they are `H`'s outside `[o, o + 0x10)` (`Out`). The tracks:
* `Err` from `head` (tag 1): `c2 c7e c9 ce ea ed ef f1 f5 f6`, result tag 1;
* not a map (major ≠ 5): `c2 c7o d0 d2 d7 ea …`, tag 1;
* a map with count > 1: `… d9 de e2 e4 e8 ed …`, tag 1;
* a map with count ≤ 1: `… e2 f7 fb fd ff g3 g4`, tag 0 and the count at `o + 8`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess X86.Helpers CallSetup
open ProvableZdr.Gate.Proof.AttestEnc CryptoBridge

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-! ### Facts -/

/-- The output lies above `map_max`'s frame, inside the BSS. -/
structure OutOk (A : Act) : Prop where
  lo : 0x4479d0 ≤ A.o
  hi : A.o + 0x10 ≤ 0x554728

/-- `head` read a map head (major 5) with value `v`, ending at `p`. -/
def OkMap (A : Act) (H : KernelState) (v p : Nat) : Prop :=
  Control.gateByte H 0x4479b0 = some 5 ∧ AttestWord H 0x4479b8 (BitVec.ofNat 64 v) ∧ v < 2 ^ 64 ∧
    DecAt H A.d A.b A.raw p ∧ CborHead A.raw A.pos 5 = some (v, p)

/-- `head`'s `Ok`. -/
def HOk (A : Act) (H : KernelState) : Prop :=
  Control.gateByte H 0x4479a8 = some 0 ∧ ∃ m : UInt8, Control.gateByte H 0x4479b0 = some m ∧
    (m.toNat = 5 → ∃ v p, OkMap A H v p)

/-- The bytes are `H`'s. -/
def Same (H t : KernelState) : Prop := ∀ x, Control.gateByte t x = Control.gateByte H x

/-- The bytes are `H`'s outside the output. -/
def Out (A : Act) (H t : KernelState) : Prop :=
  ∀ x, ¬ (A.o ≤ x ∧ x < A.o + 0x10) → Control.gateByte t x = Control.gateByte H x

/-- `rsp` and `rbx` inside the body. -/
def Fx (A : Act) (t : KernelState) : Prop :=
  t.regValue .rsp = 0x4479a0 ∧ t.regValue .rbx = BitVec.ofNat 64 A.o

/-- The count is stored. -/
def OkW (A : Act) (H t : KernelState) : Prop :=
  ∃ v p, OkMap A H v p ∧ v ≤ 1 ∧ AttestWord t (A.o + 8) (BitVec.ofNat 64 v)

/-- Positions after `head` returned. -/
inductive Post where
  | c2 | c7e | c7o | c9 | ce | d0 | d2 | d7 | d9 | de | e2 | e4 | e8 | ea | ed | ef | f1 | f5 | f6
  | f7 | fb | fd | ff | g3 | g4
  deriving DecidableEq

def Post.holds (A : Act) (H : KernelState) : Post → KernelState → Prop
  | .c2, t => t.RIP = 0x4062c2 ∧ Fx A t ∧ Same H t ∧
      (Control.gateByte H 0x4479a8 = some 1 ∨ HOk A H)
  | .c7e, t => t.RIP = 0x4062c7 ∧ Fx A t ∧ Same H t ∧ (StatusFlags.ofRFLAGS t.RFLAGS).ZF = true
  | .c7o, t => t.RIP = 0x4062c7 ∧ Fx A t ∧ Same H t ∧ (StatusFlags.ofRFLAGS t.RFLAGS).ZF = false ∧
      HOk A H
  | .c9, t => t.RIP = 0x4062c9 ∧ Fx A t ∧ Same H t
  | .ce, t => t.RIP = 0x4062ce ∧ Fx A t ∧ Same H t
  | .d0, t => t.RIP = 0x4062d0 ∧ Fx A t ∧ Same H t ∧ HOk A H
  | .d2, t => t.RIP = 0x4062d2 ∧ Fx A t ∧ Same H t ∧ HOk A H
  | .d7, t => t.RIP = 0x4062d7 ∧ Fx A t ∧ Same H t ∧
      ((StatusFlags.ofRFLAGS t.RFLAGS).ZF = true → ∃ v p, OkMap A H v p)
  | .d9, t => t.RIP = 0x4062d9 ∧ Fx A t ∧ Same H t ∧ ∃ v p, OkMap A H v p
  | .de, t => t.RIP = 0x4062de ∧ Fx A t ∧ Same H t ∧
      ∃ v p, OkMap A H v p ∧ t.regValue .rax = BitVec.ofNat 64 v
  | .e2, t => t.RIP = 0x4062e2 ∧ Fx A t ∧ Same H t ∧
      ∃ v p, OkMap A H v p ∧ t.regValue .rax = BitVec.ofNat 64 v ∧
        (condHolds 6 (StatusFlags.ofRFLAGS t.RFLAGS) = true ↔ v ≤ 1)
  | .e4, t => t.RIP = 0x4062e4 ∧ Fx A t ∧ Same H t
  | .e8, t => t.RIP = 0x4062e8 ∧ Fx A t ∧ Out A H t
  | .ea, t => t.RIP = 0x4062ea ∧ Fx A t ∧ Same H t
  | .ed, t => t.RIP = 0x4062ed ∧ Fx A t ∧ Out A H t
  | .ef, t => t.RIP = 0x4062ef ∧ Fx A t ∧ Out A H t ∧ (t.regValue .rax).setWidth 8 = 1
  | .f1, t => t.RIP = 0x4062f1 ∧ Fx A t ∧ Out A H t ∧ Control.gateByte t A.o = some 1
  | .f5, t => t.RIP = 0x4062f5 ∧ t.regValue .rsp = 0x4479c0 ∧ Out A H t ∧
      Control.gateByte t A.o = some 1
  | .f6, t => t.RIP = 0x4062f6 ∧ t.regValue .rsp = 0x4479c8 ∧
      t.regValue .rbx = A.s.regValue .rbx ∧ Out A H t ∧ Control.gateByte t A.o = some 1
  | .f7, t => t.RIP = 0x4062f7 ∧ Fx A t ∧ Same H t ∧
      ∃ v p, OkMap A H v p ∧ t.regValue .rax = BitVec.ofNat 64 v ∧ v ≤ 1
  | .fb, t => t.RIP = 0x4062fb ∧ Fx A t ∧ Out A H t ∧ OkW A H t
  | .fd, t => t.RIP = 0x4062fd ∧ Fx A t ∧ Out A H t ∧ OkW A H t ∧ (t.regValue .rax).setWidth 8 = 0
  | .ff, t => t.RIP = 0x4062ff ∧ Fx A t ∧ Out A H t ∧ OkW A H t ∧ Control.gateByte t A.o = some 0
  | .g3, t => t.RIP = 0x406303 ∧ t.regValue .rsp = 0x4479c0 ∧ Out A H t ∧ OkW A H t ∧
      Control.gateByte t A.o = some 0
  | .g4, t => t.RIP = 0x406304 ∧ t.regValue .rsp = 0x4479c8 ∧
      t.regValue .rbx = A.s.regValue .rbx ∧ Out A H t ∧ OkW A H t ∧ Control.gateByte t A.o = some 0

/-- One step to a next position, keeping the stack. -/
def Next (A : Act) (H : KernelState) (e : Edge) : Prop :=
  KernelTables e.before e.after ∧ stackChange e = .keep ∧
    ∃ q : Post, q.holds A H e.after ∧ Saved5 A e.after

/-! ### Bytes and words -/

theorem byte_load {h s} (m : Control.MachineControl h s) (on : Control.selected s) {a : BitVec 64}
    {v : UInt8} (g : Control.gateByte s a.toNat = some v) (lo : 0x408000 ≤ a.toNat)
    (hi : a.toNat < 0x554728) : (memLoad s.external a 8).toNat = v.toNat := by
  have mine := Receive.weights_bss_word_byte m on a (memLoad s.external a 8) rfl 0 (by decide)
    (by omega) (by omega)
  rw [Nat.add_zero, g] at mine
  rw [Option.some.inj mine]
  have lt : (memLoad s.external a 8).toNat < 256 := (memLoad s.external a 8).isLt
  simp only [storedByte, Nat.mul_zero, Nat.shiftRight_zero]
  change _ = (BitVec.ofNat 8 _).toNat
  rw [BitVec.toNat_ofNat]
  omega

theorem byte_store {h u} (m : Control.MachineControl h u) (on : Control.selected u) {a : BitVec 64}
    {x : BitVec 8} (st : memLoad u.external a 8 = x) (lo : 0x408000 ≤ a.toNat)
    (hi : a.toNat < 0x554728) : Control.gateByte u a.toNat = some (storedByte x 0) := by
  have := Receive.weights_bss_word_byte m on a x st 0 (by decide) (by omega) (by omega)
  simpa using this

theorem store_in {n : Nat} {addr : BitVec 64} {v : BitVec n} {a : Nat} (eq : addr.toNat = a)
    (room : a + n / 8 ≤ 2 ^ 64) (w : Nat × UInt8)
    (hw : w ∈ writeBytes ⟨(Operand.mem addr : Operand n), v⟩) : a ≤ w.1 ∧ w.1 < a + n / 8 := by
  simp only [writeBytes, List.mem_map, List.mem_range] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  have hadd : (addr + BitVec.ofNat 64 k).toNat = a + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, eq, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [hadd]
  omega

/-- A store inside `[o, o + 0x10)` misses every byte outside it. -/
theorem store_out {n : Nat} {addr : BitVec 64} {v : BitVec n} {o a : Nat} (eq : addr.toNat = a)
    (lo : o ≤ a) (hi : a + n / 8 ≤ o + 0x10) (fits : o + 0x10 ≤ 0x554728) {x : Nat}
    (hx : ¬ (o ≤ x ∧ x < o + 0x10)) (w : Nat × UInt8)
    (hw : w ∈ writeBytes ⟨(Operand.mem addr : Operand n), v⟩ ++ []) : w.1 ≠ x := by
  rw [List.append_nil] at hw
  have := store_in eq (by omega) w hw
  omega

theorem add_toNat {x k : Nat} (h : x + k < 2 ^ 64) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 k).toNat = x + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

theorem ofNat_toNat {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem cond6 (f : StatusFlags) : condHolds 6 f = (f.CF || f.ZF) := by
  cases f; rfl

theorem low_mov8 (x : BitVec 64) (v : BitVec 8) : (mergeGPR 8 v x).setWidth 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [mergeGPR, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  rw [ite_cond_eq_false _ _ (by decide), getLsbD_setSlice _ 0 8 _ k (by omega)]
  simp [hk]

theorem Saved5.of_gpr {A : Act} {t u : KernelState} (g : u.GPR = t.GPR) (k : Saved5 A t) :
    Saved5 A u :=
  k.of_regs fun r _ _ _ _ => reg_of_gpr g r

/-! ### The steps -/

section Steps
variable {A : Act} {H : KernelState} {h : List Edge} {t u : KernelState} {w : Cursor}

theorem step_c2 {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.c2.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, res⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062c2 m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062c2 inv on (by rw [pc]; rfl) step
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (cmpSpec (memLoad t.external (t.regValue .rsp + 8) 8) 1).ZF := eff.flags.2.2.2.1
  rw [sp, cmp_zf_eq, show (0x4479a0 : BitVec 64) + 8 = 0x4479a8 by decide] at z
  have fx : Fx A u := ⟨(regs .rsp (by simp)).trans sp, (regs .rbx (by simp)).trans bx⟩
  have sameU : Same H u := fun x => (same' x).trans (same x)
  have keptU : Saved5 A u := kept.of_regs fun r _ _ _ _ => regs r (by simp)
  refine ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel), ?_⟩
  rcases res with err | ok
  · have rd := byte_load m on (a := 0x4479a8) ((same _).trans err) (by decide) (by decide)
    refine ⟨.c7e, ⟨eff.rip, fx, sameU, ?_⟩, keptU⟩
    rw [z, rd]; rfl
  · have rd := byte_load m on (a := 0x4479a8) ((same _).trans ok.1) (by decide) (by decide)
    refine ⟨.c7o, ⟨eff.rip, fx, sameU, ?_, ok⟩, keptU⟩
    rw [z, rd]; rfl

theorem step_c7e {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.c7e.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, zf⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, _, fall⟩ := attest_jcc8_step 5 0x07 m on (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have rip : u.RIP = 0x4062c9 := by rw [fall (by rw [AttestEnc.condHolds_5, zf]; rfl), pc]; rfl
  exact ⟨by unfold KernelTables; rw [ext], stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .c9, ⟨rip, ⟨(reg_of_gpr gpr _).trans sp, (reg_of_gpr gpr _).trans bx⟩,
      fun x => (gateByte_of_ext ext x).trans (same x)⟩, kept.of_gpr gpr⟩

theorem step_c7o {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.c7o.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, zf, ok⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, taken, _⟩ := attest_jcc8_step 5 0x07 m on (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have rip : u.RIP = 0x4062d0 := by rw [taken (by rw [AttestEnc.condHolds_5, zf]; rfl), pc]; rfl
  exact ⟨by unfold KernelTables; rw [ext], stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .d0, ⟨rip, ⟨(reg_of_gpr gpr _).trans sp, (reg_of_gpr gpr _).trans bx⟩,
      fun x => (gateByte_of_ext ext x).trans (same x), ok⟩, kept.of_gpr gpr⟩

theorem step_c9 {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.c9.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062c9 m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062c9 inv on (by rw [pc]; rfl) step
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .ce, ⟨eff.rip, ⟨(regs .rsp (by decide)).trans sp, (regs .rbx (by decide)).trans bx⟩,
      fun x => (same' x).trans (same x)⟩,
    kept.of_regs fun r _ h2 _ _ => regs r (by simpa using h2)⟩

theorem step_ce {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.ce.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, r⟩ := Proof.CallSetup.JumpForm.step_exact (.jmp8 0x1a) m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have rip : u.RIP = 0x4062ea := by
    have r' : u.RIP = (JumpForm.jmp8 0x1a).target t.RIP := r
    rw [r', pc]; rfl
  exact ⟨by unfold KernelTables; rw [ext], stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .ea, ⟨rip, ⟨(reg_of_gpr gpr _).trans sp, (reg_of_gpr gpr _).trans bx⟩,
      fun x => (gateByte_of_ext ext x).trans (same x)⟩, kept.of_gpr gpr⟩

theorem step_d0 {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.d0.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, ok⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062d0 m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062d0 inv on (by rw [pc]; rfl) step
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .d2, ⟨eff.rip, ⟨(regs .rsp (by decide)).trans sp, (regs .rbx (by decide)).trans bx⟩,
      fun x => (same' x).trans (same x), ok⟩,
    kept.of_regs fun r _ h2 _ _ => regs r (by simpa using h2)⟩

theorem step_d2 {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.d2.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, ok⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062d2 m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062d2 inv on (by rw [pc]; rfl) step
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (cmpSpec (memLoad t.external (t.regValue .rsp + 0x10) 8) 5).ZF := eff.flags.2.2.2.1
  rw [sp, cmp_zf_eq, show (0x4479a0 : BitVec 64) + 0x10 = 0x4479b0 by decide] at z
  obtain ⟨_, mj, major, map⟩ := ok
  have rd := byte_load m on (a := 0x4479b0) ((same _).trans major) (by decide) (by decide)
  rw [rd] at z
  refine ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .d7, ⟨eff.rip, ⟨(regs .rsp (by simp)).trans sp, (regs .rbx (by simp)).trans bx⟩,
      fun x => (same' x).trans (same x), fun yes => map ?_⟩,
    kept.of_regs fun r _ _ _ _ => regs r (by simp)⟩
  rw [z] at yes
  exact of_decide_eq_true yes

theorem step_d7 {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.d7.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, map⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, taken, fall⟩ := attest_jcc8_step 5 0x11 m on (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have fx : Fx A u := ⟨(reg_of_gpr gpr _).trans sp, (reg_of_gpr gpr _).trans bx⟩
  have sameU : Same H u := fun x => (gateByte_of_ext ext x).trans (same x)
  refine ⟨by unfold KernelTables; rw [ext], stackChange_of_keepPC (by rw [pc]; decide +kernel), ?_⟩
  cases zf : (StatusFlags.ofRFLAGS t.RFLAGS).ZF with
  | true =>
    have rip : u.RIP = 0x4062d9 := by rw [fall (by rw [AttestEnc.condHolds_5, zf]; rfl), pc]; rfl
    exact ⟨.d9, ⟨rip, fx, sameU, map zf⟩, kept.of_gpr gpr⟩
  | false =>
    have rip : u.RIP = 0x4062ea := by rw [taken (by rw [AttestEnc.condHolds_5, zf]; rfl), pc]; rfl
    exact ⟨.ea, ⟨rip, fx, sameU⟩, kept.of_gpr gpr⟩

theorem step_d9 {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.d9.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, v, p, map⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062d9 m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062d9 inv on (by rw [pc]; rfl) step
  have ld : u.regValue .rax = memLoad t.external (t.regValue .rsp + 0x18) 64 := eff.writes
  rw [sp, show (0x4479a0 : BitVec 64) + 0x18 = 0x4479b8 by decide] at ld
  have word : AttestWord t (0x4479b8 : BitVec 64).toNat (BitVec.ofNat 64 v) :=
    word_of_same map.2.1 fun x _ _ => same x
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .de, ⟨eff.rip, ⟨(regs .rsp (by decide)).trans sp, (regs .rbx (by decide)).trans bx⟩,
      fun x => (same' x).trans (same x), v, p, map,
      ld.trans (AttestWord.memLoad_eq m on word (by decide) (by decide))⟩,
    kept.of_regs fun r _ h2 _ _ => regs r (by simpa using h2)⟩

theorem step_de {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.de.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, v, p, map, ax⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062de m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062de inv on (by rw [pc]; rfl) step
  have c : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      (cmpSpec (t.regValue .rax) ((1 : BitVec 8).signExtend 64)).CF := eff.flags.1
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (cmpSpec (t.regValue .rax) ((1 : BitVec 8).signExtend 64)).ZF := eff.flags.2.2.2.1
  have vt : (t.regValue .rax).toNat = v := by rw [ax]; exact ofNat_toNat map.2.2.1
  have one : ((1 : BitVec 8).signExtend 64).toNat = 1 := by decide
  rw [cmp_cf_eq, vt, one] at c
  rw [cmp_zf_eq, vt, one] at z
  refine ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .e2, ⟨eff.rip, ⟨(regs .rsp (by simp)).trans sp, (regs .rbx (by simp)).trans bx⟩,
      fun x => (same' x).trans (same x), v, p, map, (regs .rax (by simp)).trans ax, ?_⟩,
    kept.of_regs fun r _ _ _ _ => regs r (by simp)⟩
  rw [cond6, c, z]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem step_e2 {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.e2.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, v, p, map, ax, cond⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, taken, fall⟩ := attest_jcc8_step 6 0x13 m on (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have fx : Fx A u := ⟨(reg_of_gpr gpr _).trans sp, (reg_of_gpr gpr _).trans bx⟩
  have sameU : Same H u := fun x => (gateByte_of_ext ext x).trans (same x)
  refine ⟨by unfold KernelTables; rw [ext], stackChange_of_keepPC (by rw [pc]; decide +kernel), ?_⟩
  cases c6 : condHolds 6 (StatusFlags.ofRFLAGS t.RFLAGS) with
  | true =>
    have rip : u.RIP = 0x4062f7 := by rw [taken c6, pc]; rfl
    exact ⟨.f7, ⟨rip, fx, sameU, v, p, map, (reg_of_gpr gpr _).trans ax, cond.mp c6⟩, kept.of_gpr gpr⟩
  | false =>
    have rip : u.RIP = 0x4062e4 := by rw [fall c6, pc]; rfl
    exact ⟨.e4, ⟨rip, fx, sameU⟩, kept.of_gpr gpr⟩

theorem step_e4 {i es} (ok : OutOk A) (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.e4.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, frame, _⟩ := row_step_mem Census.F4062b0.row4062e4 m on pc step
  have regs := Sub.Kept.RegRows.R4062b0.reg4062e4 inv on (by rw [pc]; rfl) step
  have addr : (t.regValue .rbx + 1).toNat = A.o + 1 := by
    rw [bx]; exact add_toNat (k := 1) (by have := ok.hi; omega)
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .e8, ⟨eff.rip, ⟨(regs .rsp (by simp)).trans sp, (regs .rbx (by simp)).trans bx⟩,
      fun x hx => (frame x fun wb hw => by
        change wb ∈ writeBytes ⟨(Operand.mem (t.regValue .rbx + 1) : Operand 8), _⟩ ++ [] at hw
        exact store_out addr (by omega) (by omega) ok.hi hx wb hw).trans (same x)⟩,
    kept.of_regs fun r _ _ _ _ => regs r (by simp)⟩

theorem step_e8 {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.e8.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, out⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, r⟩ := Proof.CallSetup.JumpForm.step_exact (.jmp8 0x03) m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have rip : u.RIP = 0x4062ed := by
    have r' : u.RIP = (JumpForm.jmp8 0x03).target t.RIP := r
    rw [r', pc]; rfl
  exact ⟨by unfold KernelTables; rw [ext], stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .ed, ⟨rip, ⟨(reg_of_gpr gpr _).trans sp, (reg_of_gpr gpr _).trans bx⟩,
      fun x hx => (gateByte_of_ext ext x).trans (out x hx)⟩, kept.of_gpr gpr⟩

theorem step_ea {i es} (ok : OutOk A) (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.ea.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, frame, _⟩ := row_step_mem Census.F4062b0.row4062ea m on pc step
  have regs := Sub.Kept.RegRows.R4062b0.reg4062ea inv on (by rw [pc]; rfl) step
  have addr : (t.regValue .rbx + 1).toNat = A.o + 1 := by
    rw [bx]; exact add_toNat (k := 1) (by have := ok.hi; omega)
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .ed, ⟨eff.rip, ⟨(regs .rsp (by simp)).trans sp, (regs .rbx (by simp)).trans bx⟩,
      fun x hx => (frame x fun wb hw => by
        change wb ∈ writeBytes ⟨(Operand.mem (t.regValue .rbx + 1) : Operand 8), _⟩ ++ [] at hw
        exact store_out addr (by omega) (by omega) ok.hi hx wb hw).trans (same x)⟩,
    kept.of_regs fun r _ _ _ _ => regs r (by simp)⟩

theorem step_ed {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.ed.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, out⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062ed m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062ed inv on (by rw [pc]; rfl) step
  have al : u.regValue .rax = mergeGPR 8 1 (t.regValue .rax) := eff.writes
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .ef, ⟨eff.rip, ⟨(regs .rsp (by decide)).trans sp, (regs .rbx (by decide)).trans bx⟩,
      fun x hx => (same' x).trans (out x hx), by rw [al]; exact low_mov8 _ _⟩,
    kept.of_regs fun r _ h2 _ _ => regs r (by simpa using h2)⟩

theorem step_ef {i es g} (ok : OutOk A) (inv : Invariant installed h t w) (on : Control.selected t)
    (mu : Control.MachineControl g u)
    (src : Post.ef.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, out, al⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, frame, _⟩ := row_step_mem Census.F4062b0.row4062ef m on pc step
  have regs := Sub.Kept.RegRows.R4062b0.reg4062ef inv on (by rw [pc]; rfl) step
  have addr : (t.regValue .rbx + 0).toNat = A.o := by
    rw [bx]; exact add_toNat (k := 0) (by have := ok.hi; omega)
  have st : memLoad u.external (t.regValue .rbx + 0) 8 = (t.regValue .rax).setWidth 8 := eff.writes
  rw [al] at st
  have tag := byte_store mu (selected_of_tables tbl on) st (by rw [addr]; have := ok.lo; omega)
    (by rw [addr]; have := ok.hi; omega)
  rw [addr] at tag
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .f1, ⟨eff.rip, ⟨(regs .rsp (by simp)).trans sp, (regs .rbx (by simp)).trans bx⟩,
      fun x hx => (frame x fun wb hw => by
        change wb ∈ writeBytes ⟨(Operand.mem (t.regValue .rbx + 0) : Operand 8), _⟩ ++ [] at hw
        exact store_out addr (by omega) (by omega) ok.hi hx wb hw).trans (out x hx),
      tag⟩,
    kept.of_regs fun r _ _ _ _ => regs r (by simp)⟩

theorem step_f1 {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.f1.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, _⟩, out, tag⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062f1 m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062f1 inv on (by rw [pc]; rfl) step
  have spU : u.regValue .rsp = 0x4479c0 := by
    have w : u.regValue .rsp = t.regValue .rsp + (0x20 : BitVec 8).signExtend 64 := eff.writes
    rw [w, sp]; rfl
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .f5, ⟨eff.rip, spU, fun x hx => (same' x).trans (out x hx), (same' _).trans tag⟩,
    kept.of_regs fun r h1 _ _ _ => regs r (by simpa using h1)⟩

theorem step_f5 {i es} (ok : OutOk A) (saved : AttestWord H 0x4479c0 (A.s.regValue .rbx))
    (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.f5.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, sp, out, tag⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062f5 m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062f5 inv on (by rw [pc]; rfl) step
  have w : u.regValue .rbx = memLoad t.external (t.regValue .rsp) 64 ∧
      u.regValue .rsp = t.regValue .rsp + 8 := eff.writes
  rw [sp] at w
  have word : AttestWord t 0x4479c0 (A.s.regValue .rbx) :=
    word_of_same saved fun x _ hx => out x (by have := ok.lo; omega)
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .f6, ⟨eff.rip, w.2, w.1.trans (AttestWord.memLoad_eq m on (a := 0x4479c0) word (by decide) (by decide)),
      fun x hx => (same' x).trans (out x hx), (same' _).trans tag⟩,
    kept.of_regs fun r h1 _ h3 _ => regs r (by simp [h1, h3])⟩

theorem step_f7 {i es g} (ok : OutOk A) (inv : Invariant installed h t w) (on : Control.selected t)
    (mu : Control.MachineControl g u)
    (src : Post.f7.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, same, v, p, map, ax, le⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, frame, _⟩ := row_step_mem Census.F4062b0.row4062f7 m on pc step
  have regs := Sub.Kept.RegRows.R4062b0.reg4062f7 inv on (by rw [pc]; rfl) step
  have addr : (t.regValue .rbx + 8).toNat = A.o + 8 := by
    rw [bx]; exact add_toNat (k := 8) (by have := ok.hi; omega)
  have st : memLoad u.external (t.regValue .rbx + 8) 64 = t.regValue .rax := eff.writes
  rw [ax] at st
  have word := AttestWord.of_memLoad mu (selected_of_tables tbl on) st
    (by rw [addr]; have := ok.lo; omega) (by rw [addr]; have := ok.hi; omega)
  rw [addr] at word
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .fb, ⟨eff.rip, ⟨(regs .rsp (by simp)).trans sp, (regs .rbx (by simp)).trans bx⟩,
      fun x hx => (frame x fun wb hw => by
        change wb ∈ writeBytes ⟨(Operand.mem (t.regValue .rbx + 8) : Operand 64), _⟩ ++ [] at hw
        exact store_out addr (by omega) (by omega) ok.hi hx wb hw).trans (same x),
      v, p, map, le, word⟩,
    kept.of_regs fun r _ _ _ _ => regs r (by simp)⟩

theorem step_fb {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.fb.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, out, v, p, map, le, word⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062fb m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062fb inv on (by rw [pc]; rfl) step
  have zero : (u.regValue .rax).setWidth 8 = 0 := by
    have w : u.regValue .rax = (((t.regValue .rax).setWidth 32) ^^^
        ((t.regValue .rax).setWidth 32)).setWidth 64 := eff.writes
    rw [w]
    simp
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .fd, ⟨eff.rip, ⟨(regs .rsp (by decide)).trans sp, (regs .rbx (by decide)).trans bx⟩,
      fun x hx => (same' x).trans (out x hx), ⟨v, p, map, le, word_of_same word fun x _ _ => same' x⟩,
      zero⟩,
    kept.of_regs fun r _ h2 _ _ => regs r (by simpa using h2)⟩

theorem step_fd {i es g} (ok : OutOk A) (inv : Invariant installed h t w) (on : Control.selected t)
    (mu : Control.MachineControl g u)
    (src : Post.fd.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, bx⟩, out, ⟨v, p, map, le, word⟩, al⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, frame, _⟩ := row_step_mem Census.F4062b0.row4062fd m on pc step
  have regs := Sub.Kept.RegRows.R4062b0.reg4062fd inv on (by rw [pc]; rfl) step
  have addr : (t.regValue .rbx + 0).toNat = A.o := by
    rw [bx]; exact add_toNat (k := 0) (by have := ok.hi; omega)
  have st : memLoad u.external (t.regValue .rbx + 0) 8 = (t.regValue .rax).setWidth 8 := eff.writes
  rw [al] at st
  have tag := byte_store mu (selected_of_tables tbl on) st (by rw [addr]; have := ok.lo; omega)
    (by rw [addr]; have := ok.hi; omega)
  rw [addr] at tag
  have miss : ∀ x, ¬ (A.o ≤ x ∧ x < A.o + 1) → Control.gateByte u x = Control.gateByte t x :=
    fun x hx => frame x fun wb hw => by
      change wb ∈ writeBytes ⟨(Operand.mem (t.regValue .rbx + 0) : Operand 8), _⟩ ++ [] at hw
      rw [List.append_nil] at hw
      have := store_in addr (by have := ok.hi; omega) wb hw
      omega
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .ff, ⟨eff.rip, ⟨(regs .rsp (by simp)).trans sp, (regs .rbx (by simp)).trans bx⟩,
      fun x hx => (miss x (by omega)).trans (out x hx),
      ⟨v, p, map, le, word_of_same word fun x lo _ => miss x (by omega)⟩, tag⟩,
    kept.of_regs fun r _ _ _ _ => regs r (by simp)⟩

theorem step_ff {i es} (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.ff.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, ⟨sp, _⟩, out, ⟨v, p, map, le, word⟩, tag⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row4062ff m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg4062ff inv on (by rw [pc]; rfl) step
  have spU : u.regValue .rsp = 0x4479c0 := by
    have w : u.regValue .rsp = t.regValue .rsp + (0x20 : BitVec 8).signExtend 64 := eff.writes
    rw [w, sp]; rfl
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .g3, ⟨eff.rip, spU, fun x hx => (same' x).trans (out x hx),
      ⟨v, p, map, le, word_of_same word fun x _ _ => same' x⟩, (same' _).trans tag⟩,
    kept.of_regs fun r h1 _ _ _ => regs r (by simpa using h1)⟩

theorem step_g3 {i es} (ok : OutOk A) (saved : AttestWord H 0x4479c0 (A.s.regValue .rbx))
    (inv : Invariant installed h t w) (on : Control.selected t)
    (src : Post.g3.holds A H t) (kept : Saved5 A t) (step : Engine.step P t (.run i) = .next u es) :
    Next A H ⟨t, .run i, u, es⟩ := by
  obtain ⟨pc, sp, out, ⟨v, p, map, le, word⟩, tag⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same'⟩ := row_step_quiet Census.F4062b0.row406303 m on pc step rfl
  have regs := Sub.Kept.RegRows.R4062b0.reg406303 inv on (by rw [pc]; rfl) step
  have w : u.regValue .rbx = memLoad t.external (t.regValue .rsp) 64 ∧
      u.regValue .rsp = t.regValue .rsp + 8 := eff.writes
  rw [sp] at w
  have sw : AttestWord t 0x4479c0 (A.s.regValue .rbx) :=
    word_of_same saved fun x _ hx => out x (by have := ok.lo; omega)
  exact ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
    .g4, ⟨eff.rip, w.2, w.1.trans (AttestWord.memLoad_eq m on (a := 0x4479c0) sw (by decide) (by decide)),
      fun x hx => (same' x).trans (out x hx), ⟨v, p, map, le, word_of_same word fun x _ _ => same' x⟩,
      (same' _).trans tag⟩,
    kept.of_regs fun r h1 _ h3 _ => regs r (by simp [h1, h3])⟩

end Steps

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft

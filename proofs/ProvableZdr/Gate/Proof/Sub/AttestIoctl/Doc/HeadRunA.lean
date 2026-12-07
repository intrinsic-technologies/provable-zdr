import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadWalk

/-! # `Dec::head`: steps of the prologue and the head byte

One lemma per PC: from the facts at the position, the step keeps the stack (`stackChange = .keep`),
keeps PID 1 selected and gives the facts at the next position. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

/-! ### Arithmetic and windows -/

theorem Env.R_lt (E : Env) : E.R < 2 ^ 64 := (E.a.regValue .rsp).isLt

theorem ofNat_sub_ofNat {x j : Nat} (h : j ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 j = BitVec.ofNat 64 (x - j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  rw [show 2 ^ 64 - j + x = (x - j) + 2 ^ 64 by omega, Nat.add_mod_right]

theorem Env.sp_sub (E : Env) {k : Nat} (j : BitVec 64) (h : k + j.toNat ≤ E.R) :
    E.sp k - j = E.sp (k + j.toNat) := by
  unfold Env.sp
  rw [show j = BitVec.ofNat 64 j.toNat by simp, ofNat_sub_ofNat (by omega) (by have := E.R_lt; omega)]
  congr 1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt j.isLt]
  omega

theorem Env.sp_toNat (E : Env) (k : Nat) : (E.sp k).toNat = E.R - k :=
  toNat_ofNat_lt (by have := E.R_lt; omega)

/-- A write of `n` bytes at `A'` (`A' = A`) keeps every byte outside `[A, A+n)`. -/
theorem not_window {A' : BitVec 64} {A n z : Nat} (hA : A'.toNat = A) (room : A + n < 2 ^ 64)
    (hz : ¬ (A ≤ z ∧ z < A + n)) : ¬ ∃ j < n, z = (A' + BitVec.ofNat 64 j).toNat := by
  rintro ⟨j, hj, rfl⟩
  apply hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hA, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The BSS bounds of the stack window, the output and `Dec`. -/
theorem Env.Ok.top {E : Env} (ok : E.Ok) : E.R + 0x18 ≤ 0x554728 := by
  have := ok.ro; have := ok.oEnd; omega

theorem Env.sp_add (E : Env) {k : Nat} (c : BitVec 64) {j : Nat} (hc : c.toNat = 2 ^ 64 - j)
    (h : k + j ≤ E.R) (hj : 0 < j) : E.sp k + c = E.sp (k + j) := by
  apply BitVec.eq_of_toNat_eq
  have := E.R_lt
  rw [BitVec.toNat_add, E.sp_toNat, E.sp_toNat, hc,
    show E.R - k + (2 ^ 64 - j) = (E.R - (k + j)) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem Env.sp_add_pos (E : Env) {k : Nat} (c : BitVec 64) (hj : c.toNat ≤ k) (hk : k ≤ E.R) :
    E.sp k + c = E.sp (k - c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := E.R_lt
  rw [BitVec.toNat_add, E.sp_toNat, E.sp_toNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ### Jumps -/

theorem j405e84 : (JumpForm.jcc32 3 0x94).check 0x405e84 = true := by decide +kernel
theorem j405ea7 : (JumpForm.jcc8 4 0x1c).check 0x405ea7 = true := by decide +kernel
theorem j405eac : (JumpForm.jcc32 4 0x12b).check 0x405eac = true := by decide +kernel
theorem j405eb6 : (JumpForm.jcc8 3 0x28).check 0x405eb6 = true := by decide +kernel
theorem j405ec3 : (JumpForm.jmp8 0x14).check 0x405ec3 = true := by decide +kernel
theorem j405ecb : (JumpForm.jcc32 3 0x10c).check 0x405ecb = true := by decide +kernel
theorem j405edb : (JumpForm.jmp32 0x103).check 0x405edb = true := by decide +kernel
theorem j405eec : (JumpForm.jcc32 7 0xeb).check 0x405eec = true := by decide +kernel
theorem j405efd : (JumpForm.jcc8 3 0x1f).check 0x405efd = true := by decide +kernel
theorem j405f10 : (JumpForm.jcc8 7 0xaa).check 0x405f10 = true := by decide +kernel
theorem j405f16 : (JumpForm.jcc32 5 0xc1).check 0x405f16 = true := by decide +kernel
theorem j405f1c : (JumpForm.jmp8 0x9e).check 0x405f1c = true := by decide +kernel
theorem j405f22 : (JumpForm.jmp32 0xba).check 0x405f22 = true := by decide +kernel
theorem j405f41 : (JumpForm.jcc32 4 0xa8).check 0x405f41 = true := by decide +kernel
theorem j405f4d : (JumpForm.jcc32 5 0xaa).check 0x405f4d = true := by decide +kernel
theorem j405f5f : (JumpForm.jmp8 0x6f).check 0x405f5f = true := by decide +kernel
theorem j405f7b : (JumpForm.jcc8 4 0x72).check 0x405f7b = true := by decide +kernel
theorem j405f83 : (JumpForm.jcc8 5 0x78).check 0x405f83 = true := by decide +kernel
theorem j405f98 : (JumpForm.jmp8 0x39).check 0x405f98 = true := by decide +kernel
theorem j405fb4 : (JumpForm.jcc8 4 0x39).check 0x405fb4 = true := by decide +kernel
theorem j405fbc : (JumpForm.jcc8 5 0x3f).check 0x405fbc = true := by decide +kernel
theorem j405fd7 : (JumpForm.jcc32 4 0xfffffedf).check 0x405fd7 = true := by decide +kernel
theorem j405ffb : (JumpForm.jmp8 0xe4).check 0x405ffb = true := by decide +kernel

/-! ### Loads -/

theorem addr_eq {x : BitVec 64} {X : Nat} (hx : x = BitVec.ofNat 64 X) (c : Nat)
    (hb : X + c < 2 ^ 64) : (x + BitVec.ofNat 64 c).toNat = X + c := by
  rw [hx, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : X < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt hb]

theorem load_at {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    {a : BitVec 64} {A : Nat} (ha : a.toNat = A) {v : BitVec 64}
    (lo : 0x408000 ≤ A) (hi : A + 8 ≤ 0x554728) (wv : AttestWord s A v) :
    memLoad s.external a 64 = v :=
  load_word m sel (ha ▸ lo) (ha ▸ hi) (ha ▸ wv)

theorem Entry.of {E : Env} {x y : KernelState} (rdi : y.regValue .rdi = x.regValue .rdi)
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (h : Entry E x) : Entry E y :=
  ⟨rdi.trans h.1, PosAt.same ms h.2⟩

/-- A byte of `Dec` or of the reply: as at the CALL. -/
theorem Env.Ok.fixed {E : Env} (ok : E.Ok) {s : KernelState} (mem : Mem E s) {z : Nat}
    (hz : E.d ≤ z ∧ z < E.d + 0x10 ∨ E.d + 0x18 ≤ z ∧ z < E.d + 0x20 ∨ E.b ≤ z ∧ z < E.b + E.raw.size) :
    Control.gateByte s z = Control.gateByte E.a z := by
  apply mem
  have := ok.ro; have := ok.rd; have := ok.rb; have := ok.od; have := ok.ob; have := ok.db
  unfold InW
  omega

theorem Env.Ok.len_word {E : Env} (ok : E.Ok) {s : KernelState} (mem : Mem E s) :
    AttestWord s (E.d + 8) (BitVec.ofNat 64 E.raw.size) := by
  have w := attest_of_word (by have := ok.bEnd; omega) ok.dec.2.1
  exact fun j hj => (ok.fixed mem (.inl ⟨by omega, by omega⟩)).trans (w j hj)

theorem Env.Ok.buf_word {E : Env} (ok : E.Ok) {s : KernelState} (mem : Mem E s) :
    AttestWord s E.d (BitVec.ofNat 64 E.b) := by
  have w := attest_of_word (by have := ok.bEnd; omega) ok.dec.1
  exact fun j hj => (ok.fixed mem (.inl ⟨by omega, by omega⟩)).trans (w j hj)

theorem Env.Ok.strict {E : Env} (ok : E.Ok) {s : KernelState} (mem : Mem E s) :
    Control.gateByte s (E.d + 0x18) = some 0 :=
  (ok.fixed mem (.inr (.inl ⟨by omega, by omega⟩))).trans ok.dec.2.2.2.1

theorem Env.Ok.byte {E : Env} (ok : E.Ok) {s : KernelState} (mem : Mem E s) {j : Nat}
    (hj : j < E.raw.size) : Control.gateByte s (E.b + j) = some (UInt8.ofNat (E.at j)) := by
  rw [ok.fixed mem (.inr (.inr ⟨by omega, by omega⟩)), Receive.gateByte_of_bytesAt ok.dec.2.2.2.2 j hj]
  congr 1
  unfold Env.at
  simp only [Array.getD, dite_eq_left (show j < E.raw.data.size from hj), UInt8.ofNat_toNat]
  rfl

theorem Env.at_lt (E : Env) (j : Nat) : E.at j < 256 := (E.raw.data.getD j 0).toNat_lt

set_option hygiene false in
/-- Close the facts carried over a step (`ks`: kept registers, `ms`: same memory). -/
macro "fin" : tactic => `(tactic| all_goals ((try clear step); (try clear keep); first
  | with_reducible (refine (ks _ ?_).trans ?_ <;> first | decide | assumption)
  | with_reducible exact PosAt.same ms ‹_›
  | with_reducible exact AttestWord.of_same ms ‹_›
  | with_reducible exact Slots.same ms ‹_›
  | with_reducible (refine (ms _).trans ?_; assumption)
  | with_reducible exact Com.of ks (by decide) ‹_› (Mem.same ms (Com.mem ‹_›))
  | with_reducible exact Body.of (ks _ (by decide)) ms ‹_›
  | with_reducible exact Er.of (ks _ (by decide)) (ks _ (by decide)) ms ‹_›
  | with_reducible exact Scan.of ks (by decide) ms ‹_›
  | with_reducible exact Entry.of (ks _ (by decide)) ms ‹_›
  | with_reducible exact OkSt.same ms ‹_›
  | with_reducible exact Res.same ms ‹_›
  | with_reducible exact OkPre.of (ks _ (by decide)) (ks _ (by decide)) ms ‹_›
  | with_reducible exact Long.of (ks _ (by decide)) ms ‹_›
  | with_reducible exact After.of ks (by decide) ms ‹_›
  | with_reducible exact OkPreL.of ks (by decide) ms ‹_›
  | omega
  | with_reducible assumption))

section Steps
variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event}
  (inv : Invariant installed h x w) (sel : Control.selected x) (my : Control.MachineControl g y)
  (step : Engine.step P x (.run i) = .next y es)
include ok inv sel my step

/-- The next position. -/
abbrev Next (E : Env) (q : HPos) (x y : KernelState) (i : StepInputs) (es : List Event) : Prop :=
  stackChange ⟨x, .run i, y, es⟩ = .keep ∧ Control.selected y ∧ q.holds E y

theorem s_e70 (src : HPos.e70.holds E x) : Next E .e72 x y i es := by
  obtain ⟨pc, com, rsp, ⟨rdi, pos⟩, rbx, r14, r15⟩ := src
  have := ok.stk; have := ok.ro; have := ok.rd; have := ok.top
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e70 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e70 inv sel (by rw [pc]; rfl) step
  have ws := (W405e70.write405e70 inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405e70 inv.endpoint.refined.machine sel pc step
  have selY := selected_of_row row sel
  have pa : pushAddr x = E.sp 16 := by
    unfold pushAddr; rw [show stackPtr x = x.regValue .rsp from rfl, rsp, E.sp_sub _ (by have := ok.stk; simp; omega)]; rfl
  have wsp : y.regValue .rsp = E.sp 16 := pa ▸ eff.writes.1
  have wmem : memLoad y.external (E.sp 16) 64 = x.regValue .r15 := pa ▸ eff.writes.2
  have out : ∀ z, ¬ (E.R - 16 ≤ z ∧ z < E.R - 16 + 8) → Control.gateByte y z = Control.gateByte x z :=
    fun z hz => ws z (by
      change ¬ ∃ j < 8, z = (pushAddr x + BitVec.ofNat 64 j).toNat
      rw [pa]
      exact not_window (E.sp_toNat 16) (by have := E.R_lt; omega) hz)
  refine ⟨keep, selY, rip, Com.of ks (by decide) com (Mem.store out (fun z h1 h2 => .inr (.inr ⟨by omega, by omega⟩)) com.mem),
    wsp, ⟨(ks _ (by decide)).trans rdi, AttestWord.same (fun j hj => out _ (by omega)) pos⟩,
    (ks _ (by decide)).trans rbx, (ks _ (by decide)).trans r14, ?_⟩
  have st := stored_word my selY wmem (by rw [E.sp_toNat]; have := ok.stk; omega)
    (by rw [E.sp_toNat]; omega)
  rw [E.sp_toNat, r15] at st
  exact st

theorem s_e72 (src : HPos.e72.holds E x) : Next E .e74 x y i es := by
  obtain ⟨pc, com, rsp, entry, rbx, r14, w15⟩ := src
  have := ok.stk; have := ok.ro; have := ok.rd; have := ok.top
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e72 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e72 inv sel (by rw [pc]; rfl) step
  have ws := (W405e70.write405e72 inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405e72 inv.endpoint.refined.machine sel pc step
  have selY := selected_of_row row sel
  have pa : pushAddr x = E.sp 24 := by
    unfold pushAddr; rw [show stackPtr x = x.regValue .rsp from rfl, rsp, E.sp_sub _ (by simp; omega)]; rfl
  have wsp : y.regValue .rsp = E.sp 24 := pa ▸ eff.writes.1
  have wmem : memLoad y.external (E.sp 24) 64 = x.regValue .r14 := pa ▸ eff.writes.2
  have out : ∀ z, ¬ (E.R - 24 ≤ z ∧ z < E.R - 24 + 8) → Control.gateByte y z = Control.gateByte x z :=
    fun z hz => ws z (by
      change ¬ ∃ j < 8, z = (pushAddr x + BitVec.ofNat 64 j).toNat
      rw [pa]
      exact not_window (E.sp_toNat 24) (by have := E.R_lt; omega) hz)
  have st := stored_word my selY wmem (by rw [E.sp_toNat]; omega) (by rw [E.sp_toNat]; omega)
  rw [E.sp_toNat, r14] at st
  obtain ⟨rdi, pos⟩ := entry
  refine ⟨keep, selY, rip, Com.of ks (by decide) com (Mem.store out (fun z h1 h2 => .inr (.inr ⟨by omega, by omega⟩)) com.mem),
    wsp, ⟨(ks _ (by decide)).trans rdi, AttestWord.same (fun j hj => out _ (by omega)) pos⟩,
    (ks _ (by decide)).trans rbx, AttestWord.same (fun j hj => out _ (by omega)) w15, st⟩

theorem s_e74 (src : HPos.e74.holds E x) : Next E .e75 x y i es := by
  obtain ⟨pc, com, rsp, entry, rbx, w15, w14⟩ := src
  have := ok.stk; have := ok.ro; have := ok.rd; have := ok.top
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e74 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e74 inv sel (by rw [pc]; rfl) step
  have ws := (W405e70.write405e74 inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405e74 inv.endpoint.refined.machine sel pc step
  have selY := selected_of_row row sel
  have pa : pushAddr x = E.sp 32 := by
    unfold pushAddr; rw [show stackPtr x = x.regValue .rsp from rfl, rsp, E.sp_sub _ (by simp; omega)]; rfl
  have wsp : y.regValue .rsp = E.sp 32 := pa ▸ eff.writes.1
  have wmem : memLoad y.external (E.sp 32) 64 = x.regValue .rbx := pa ▸ eff.writes.2
  have out : ∀ z, ¬ (E.R - 32 ≤ z ∧ z < E.R - 32 + 8) → Control.gateByte y z = Control.gateByte x z :=
    fun z hz => ws z (by
      change ¬ ∃ j < 8, z = (pushAddr x + BitVec.ofNat 64 j).toNat
      rw [pa]
      exact not_window (E.sp_toNat 32) (by have := E.R_lt; omega) hz)
  have st := stored_word my selY wmem (by rw [E.sp_toNat]; omega) (by rw [E.sp_toNat]; omega)
  rw [E.sp_toNat, rbx] at st
  obtain ⟨rdi, pos⟩ := entry
  refine ⟨keep, selY, rip, Com.of ks (by decide) com (Mem.store out (fun z h1 h2 => .inr (.inr ⟨by omega, by omega⟩)) com.mem),
    wsp, ⟨(ks _ (by decide)).trans rdi, AttestWord.same (fun j hj => out _ (by omega)) pos⟩,
    AttestWord.same (fun j hj => out _ (by omega)) w15, AttestWord.same (fun j hj => out _ (by omega)) w14, st⟩

theorem s_e75 (src : HPos.e75.holds E x) : Next E .e79 x y i es := by
  obtain ⟨pc, com, rsp, entry, «slots»⟩ := src
  have := ok.stk
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e75 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e75 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, _, ms⟩ := row_step_quiet F405e70.row405e75 inv.endpoint.refined.machine sel pc step rfl
  have wsp : y.regValue .rsp = E.sp 0x30 := by
    change stackPtr y = _
    rw [sp, show stackPtr x = x.regValue .rsp from rfl, rsp, E.sp_add _ (j := 16) rfl (by omega) (by omega)]
  refine ⟨keep, selected_of_row row sel, rip, ?_, ⟨wsp, ?_⟩, ?_⟩ <;> fin

theorem s_e79 (src : HPos.e79.holds E x) : Next E .e7d x y i es := by
  obtain ⟨pc, com, body, entry⟩ := src
  have := ok.stk; have := ok.rd; have := ok.dEnd; have := ok.bEnd
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e79 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e79 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405e79 inv.endpoint.refined.machine sel pc step rfl
  have rax : y.regValue .rax = BitVec.ofNat 64 E.raw.size := by
    have w : y.regValue .rax = memLoad x.external (x.regValue .rsi + BitVec.ofNat 64 8) 64 := eff.writes
    rw [w]
    exact load_at inv.endpoint.refined.machine sel (addr_eq com.rsi 8 (by omega)) (by omega) (by omega)
      (ok.len_word com.mem)
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, rax⟩
  · exact Com.of ks (by decide) com (Mem.same ms com.mem)
  · exact Body.of (ks _ (by decide)) ms body
  · exact Entry.of (ks _ (by decide)) ms entry

theorem s_e7d (src : HPos.e7d.holds E x) : Next E .e81 x y i es := by
  obtain ⟨pc, com, body, entry, rax⟩ := src
  have := ok.stk; have := ok.rd; have := ok.dEnd; have := ok.bEnd
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e7d inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e7d inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405e7d inv.endpoint.refined.machine sel pc step rfl
  have rcx : y.regValue .rcx = BitVec.ofNat 64 E.pos := by
    have w : y.regValue .rcx = memLoad x.external (x.regValue .rsi + BitVec.ofNat 64 0x10) 64 := eff.writes
    rw [w]
    exact load_at inv.endpoint.refined.machine sel (addr_eq com.rsi 0x10 (by omega)) (by omega) (by omega)
      entry.2
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, rcx⟩ <;> fin

theorem s_e81 (src : HPos.e81.holds E x) : Next E .e84 x y i es := by
  obtain ⟨pc, com, body, entry, rax, rcx⟩ := src
  have := ok.pos; have := ok.bEnd
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e81 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e81 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405e81 inv.endpoint.refined.machine sel pc step rfl
  have cf : (fl y).CF = decide (E.pos < E.raw.size) := by
    have c : (fl y).CF = (cmpSpec (x.regValue .rcx) (x.regValue .rax)).CF := eff.flags.1
    rw [c, cmp_cf_eq, rcx, rax, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, ?_, cf⟩ <;> fin

theorem s_e84 (src : HPos.e84.holds E x) :
    (E.raw.size ≤ E.pos ∧ Next E .f1e x y i es) ∨ (E.pos < E.raw.size ∧ Next E .e8a x y i es) := by
  obtain ⟨pc, com, body, entry, rax, rcx, cf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405e84 inv sel pc step
  obtain ⟨_, ext, gpr, ripE⟩ := JumpForm.step_exact (.jcc32 3 0x94) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405e84) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have selY := selected_of_row row sel
  have hpc : x.RIP = 0x405e84 := pc
  simp only [hpc, AttestEnc.condHolds_3, cf] at ripE
  by_cases lt : E.pos < E.raw.size
  · simp only [lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ripE
    refine .inr ⟨lt, keep, selY, ripE.trans rfl, ?_, ?_, ?_, ?_, ?_, lt⟩ <;> fin
  · simp only [lt, decide_false, Bool.not_false, ↓reduceIte] at ripE
    refine .inl ⟨by omega, keep, selY, ripE.trans rfl, ?_, ?_⟩
    · fin
    · exact ⟨Body.of (ks _ (by decide)) ms body, (ks _ (by decide)).trans entry.1⟩

end Steps

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head

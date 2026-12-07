import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecodedWalk

/-! # The values of the decoder rows

Each row of `DecodedRows` gives, at a live state, its last anchor step; the anchor's census effect
gives the value it stores or loads, and the clause of the walk at the anchor's source (an earlier
state of the history, `Before`) gives the bound on it:
* `buf_val`, `len_val`, `struct_of`: `Dec.buf = 0x44e040`, `Dec.len ≤ 0x3000` (`DecStruct`);
* `slice_val`: `tstr`'s slice `InRequest rcx rax` on `tstrSlice`;
* `tstrLen_val`, `bstrPtr_val`: the halves of the result inside `tstr` / `bstr_max`;
* `out_val`: the result `[0x447b10, 0x447b20)` at the callers: a null pointer or a slice;
* `use_val`: at the callers' uses, the loaded pointer and the stored length with `out_val` at
  the load. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
namespace DecProv
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Sub.Kept WriteCensus

/-! ## Generic -/

/-- The instruction at `pc` steps by `eff` and keeps PID 1 selected. -/
def Site (pc : BitVec 64) (eff : KernelState → X86Proofs.Effect) : Prop :=
  ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es →
    (eff (attemptState s i.bits)).Holds s u ∧ Control.selected u

theorem gate_site (row : CallSetup.GateEffectSite) : Site row.pc row.effect := by
  intro h s i u es m sel ip step
  obtain ⟨eff, ext⟩ := row.step m sel ip step
  exact ⟨eff, by unfold Control.selected; rw [ext]; exact sel⟩

theorem fast_site (row : FastEffectSite) : Site row.pc row.effect := by
  intro h s i u es m sel ip step
  obtain ⟨eff, _, ext⟩ := row.step m sel ip step
  exact ⟨eff, by unfold Control.selected; rw [ext]; exact sel⟩

/-- `gate_phase`'s stack pointer. -/
theorem rspPhase {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x4011b1 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext sel.1 sel.2) (.inl ⟨lo, hi⟩))

/-- A live position from the PC: a span of `L` with an empty chain covers it. -/
theorem cover {L : List Span} {h : List Edge} {t : KernelState} {pc : Nat} (ip : t.RIP.toNat = pc)
    (ok : L.any (fun p => p.chain.isEmpty && decide (p.lo ≤ pc) && decide (pc ≤ p.hi)) = true) :
    ∃ p ∈ L, onSpan h (ctxOf t) p := by
  obtain ⟨p, pm, pok⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at pok
  obtain ⟨⟨nil, lo⟩, hi⟩ := pok
  exact ⟨p, pm, by show p.lo ≤ t.RIP.toNat; omega, by show t.RIP.toNat ≤ p.hi; omega,
    by rw [nil]; exact List.nil_prefix⟩

/-- The last anchor step of a row that holds at a selected live state, with the source facts at
its source. -/
theorem anchor_of {R : Row} (rets : R.returns = []) {h t w} (inv : Invariant installed h t w)
    (src : SourceFacts h t) (sel : Control.selected t) (holds : R.Holds h t)
    (on : ∃ p ∈ R.live, onSpan h (ctxOf t) p) :
    ∃ h0 e0 rest w0 i0, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      SourceFacts h0 e0.before ∧ Control.selected e0.before ∧
      Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧
      (∃ q ∈ R.anchors, onSpan h0 (ctxOf e0.before) q) ∧
      (∀ reg ∈ R.regs, t.regValue reg = e0.after.regValue reg) ∧
      (∀ a, R.Q a → Control.gateByte t a = Control.gateByte e0.after a) := by
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anch, regs, kept, _, _⟩ :=
    holds _ (PhaseSrc.here_of sel) on
  refine ⟨h0, e0, rest, w0, i0, eq, inv0, src_prefix src eq, sel0,
    PhaseSrc.anchor_step inv eq dec, ?_, ?_, kept⟩
  · rcases anch with ⟨_, a⟩ | ⟨q, qm, _⟩
    · exact a
    · rw [rets] at qm; cases qm
  · intro reg m
    rw [← get_ctxOf]
    exact regs reg m

/-- A single-PC anchor pins the anchor's source PC. -/
theorem anchor_at {h0 : List Edge} {st : KernelState} {L : List Span} {a : Nat}
    (single : L = [Span.at a]) (on : ∃ q ∈ L, onSpan h0 (ctxOf st) q) : st.RIP.toNat = a := by
  obtain ⟨q, qm, qon⟩ := on
  rw [single, List.mem_singleton] at qm
  subst qm
  exact anchor_pc rfl qon

/-- The word `[a, a + 8)` of the gate BSS is the same at two selected states whose bytes there
agree. -/
theorem load_kept {t v : KernelState} {h1 h2 : List Edge} (mt : Control.MachineControl h1 t)
    (st : Control.selected t) (mv : Control.MachineControl h2 v) (sv : Control.selected v)
    {a : Nat} (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728)
    (kept : ∀ j < 8, Control.gateByte t (a + j) = Control.gateByte v (a + j)) :
    memLoad t.external (BitVec.ofNat 64 a) 64 = memLoad v.external (BitVec.ofNat 64 a) 64 := by
  have aN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  exact Receive.memLoad_of_gateByte_eq mv sv mt st (by rw [aN]; exact lo) (by rw [aN]; exact hi)
    (by decide) (fun j lt => by rw [aN]; exact kept j lt)

/-- The machine control after an edge of the history. -/
theorem machine_after {h t w} (inv : Invariant installed h t w) {h0 e0 rest}
    (eq : h = h0 ++ e0 :: rest) : ∃ g, Control.MachineControl g e0.after := by
  obtain ⟨_, inv1⟩ := PhaseSrc.after_inv inv eq
  exact ⟨_, inv1.endpoint.refined.machine⟩

/-- A word of a row's bytes, kept since the anchor step. -/
theorem word_since {R : Row} {h t w} (inv : Invariant installed h t w) (sel : Control.selected t)
    {h0 e0 rest} (eq : h = h0 ++ e0 :: rest) (sel1 : Control.selected e0.after)
    (kept : ∀ a, R.Q a → Control.gateByte t a = Control.gateByte e0.after a) {a : Nat}
    (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728) (q : ∀ j < 8, R.Q (a + j)) :
    memLoad t.external (BitVec.ofNat 64 a) 64 = memLoad e0.after.external (BitVec.ofNat 64 a) 64 := by
  obtain ⟨_, m1⟩ := machine_after inv eq
  exact load_kept inv.endpoint.refined.machine sel m1 sel1 lo hi fun j lt => kept _ (q j lt)

/-- The word `[a, a + 8)` across one step that writes no byte of it. -/
theorem word_step {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    {g : List Edge} (mu : Control.MachineControl g u) (selU : Control.selected u)
    (step : Engine.step P s (.run i) = .next u es) {pc : BitVec 64} {wk : WriteKind}
    (spec : WriteSpec pc wk) (ip : s.RIP = pc) {a : Nat} (lo : 0x408000 ≤ a)
    (hi : a + 8 ≤ 0x554728) (miss : ∀ j < 8, ¬ wk.MayWrite s (a + j)) :
    memLoad u.external (BitVec.ofNat 64 a) 64 = memLoad s.external (BitVec.ofNat 64 a) 64 :=
  load_kept mu selU inv.endpoint.refined.machine sel lo hi
    fun j lt => (spec inv sel ip step).1 _ (miss j lt)

/-- A `regDisp` store with base `v` misses `[a, a + 8)`. -/
theorem regDisp_miss {s : KernelState} {reg : Fin 16} {disp : BitVec 64} {wd v a : Nat}
    (val : gpr64 s reg = BitVec.ofNat 64 v) (small : v + disp.toNat + wd < 2 ^ 64)
    (apart : v + disp.toNat + wd ≤ a ∨ a + 8 ≤ v + disp.toNat) :
    ∀ j < 8, ¬ (WriteKind.regDisp reg disp wd).MayWrite s (a + j) := by
  rintro j hj ⟨k, hk, eq⟩
  rw [val] at eq
  have hv : v < 2 ^ 64 := by omega
  have hk' : k < 2 ^ 64 := by omega
  have addr : (BitVec.ofNat 64 v + disp + BitVec.ofNat 64 k).toNat = v + disp.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt (by omega : v + disp.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : v + disp.toNat + k < 2 ^ 64)]
  rw [addr] at eq
  omega

/-! ## `Dec` -/

/-- `Dec.buf = 0x44e040` on `bufRow`. -/
theorem buf_val {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (on : ∃ p ∈ bufRow.live, onSpan h (ctxOf t) p) :
    memLoad t.external 0x447a50 64 = 0x44e040 := by
  obtain ⟨h0, e0, rest, w0, i0, eq, inv0, src0, sel0, step0, anch, _, kept⟩ :=
    anchor_of rfl inv src sel (buf_holds inv src) on
  have ipN : e0.before.RIP.toNat = 0x402f1e := anchor_at rfl anch
  obtain ⟨eff, sel1⟩ := fast_site F4011a0P07.row402f1e inv0.endpoint.refined.machine sel0
    (bv_of ipN) step0
  have st : memLoad e0.after.external (e0.before.regValue .rsp + 0x80) 64 =
      e0.before.regValue .rbx := eff.writes
  have rsp := rspPhase inv0 sel0 (by omega) (by omega)
  have rbx : (ctxOf e0.before).get .rbx = 0x44e040 :=
    Session.Src.rbx_at _ (Nat.le_refl _) inv0 src0 _ (PhaseSrc.here_of sel0)
      ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide, by show 0x402bdf ≤ e0.before.RIP.toNat; omega,
        by show e0.before.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
  rw [get_ctxOf] at rbx
  rw [rsp, rbx] at st
  rw [show (0x447a50 : BitVec 64) = BitVec.ofNat 64 0x447a50 from rfl,
    word_since inv sel eq sel1 kept (by decide) (by decide)
      (fun j hj => ⟨(0x447a50, 0x447a58), by simp [bufRow], by dsimp only; omega,
        by dsimp only; omega⟩)]
  exact st

/-- `Dec.len ≤ 0x3000` on `lenRow`. -/
theorem len_val {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h) (on : ∃ p ∈ lenRow.live, onSpan h (ctxOf t) p) :
    (memLoad t.external 0x447a58 64).toNat ≤ 0x3000 := by
  obtain ⟨h0, e0, rest, w0, i0, eq, inv0, src0, sel0, step0, anch, _, kept⟩ :=
    anchor_of rfl inv src sel (len_holds inv src) on
  have ipN : e0.before.RIP.toNat = 0x402f26 := anchor_at rfl anch
  obtain ⟨eff, sel1⟩ := fast_site F4011a0P07.row402f26 inv0.endpoint.refined.machine sel0
    (bv_of ipN) step0
  have st : memLoad e0.after.external (e0.before.regValue .rsp + 0x88) 64 =
      e0.before.regValue .rax := eff.writes
  have rsp := rspPhase inv0 sel0 (by omega) (by omega)
  rw [rsp] at st
  have c := clause_before before eq sel0
  rw [ipN] at c
  have f : rv (ctxOf e0.before) .rax ≤ 0x3000 := source (cl := .le .rax 0x3000) (by decide) c
  rw [rv_ctxOf] at f
  rw [show (0x447a58 : BitVec 64) = BitVec.ofNat 64 0x447a58 from rfl,
    word_since inv sel eq sel1 kept (by decide) (by decide)
      (fun j hj => ⟨(0x447a58, 0x447a60), by simp [lenRow], by dsimp only; omega,
        by dsimp only; omega⟩)]
  rw [show (BitVec.ofNat 64 0x447a58 : BitVec 64) = 0x4479d0 + 0x88 from rfl, st]
  exact f

/-- The struct loads of `Dec::head` (`len` at `0x405e79`, `buf` at `0x405e8a`), `Dec::take`
(`0x406010`, `0x40603c`), `Dec::tstr` after `head` returns (`0x406094`, `0x4060d3`) and
`Dec::bstr_max` after `head` returns (`0x406360`, `0x406386`). -/
def structPCs : List Nat :=
  [0x405e79, 0x405e8a, 0x406010, 0x40603c, 0x406094, 0x4060d3, 0x406360, 0x406386]

/-- Each struct load lies on `bufRow` and `lenRow` with an empty chain. -/
theorem struct_cover : structPCs.all (fun pc =>
    lenRow.live.any (fun p => p.chain.isEmpty && decide (p.lo ≤ pc) && decide (pc ≤ p.hi)) &&
    bufRow.live.any (fun p => p.chain.isEmpty && decide (p.lo ≤ pc) && decide (pc ≤ p.hi))) =
    true := by decide

/-- `DecStruct` at the struct loads, given the clauses at the earlier states. -/
theorem struct_of {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h) (at_ : t.RIP.toNat ∈ structPCs) :
    DecStruct t := by
  have ok := List.all_eq_true.mp struct_cover _ at_
  rw [Bool.and_eq_true] at ok
  exact ⟨buf_val inv src sel (cover rfl ok.2), len_val inv src sel before (cover rfl ok.1)⟩

/-! ## The slices inside the decoder -/

/-- `tstr`'s slice registers on `tstrSlice`. -/
theorem slice_val {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h)
    (on : ∃ p ∈ tstrSlice.live, onSpan h (ctxOf t) p) :
    InRequest (t.regValue .rcx).toNat (t.regValue .rax).toNat := by
  obtain ⟨h0, e0, rest, w0, i0, eq, inv0, src0, sel0, step0, anch, regs, _⟩ :=
    anchor_of rfl inv src sel (tstrSlice_holds inv src) on
  have ipN : e0.before.RIP.toNat = 0x4060d6 := anchor_at rfl anch
  obtain ⟨eff, _⟩ := gate_site F406060.row4060d6 inv0.endpoint.refined.machine sel0
    (bv_of ipN) step0
  have lea : e0.after.regValue .rcx = e0.before.regValue .r8 + e0.before.regValue .rdi := by
    rw [show e0.after.regValue .rcx = _ from eff.writes]
    show AddrMode.reg64 8 (attemptState e0.before i0.bits) +
      (AddrMode.reg64 7 (attemptState e0.before i0.bits) <<< (0 : Nat)) + BitVec.ofNat 64 0 = _
    rw [BitVec.shiftLeft_zero, BitVec.add_zero]
    rfl
  have rax : e0.after.regValue .rax = e0.before.regValue .rax :=
    DecProv.kept (a := 0x4060d6) (by decide +kernel) inv0 sel0 ipN step0
  have c := clause_before before eq sel0
  rw [ipN] at c
  have f : rv (ctxOf e0.before) .r8 = 0x44e040 ∧
      rv (ctxOf e0.before) .rdi + rv (ctxOf e0.before) .rax ≤ 0x3000 :=
    source (cl := .base) (by decide) c
  rw [rv_ctxOf, rv_ctxOf, rv_ctxOf] at f
  rw [regs .rcx (by simp [tstrSlice]), regs .rax (by simp [tstrSlice]), lea, rax]
  have sum : (e0.before.regValue .r8 + e0.before.regValue .rdi).toNat =
      0x44e040 + (e0.before.regValue .rdi).toNat := by
    rw [BitVec.toNat_add, f.1]
    exact Nat.mod_eq_of_lt (by omega)
  unfold InRequest
  rw [sum]
  omega

/-- `tstr`'s result length on `tstrLen`: the pointer it stores next is null, or a slice whose
length is the stored one. -/
theorem tstrLen_val {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h)
    (on : ∃ p ∈ tstrLen.live, onSpan h (ctxOf t) p) :
    t.regValue .rcx = 0 ∨ (InRequest (t.regValue .rcx).toNat (t.regValue .rax).toNat ∧
      memLoad t.external 0x447b18 64 = t.regValue .rax) := by
  obtain ⟨h0, e0, rest, w0, i0, eq, inv0, src0, sel0, step0, ⟨q, qm, qon⟩, regs, kept⟩ :=
    anchor_of rfl inv src sel (tstrLen_holds inv src) on
  rw [regs .rcx (by simp [tstrLen]), regs .rax (by simp [tstrLen])]
  simp only [tstrLen, List.mem_cons, List.mem_nil_iff, or_false] at qm
  rcases qm with rfl | rfl
  · -- `mov %rax,0x8(%rbx)` at `0x40628c`
    have ipN : e0.before.RIP.toNat = 0x40628c := anchor_pc rfl qon
    obtain ⟨eff, sel1⟩ := gate_site F406060.row40628c inv0.endpoint.refined.machine sel0
      (bv_of ipN) step0
    have st : memLoad e0.after.external (e0.before.regValue .rbx + 0x8) 64 =
        e0.before.regValue .rax := eff.writes
    have rbx := rbx_out_pc inv0 (parts_of_src src0) (past_of_src src0) sel0
      (by rw [ipN]; decide)
    rw [rbx] at st
    have rcx : e0.after.regValue .rcx = e0.before.regValue .rcx :=
      DecProv.kept (a := 0x40628c) (by decide +kernel) inv0 sel0 ipN step0
    have rax : e0.after.regValue .rax = e0.before.regValue .rax :=
      DecProv.kept (a := 0x40628c) (by decide +kernel) inv0 sel0 ipN step0
    have sl := slice_val inv0 src0 sel0 (before.prefix eq)
      (cover ipN (by decide))
    right
    rw [rcx, rax]
    refine ⟨sl, ?_⟩
    rw [show (0x447b18 : BitVec 64) = BitVec.ofNat 64 0x447b18 from rfl,
      word_since inv sel eq sel1 kept (by decide) (by decide)
        (fun j hj => ⟨(0x447b18, 0x447b20), by simp [tstrLen], by dsimp only; omega,
          by dsimp only; omega⟩)]
    exact st
  · -- `xor %ecx,%ecx` at `0x4060b0`
    have ipN : e0.before.RIP.toNat = 0x4060b0 := anchor_pc rfl qon
    obtain ⟨eff, _⟩ := gate_site F406060.row4060b0 inv0.endpoint.refined.machine sel0
      (bv_of ipN) step0
    left
    rw [show e0.after.regValue .rcx = _ from eff.writes]
    simp [show modrmRm 201 = modrmReg 201 by decide]

/-- `bstr_max`'s result pointer on `bstrPtr`: the stored pointer is `rdi`, a slice of length
`rax`. -/
theorem bstrPtr_val {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h)
    (on : ∃ p ∈ bstrPtr.live, onSpan h (ctxOf t) p) :
    memLoad t.external 0x447b10 64 = t.regValue .rdi ∧
      InRequest (t.regValue .rdi).toNat (t.regValue .rax).toNat := by
  obtain ⟨h0, e0, rest, w0, i0, eq, inv0, src0, sel0, step0, anch, regs, kept⟩ :=
    anchor_of rfl inv src sel (bstrPtr_holds inv src) on
  have ipN : e0.before.RIP.toNat = 0x40638d := anchor_at rfl anch
  obtain ⟨eff, sel1⟩ := gate_site F406310.row40638d inv0.endpoint.refined.machine sel0
    (bv_of ipN) step0
  have st : memLoad e0.after.external (e0.before.regValue .rbx + 0) 64 =
      e0.before.regValue .rdi := eff.writes
  have rbx := rbx_out_pc inv0 (parts_of_src src0) (past_of_src src0) sel0 (by rw [ipN]; decide)
  rw [rbx] at st
  have rdi : e0.after.regValue .rdi = e0.before.regValue .rdi :=
    DecProv.kept (a := 0x40638d) (by decide +kernel) inv0 sel0 ipN step0
  have rax : e0.after.regValue .rax = e0.before.regValue .rax :=
    DecProv.kept (a := 0x40638d) (by decide +kernel) inv0 sel0 ipN step0
  have c := clause_before before eq sel0
  rw [ipN] at c
  have f : InRequest (rv (ctxOf e0.before) .rdi) (rv (ctxOf e0.before) .rax) :=
    source (cl := .reqR .rdi .rax) (by decide) c
  rw [rv_ctxOf, rv_ctxOf] at f
  rw [regs .rdi (by simp [bstrPtr]), regs .rax (by simp [bstrPtr]), rdi, rax]
  refine ⟨?_, f⟩
  rw [show (0x447b10 : BitVec 64) = BitVec.ofNat 64 0x447b10 from rfl,
    word_since inv sel eq sel1 kept (by decide) (by decide)
      (fun j hj => ⟨(0x447b10, 0x447b18), by simp [bstrPtr], by dsimp only; omega,
        by dsimp only; omega⟩)]
  exact st

/-! ## The result at the callers -/

/-- The decoder's result `[0x447b10, 0x447b20)`: a null pointer, or a slice of the request. -/
def Out (t : KernelState) : Prop :=
  memLoad t.external 0x447b10 64 = 0 ∨
    InRequest (memLoad t.external 0x447b10 64).toNat (memLoad t.external 0x447b18 64).toNat

/-- `Out` on `outRow`. -/
theorem out_val {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h)
    (on : ∃ p ∈ outRow.live, onSpan h (ctxOf t) p) : Out t := by
  obtain ⟨h0, e0, rest, w0, i0, eq, inv0, src0, sel0, step0, ⟨q, qm, qon⟩, _, kept⟩ :=
    anchor_of rfl inv src sel (out_holds inv src) on
  have lo : ∀ j < 8, outRow.Q (0x447b10 + j) := fun j hj =>
    ⟨(0x447b10, 0x447b20), by simp [outRow], by dsimp only; omega, by dsimp only; omega⟩
  have hi : ∀ j < 8, outRow.Q (0x447b18 + j) := fun j hj =>
    ⟨(0x447b10, 0x447b20), by simp [outRow], by dsimp only; omega, by dsimp only; omega⟩
  have parts0 := parts_of_src src0
  have past0 : ∀ {pre x tail}, h0 = pre ++ x :: tail → Parts pre x.before := past_of_src src0
  simp only [outRow, List.mem_cons, List.mem_nil_iff, or_false] at qm
  rcases qm with rfl | rfl | rfl
  · -- `mov %rcx,(%rbx)` at `0x4060b2` (`tstr`)
    have ipN : e0.before.RIP.toNat = 0x4060b2 := anchor_pc rfl qon
    obtain ⟨eff, sel1⟩ := gate_site F406060.row4060b2 inv0.endpoint.refined.machine sel0
      (bv_of ipN) step0
    have st : memLoad e0.after.external (e0.before.regValue .rbx + 0) 64 =
        e0.before.regValue .rcx := eff.writes
    have rbx := rbx_out_pc inv0 parts0 past0 sel0 (by rw [ipN]; decide)
    rw [rbx] at st
    obtain ⟨_, m1⟩ := machine_after inv eq
    have len : memLoad e0.after.external (BitVec.ofNat 64 0x447b18) 64 =
        memLoad e0.before.external (BitVec.ofNat 64 0x447b18) 64 :=
      word_step inv0 sel0 m1 sel1 step0 W406060.write4060b2 (bv_of ipN) (by decide) (by decide)
        (regDisp_miss (v := 0x447b10) rbx (by decide) (by decide))
    have p0 : memLoad t.external 0x447b10 64 = e0.before.regValue .rcx := by
      rw [show (0x447b10 : BitVec 64) = BitVec.ofNat 64 0x447b10 from rfl,
        word_since inv sel eq sel1 kept (by decide) (by decide) lo]
      exact st
    have n0 : memLoad t.external 0x447b18 64 = memLoad e0.before.external 0x447b18 64 := by
      rw [show (0x447b18 : BitVec 64) = BitVec.ofNat 64 0x447b18 from rfl,
        word_since inv sel eq sel1 kept (by decide) (by decide) hi]
      exact len
    unfold Out
    rw [p0, n0]
    rcases tstrLen_val inv0 src0 sel0 (before.prefix eq) (cover ipN (by decide)) with z | ⟨sl, ln⟩
    · exact .inl z
    · right
      rw [ln]
      exact sl
  · -- `mov %rax,0x8(%rbx)` at `0x406390` (`bstr_max`)
    have ipN : e0.before.RIP.toNat = 0x406390 := anchor_pc rfl qon
    obtain ⟨eff, sel1⟩ := gate_site F406310.row406390 inv0.endpoint.refined.machine sel0
      (bv_of ipN) step0
    have st : memLoad e0.after.external (e0.before.regValue .rbx + 0x8) 64 =
        e0.before.regValue .rax := eff.writes
    have rbx := rbx_out_pc inv0 parts0 past0 sel0 (by rw [ipN]; decide)
    rw [rbx] at st
    obtain ⟨_, m1⟩ := machine_after inv eq
    have ptr : memLoad e0.after.external (BitVec.ofNat 64 0x447b10) 64 =
        memLoad e0.before.external (BitVec.ofNat 64 0x447b10) 64 :=
      word_step inv0 sel0 m1 sel1 step0 W406310.write406390 (bv_of ipN) (by decide) (by decide)
        (regDisp_miss (v := 0x447b10) rbx (by decide) (by decide))
    have p0 : memLoad t.external 0x447b10 64 = memLoad e0.before.external 0x447b10 64 := by
      rw [show (0x447b10 : BitVec 64) = BitVec.ofNat 64 0x447b10 from rfl,
        word_since inv sel eq sel1 kept (by decide) (by decide) lo]
      exact ptr
    have n0 : memLoad t.external 0x447b18 64 = e0.before.regValue .rax := by
      rw [show (0x447b18 : BitVec 64) = BitVec.ofNat 64 0x447b18 from rfl,
        word_since inv sel eq sel1 kept (by decide) (by decide) hi]
      exact st
    obtain ⟨pv, sl⟩ := bstrPtr_val inv0 src0 sel0 (before.prefix eq) (cover ipN (by decide))
    unfold Out
    rw [p0, n0, pv]
    exact .inr sl
  · -- `movq $0,(%rbx)` at `0x406351` (`bstr_max`'s error arm)
    have ipN : e0.before.RIP.toNat = 0x406351 := anchor_pc rfl qon
    obtain ⟨eff, sel1⟩ := gate_site F406310.row406351 inv0.endpoint.refined.machine sel0
      (bv_of ipN) step0
    have st : memLoad e0.after.external (e0.before.regValue .rbx + 0) 64 =
        (0 : BitVec 32).signExtend 64 := eff.writes
    have rbx := rbx_out_pc inv0 parts0 past0 sel0 (by rw [ipN]; decide)
    rw [rbx] at st
    left
    rw [show (0x447b10 : BitVec 64) = BitVec.ofNat 64 0x447b10 from rfl,
      word_since inv sel eq sel1 kept (by decide) (by decide) lo]
    exact st

/-- At a use of the result in `gate_phase` (a live state of `R`, whose one anchor `a0` loads the
pointer `0x140(%rsp)` into `reg`): `reg` is the pointer at the anchor's source, the stored length
is the one there, and `Out` holds there. -/
theorem use_val {R : Row} {a0 : Nat} {reg : X86.Syntax.Reg} (row : FastEffectSite)
    (anch : R.anchors = [Span.at a0]) (rets : R.returns = []) (regs : reg ∈ R.regs)
    (bytes : (0x447b10, 0x447b20) ∈ R.bytes) (live : Span.at a0 ∈ outRow.live)
    (holdsR : ∀ {h t w}, Invariant installed h t w → SourceFacts h t → R.Holds h t)
    (pcEq : row.pc = BitVec.ofNat 64 a0) (spec : WriteSpec (BitVec.ofNat 64 a0) .none)
    (inPhase : 0x4011b1 ≤ a0 ∧ a0 ≤ 0x4057e4)
    (wr : ∀ {s u : KernelState} {b}, (row.effect (attemptState s b)).Holds s u →
      u.regValue reg = memLoad s.external (s.regValue .rsp + 0x140) 64)
    {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h) (on : ∃ p ∈ R.live, onSpan h (ctxOf t) p) :
    ∃ t0 : KernelState, t.regValue reg = memLoad t0.external 0x447b10 64 ∧
      memLoad t.external 0x447b18 64 = memLoad t0.external 0x447b18 64 ∧ Out t0 := by
  obtain ⟨h0, e0, rest, w0, i0, eq, inv0, src0, sel0, step0, an, rg, kept⟩ :=
    anchor_of rets inv src sel (holdsR inv src) on
  have ipN : e0.before.RIP.toNat = a0 := anchor_at anch an
  have lt : a0 < 2 ^ 64 := by omega
  obtain ⟨eff, sel1⟩ := fast_site row inv0.endpoint.refined.machine sel0
    ((bv_of ipN lt).trans pcEq.symm) step0
  have ld := wr eff
  have rsp := rspPhase inv0 sel0 (by omega) (by omega)
  rw [rsp] at ld
  obtain ⟨_, m1⟩ := machine_after inv eq
  have same : memLoad e0.after.external (BitVec.ofNat 64 0x447b18) 64 =
      memLoad e0.before.external (BitVec.ofNat 64 0x447b18) 64 :=
    word_step inv0 sel0 m1 sel1 step0 spec (bv_of ipN lt) (by decide) (by decide)
      (fun _ _ may => may)
  refine ⟨e0.before, ?_, ?_, out_val inv0 src0 sel0 (before.prefix eq)
    ⟨Span.at a0, live, by show a0 ≤ e0.before.RIP.toNat; omega,
      by show e0.before.RIP.toNat ≤ a0; omega, List.nil_prefix⟩⟩
  · rw [rg reg regs, ld]
    rfl
  · rw [show (0x447b18 : BitVec 64) = BitVec.ofNat 64 0x447b18 from rfl,
      word_since inv sel eq sel1 kept (by decide) (by decide)
        (fun j hj => ⟨_, bytes, by dsimp only; omega, by dsimp only; omega⟩)]
    exact same

theorem key1_use {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h) (on : ∃ p ∈ key1.live, onSpan h (ctxOf t) p) :
    ∃ t0 : KernelState, t.regValue .rax = memLoad t0.external 0x447b10 64 ∧
      memLoad t.external 0x447b18 64 = memLoad t0.external 0x447b18 64 ∧ Out t0 :=
  use_val (reg := .rax) F4011a0P07.row402f89 rfl rfl (by simp [key1]) (by simp [key1]) (by simp [outRow])
    key1_holds rfl W4011a0P07.write402f89 (by decide)
    (fun {_ u _} e => by rw [show u.regValue .rax = _ from e.writes]; rfl) inv src sel before on

theorem key2_use {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h) (on : ∃ p ∈ key2.live, onSpan h (ctxOf t) p) :
    ∃ t0 : KernelState, t.regValue .rax = memLoad t0.external 0x447b10 64 ∧
      memLoad t.external 0x447b18 64 = memLoad t0.external 0x447b18 64 ∧ Out t0 :=
  use_val (reg := .rax) F4011a0P07.row40300a rfl rfl (by simp [key2]) (by simp [key2]) (by simp [outRow])
    key2_holds rfl W4011a0P07.write40300a (by decide)
    (fun {_ u _} e => by rw [show u.regValue .rax = _ from e.writes]; rfl) inv src sel before on

theorem doc_use {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (before : Before h) (on : ∃ p ∈ docRow.live, onSpan h (ctxOf t) p) :
    ∃ t0 : KernelState, t.regValue .rsi = memLoad t0.external 0x447b10 64 ∧
      memLoad t.external 0x447b18 64 = memLoad t0.external 0x447b18 64 ∧ Out t0 :=
  use_val (reg := .rsi) F4011a0P07.row403052 rfl rfl (by simp [docRow]) (by simp [docRow]) (by simp [outRow])
    doc_holds rfl W4011a0P07.write403052 (by decide)
    (fun {_ u _} e => by rw [show u.regValue .rsi = _ from e.writes]; rfl) inv src sel before on

end DecProv
end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecodedValues

/-! # The decoder walk's steps and `SrcInv`

One `StepOkS` per source of the walk (`srcs`), then the census sweep (every measured step into a
PC of the walk starts at a source) and the history induction `src_inv`, as in `MemcpySrc`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
namespace DecProv
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Sub.Kept WriteCensus

/-! ## Flags -/

theorem cmp_cf {n : Nat} (x y : BitVec n) : (cmpSpec x y).CF = decide (x.toNat < y.toNat) := rfl

theorem cmp_zf {n : Nat} (x y : BitVec n) : (cmpSpec x y).ZF = decide (x.toNat = y.toNat) := by
  unfold cmpSpec subSpec
  simp only
  by_cases e : x = y
  · subst e; simp
  · have hne : x - y ≠ 0#n := fun hz => e (by
      have h1 : x - y + y = 0#n + y := congrArg (· + y) hz
      rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h1)
    have : x.toNat ≠ y.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
    simp [hne, this]

theorem add_nc {x y : BitVec 64} (h : (addSpec x y).2.CF = false) :
    (x + y).toNat = x.toNat + y.toNat := by
  simp only [addSpec, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h
  exact h

theorem c2f (f : StatusFlags) (h : condHolds 2 f = false) : f.CF = false := by
  rw [show condHolds 2 f = f.CF by cases f; rfl] at h; exact h

theorem c3f (f : StatusFlags) (h : condHolds 3 f = false) : f.CF = true := by
  rw [show condHolds 3 f = !f.CF by cases f; rfl] at h; simpa using h

theorem c4f (f : StatusFlags) (h : condHolds 4 f = false) : f.ZF = false := by
  rw [show condHolds 4 f = f.ZF by cases f; rfl] at h; exact h

theorem c5f (f : StatusFlags) (h : condHolds 5 f = false) : f.ZF = true := by
  rw [show condHolds 5 f = !f.ZF by cases f; rfl] at h; simpa using h

theorem c7f (f : StatusFlags) (h : condHolds 7 f = false) : f.CF = true ∨ f.ZF = true := by
  rw [show condHolds 7 f = !(f.CF || f.ZF) by cases f; rfl] at h
  cases a : f.CF <;> cases b : f.ZF <;> simp_all

/-- A jump edge into a register-only clause that follows from the source clause and the branch
condition. -/
theorem edgeC {a t : Nat} {cl cl' : Cl} {b : Bool} {cc : BitVec 4}
    (la : table.lookup a = some cl) (lt : table.lookup t = some cl') (plain : cl'.plain = true)
    (imp : ∀ c, cl.Fact c → condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = b → cl'.Fact c) :
    ∀ c c' : ThreadContext, Clause a c → condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = b →
      (∀ r, c'.get r = c.get r) → Clause t c' :=
  fun c _ cl0 cond same =>
    someC lt (Cl.congr plain (fun r _ => same r) (imp c (source la cl0) cond))

/-! ## Steps that keep the clause -/

theorem t_402f1e : StepOkS 0x402f1e := keepS 0x402f1e 0x402f26
theorem t_402fa9 : StepOkS 0x402fa9 := keepS 0x402fa9 0x402fac
theorem t_402fac : StepOkS 0x402fac := keepS 0x402fac 0x402fb6
theorem t_40302a : StepOkS 0x40302a := keepS 0x40302a 0x403034
theorem t_403063 : StepOkS 0x403063 := keepS 0x403063 0x40306b
theorem t_40306b : StepOkS 0x40306b := keepS 0x40306b 0x403073
theorem t_403084 : StepOkS 0x403084 := keepS 0x403084 0x40308a
theorem t_403090 : StepOkS 0x403090 := keepS 0x403090 0x403097
theorem t_406098 : StepOkS 0x406098 := keepS 0x406098 0x40609c
theorem t_40609c : StepOkS 0x40609c := keepS 0x40609c 0x40609f
theorem t_40609f : StepOkS 0x40609f := keepS 0x40609f 0x4060a2
theorem t_4060a2 : StepOkS 0x4060a2 := keepS 0x4060a2 0x4060a5
theorem t_406364 : StepOkS 0x406364 := keepS 0x406364 0x406368
theorem t_406368 : StepOkS 0x406368 := keepS 0x406368 0x40636b
theorem t_40636b : StepOkS 0x40636b := keepS 0x40636b 0x40636e
theorem t_40636e : StepOkS 0x40636e := keepS 0x40636e 0x406371
theorem t_406389 : StepOkS 0x406389 := keepS 0x406389 0x40638d

/-! ## Conditional jumps -/

theorem j_402f18 : StepOkS 0x402f18 :=
  jcc32S (t := 0x4057dd) (n := 0x402f1e) 3 0x28bf (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .cfLe) (cl' := .le .rax 0x3000) (by decide) (by decide) rfl
      fun _ f cond => f (c3f _ cond))

theorem j_402f94 : StepOkS 0x402f94 :=
  jcc32S (t := 0x4057dd) (n := 0x402f9a) 4 0x2843 (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .zfNz .rax) (cl' := .nz .rax) (by decide) (by decide) rfl
      fun _ f cond => f (c4f _ cond))

theorem j_402fa3 : StepOkS 0x402fa3 :=
  jcc32S (t := 0x4057dd) (n := 0x402fa9) 5 0x2834 (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .zfReq .rax 11) (cl' := .req .rax 11) (by decide) (by decide) rfl
      fun _ f cond => f (c5f _ cond))

theorem j_403015 : StepOkS 0x403015 :=
  jcc32S (t := 0x4057dd) (n := 0x40301b) 4 0x27c2 (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .zfNz .rax) (cl' := .nz .rax) (by decide) (by decide) rfl
      fun _ f cond => f (c4f _ cond))

theorem j_403024 : StepOkS 0x403024 :=
  jcc32S (t := 0x4057dd) (n := 0x40302a) 5 0x27b3 (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .zfReq .rax 8) (cl' := .req .rax 8) (by decide) (by decide) rfl
      fun _ f cond => f (c5f _ cond))

theorem j_40305d : StepOkS 0x40305d :=
  jcc32S (t := 0x4057dd) (n := 0x403063) 4 0x277a (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .zfNz .rsi) (cl' := .nz .rsi) (by decide) (by decide) rfl
      fun _ f cond => f (c4f _ cond))

theorem j_403073 : StepOkS 0x403073 :=
  jcc32S (t := 0x4057dd) (n := 0x403079) 5 0x2764 (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .nz .rsi) (cl' := .nz .rsi) (by decide) (by decide) rfl fun _ f _ => f)

theorem j_40308a : StepOkS 0x40308a :=
  jcc32S (t := 0x405e09) (n := 0x403090) 3 0x2d79 (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .reqR .rsi .r14) (cl' := .reqR .rsi .r14) (by decide) (by decide) rfl
      fun _ f _ => f)

theorem j_4060a5 : StepOkS 0x4060a5 :=
  jcc8S (t := 0x4060be) (n := 0x4060a7) 6 0x17
    (onT := edgeC (cl := .le .rdx 0x3000) (cl' := .le .rdx 0x3000) (by decide) (by decide) rfl
      fun _ f _ => f)
    (onF := fun _ c' _ _ _ => noneC (by decide) c')

theorem j_4060c4 : StepOkS 0x4060c4 :=
  jcc32S (t := 0x40629e) (n := 0x4060ca) 2 0x1d4 (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .addc) (cl' := .sum) (by decide) (by decide) rfl
      fun _ f cond => ⟨f.1, f.2 (c2f _ cond)⟩)

theorem j_4060cd : StepOkS 0x4060cd :=
  jcc32S (t := 0x40629e) (n := 0x4060d3) 7 0x1cb (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .cmpd) (cl' := .fit) (by decide) (by decide) rfl
      fun _ f cond => f (c7f _ cond))

theorem j_406371 : StepOkS 0x406371 :=
  jcc8S (t := 0x406379) (n := 0x406373) 6 0x6
    (onT := edgeC (cl := .le .rdx 0x3000) (cl' := .le .rdx 0x3000) (by decide) (by decide) rfl
      fun _ f _ => f)
    (onF := fun _ c' _ _ _ => noneC (by decide) c')

theorem j_40637f : StepOkS 0x40637f :=
  jcc8S (t := 0x40639c) (n := 0x406381) 2 0x1b (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .addc) (cl' := .sum) (by decide) (by decide) rfl
      fun _ f cond => ⟨f.1, f.2 (c2f _ cond)⟩)

theorem j_406384 : StepOkS 0x406384 :=
  jcc8S (t := 0x40639c) (n := 0x406386) 7 0x16 (onT := fun _ c' _ _ _ => noneC (by decide) c')
    (onF := edgeC (cl := .cmpd) (cl' := .fit) (by decide) (by decide) rfl
      fun _ f cond => f (c7f _ cond))

/-! ## `gate_phase`'s steps -/

/-- `cmp $0x3001,%rax`. -/
theorem s_402f12 : StepOkS 0x402f12 :=
  fastS F4011a0P07.row402f12 (n := 0x402f18) (cl' := .cfLe)
    (move := fun {_ s _ i u _} inv _ active step pc _ _ eff => by
      have c : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
          decide ((s.regValue .rax).toNat < 0x3001) := by
        rw [show (StatusFlags.ofRFLAGS u.RFLAGS).CF = _ from eff.flags.1, cmp_cf]
        rfl
      have rax : u.regValue .rax = s.regValue .rax :=
        DecProv.kept (a := 0x402f12) (by decide +kernel) inv active pc step
      simp only [Cl.Fact, cf_ctxOf, rv_ctxOf, rax, c, decide_eq_true_eq]
      omega)

/-- `test %r,%r` in `gate_phase` into `zfNz r`. -/
theorem testS (row : FastEffectSite) {a n : Nat} (r : X86.Syntax.Reg)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : nexts.lookup a = some n := by decide)
    (lookN : table.lookup n = some (.zfNz r) := by decide)
    (zf : ∀ {s u b}, (row.effect (attemptState s b)).Holds s u →
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue r &&& s.regValue r) == 0) := by
      intro s u b e; exact e.flags.2.2.2.1)
    (keep : keeps a r = true := by decide +kernel) (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  fastS row pcEq nx lookN lt (move := fun {_ s _ i u _} inv _ active step pc _ _ eff => by
    have z := zf eff
    have k : u.regValue r = s.regValue r := DecProv.kept keep inv active pc step
    simp only [Cl.Fact, zf_ctxOf, rv_ctxOf, k, z]
    intro hz h0
    have e : s.regValue r = 0 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    rw [e] at hz
    simp at hz)

theorem s_402f91 : StepOkS 0x402f91 := testS F4011a0P07.row402f91 (n := 0x402f94) .rax
theorem s_403012 : StepOkS 0x403012 := testS F4011a0P07.row403012 (n := 0x403015) .rax
theorem s_40305a : StepOkS 0x40305a := testS F4011a0P07.row40305a (n := 0x40305d) .rsi

/-- `cmp $k,0x148(%rsp)` after a key's pointer test: equal means the key lies in the slice. -/
theorem keyS (row : FastEffectSite) {a n k : Nat} {R : Row}
    (use : ∀ {h t w}, Invariant installed h t w → SourceFacts h t → Control.selected t →
      Before h → (∃ p ∈ R.live, onSpan h (ctxOf t) p) →
      ∃ t0 : KernelState, t.regValue .rax = memLoad t0.external 0x447b10 64 ∧
        memLoad t.external 0x447b18 64 = memLoad t0.external 0x447b18 64 ∧ Out t0)
    (live : R.live.any (fun p => p.chain.isEmpty && decide (p.lo ≤ a) && decide (a ≤ p.hi)) = true
      := by decide)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : nexts.lookup a = some n := by decide)
    (look : table.lookup a = some (.nz .rax) := by decide)
    (lookN : table.lookup n = some (.zfReq .rax k) := by decide)
    (zf : ∀ {s u b}, (row.effect (attemptState s b)).Holds s u →
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
        decide ((memLoad s.external (s.regValue .rsp + 0x148) 64).toNat = k))
    (keep : keeps a .rax = true := by decide +kernel)
    (inPhase : 0x4011b1 ≤ a ∧ a ≤ 0x4057e4 := by decide) (lt : a < 2 ^ 64 := by decide) :
    StepOkS a :=
  fastS row pcEq nx lookN lt (move := fun {_ s _ i u _} inv sf active step pc before c eff => by
    have z := zf eff
    have rsp := rspPhase inv active (by omega) (by omega)
    rw [rsp] at z
    have k0 : u.regValue .rax = s.regValue .rax := DecProv.kept keep inv active pc step
    have nz : rv (ctxOf s) .rax ≠ 0 := source look c
    rw [rv_ctxOf] at nz
    obtain ⟨t0, ra, ln, out⟩ := use inv sf active before (cover pc live)
    simp only [Cl.Fact, zf_ctxOf, rv_ctxOf, k0, z, decide_eq_true_eq]
    intro hk
    have hk' : (memLoad s.external 0x447b18 64).toNat = k := hk
    rw [ln] at hk'
    rw [ra] at nz ⊢
    rcases out with z0 | sl
    · exact absurd (by rw [z0]; rfl) nz
    · rw [hk'] at sl; exact sl)

theorem s_402f9a : StepOkS 0x402f9a :=
  keyS F4011a0P07.row402f9a (n := 0x402fa3) (k := 11) key1_use
    (zf := fun {s u _} e => by
      rw [show (StatusFlags.ofRFLAGS u.RFLAGS).ZF = _ from e.flags.2.2.2.1, cmp_zf]
      rfl)

theorem s_40301b : StepOkS 0x40301b :=
  keyS F4011a0P07.row40301b (n := 0x403024) (k := 8) key2_use
    (zf := fun {s u _} e => by
      rw [show (StatusFlags.ofRFLAGS u.RFLAGS).ZF = _ from e.flags.2.2.2.1, cmp_zf]
      rfl)

/-- `mov 0x148(%rsp),%rax`: the document's length, with its non-null pointer in `rsi`. -/
theorem s_403079 : StepOkS 0x403079 :=
  fastS F4011a0P07.row403079 (n := 0x403081) (cl' := .reqR .rsi .rax)
    (move := fun {_ s _ i u _} inv sf active step pc before c eff => by
      have w : u.regValue .rax = memLoad s.external (s.regValue .rsp + 0x148) 64 := by
        rw [show u.regValue .rax = _ from eff.writes]; rfl
      have rsp := rspPhase inv active (by omega) (by omega)
      rw [rsp] at w
      have k0 : u.regValue .rsi = s.regValue .rsi :=
        DecProv.kept (a := 0x403079) (by decide +kernel) inv active pc step
      have nz : rv (ctxOf s) .rsi ≠ 0 := source (cl := .nz .rsi) (by decide) c
      rw [rv_ctxOf] at nz
      obtain ⟨t0, ra, ln, out⟩ := doc_use inv sf active before (cover pc (by decide))
      simp only [Cl.Fact, rv_ctxOf, k0, w]
      rw [show (0x4479d0 : BitVec 64) + 0x148 = 0x447b18 from rfl, ln, ra]
      rw [ra] at nz
      rcases out with z0 | sl
      · exact absurd (by rw [z0]; rfl) nz
      · exact sl)

/-- `mov %rax,%r14`. -/
theorem s_403081 : StepOkS 0x403081 :=
  fastS F4011a0P07.row403081 (n := 0x403084) (cl' := .reqR .rsi .r14)
    (move := fun {_ s _ i u _} inv _ active step pc _ c eff => by
      have w : u.regValue .r14 = s.regValue .rax := by
        rw [show u.regValue .r14 = _ from eff.writes]; rfl
      have k0 : u.regValue .rsi = s.regValue .rsi :=
        DecProv.kept (a := 0x403081) (by decide +kernel) inv active pc step
      have f : InRequest (rv (ctxOf s) .rsi) (rv (ctxOf s) .rax) :=
        source (cl := .reqR .rsi .rax) (by decide) c
      simp only [Cl.Fact, rv_ctxOf, k0, w] at f ⊢
      exact f)

/-- `mov %r14,%rdx`. -/
theorem s_403097 : StepOkS 0x403097 :=
  fastS F4011a0P07.row403097 (n := 0x40309a) (cl' := .reqR .rsi .rdx)
    (move := fun {_ s _ i u _} inv _ active step pc _ c eff => by
      have w : u.regValue .rdx = s.regValue .r14 := by
        rw [show u.regValue .rdx = _ from eff.writes]; rfl
      have k0 : u.regValue .rsi = s.regValue .rsi :=
        DecProv.kept (a := 0x403097) (by decide +kernel) inv active pc step
      have f : InRequest (rv (ctxOf s) .rsi) (rv (ctxOf s) .r14) :=
        source (cl := .reqR .rsi .r14) (by decide) c
      simp only [Cl.Fact, rv_ctxOf, k0, w] at f ⊢
      exact f)

/-! ## `tstr` and `bstr_max` after `head` -/

/-- `mov 0x8(%r14),%rdx`: `rdx = Dec.len ≤ 0x3000`. -/
theorem lenS (row : GateEffectSite) {a n : Nat}
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : nexts.lookup a = some n := by decide)
    (lookN : table.lookup n = some (.le .rdx 0x3000) := by decide)
    (wr : ∀ {s u b}, (row.effect (attemptState s b)).Holds s u →
      u.regValue .rdx = memLoad s.external (s.regValue .r14 + 8) 64 := by
      intro s u b e; exact e.writes)
    (struct : a ∈ structPCs := by decide) (r14 : a ∈ r14OutPCs := by decide)
    (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  gateS row pcEq nx lookN lt (move := fun {_ s _ i u _} inv sf active step pc before _ eff => by
    have w := wr eff
    have r := r14_out_pc inv (parts_of_src sf) (past_of_src sf) active (by rw [pc]; exact r14)
    have d := struct_of inv sf active before (by rw [pc]; exact struct)
    simp only [Cl.Fact, rv_ctxOf]
    rw [w, r]
    exact d.2)

theorem s_406094 : StepOkS 0x406094 := lenS F406060.row406094 (n := 0x406098)
theorem s_406360 : StepOkS 0x406360 := lenS F406310.row406360 (n := 0x406364)

/-- `mov %rdi,%rsi`. -/
theorem movS (row : GateEffectSite) {a n : Nat}
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : nexts.lookup a = some n := by decide)
    (look : table.lookup a = some (.le .rdx 0x3000) := by decide)
    (lookN : table.lookup n = some .mov := by decide)
    (wr : ∀ {s u b}, (row.effect (attemptState s b)).Holds s u →
      u.regValue .rsi = s.regValue .rdi := by intro s u b e; exact e.writes)
    (kd : keeps a .rdx = true := by decide +kernel) (ki : keeps a .rdi = true := by decide +kernel)
    (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  gateS row pcEq nx lookN lt (move := fun {_ s _ i u _} inv _ active step pc _ c eff => by
    have f : rv (ctxOf s) .rdx ≤ 0x3000 := source look c
    simp only [Cl.Fact, rv_ctxOf, wr eff, DecProv.kept kd inv active pc step,
      DecProv.kept ki inv active pc step] at f ⊢
    exact ⟨f, by trivial⟩)

theorem s_4060be : StepOkS 0x4060be := movS F406060.row4060be (n := 0x4060c1)
theorem s_406379 : StepOkS 0x406379 := movS F406310.row406379 (n := 0x40637c)

/-- `add %rax,%rsi`: no carry means `rsi = pos + n`. -/
theorem addS (row : GateEffectSite) {a n : Nat}
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : nexts.lookup a = some n := by decide)
    (look : table.lookup a = some .mov := by decide)
    (lookN : table.lookup n = some .addc := by decide)
    (wr : ∀ {s u b}, (row.effect (attemptState s b)).Holds s u →
      u.regValue .rsi = s.regValue .rsi + s.regValue .rax := by intro s u b e; exact e.writes)
    (cf : ∀ {s u b}, (row.effect (attemptState s b)).Holds s u →
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (addSpec (s.regValue .rsi) (s.regValue .rax)).2.CF := by
      intro s u b e; exact e.flags.1)
    (kd : keeps a .rdx = true := by decide +kernel) (ki : keeps a .rdi = true := by decide +kernel)
    (ka : keeps a .rax = true := by decide +kernel)
    (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  gateS row pcEq nx lookN lt (move := fun {_ s _ i u _} inv _ active step pc _ c eff => by
    have f : rv (ctxOf s) .rdx ≤ 0x3000 ∧ rv (ctxOf s) .rsi = rv (ctxOf s) .rdi :=
      source look c
    have c0 := cf eff
    simp only [Cl.Fact, rv_ctxOf, cf_ctxOf, wr eff, DecProv.kept kd inv active pc step,
      DecProv.kept ki inv active pc step, DecProv.kept ka inv active pc step, c0] at f ⊢
    refine ⟨f.1, fun nc => ?_⟩
    rw [add_nc nc, f.2])

theorem s_4060c1 : StepOkS 0x4060c1 := addS F406060.row4060c1 (n := 0x4060c4)
theorem s_40637c : StepOkS 0x40637c := addS F406310.row40637c (n := 0x40637f)

/-- `cmp %rdx,%rsi`: below or equal means `pos + n ≤ len ≤ 0x3000`. -/
theorem cmpS (row : GateEffectSite) {a n : Nat}
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : nexts.lookup a = some n := by decide)
    (look : table.lookup a = some .sum := by decide)
    (lookN : table.lookup n = some .cmpd := by decide)
    (cf : ∀ {s u b}, (row.effect (attemptState s b)).Holds s u →
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec (s.regValue .rsi) (s.regValue .rdx)).CF := by
      intro s u b e; exact e.flags.1)
    (zf : ∀ {s u b}, (row.effect (attemptState s b)).Holds s u →
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rsi) (s.regValue .rdx)).ZF := by
      intro s u b e; exact e.flags.2.2.2.1)
    (ki : keeps a .rdi = true := by decide +kernel) (ka : keeps a .rax = true := by decide +kernel)
    (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  gateS row pcEq nx lookN lt (move := fun {_ s _ i u _} inv _ active step pc _ c eff => by
    have f : rv (ctxOf s) .rdx ≤ 0x3000 ∧
        rv (ctxOf s) .rsi = rv (ctxOf s) .rdi + rv (ctxOf s) .rax :=
      source look c
    simp only [Cl.Fact, rv_ctxOf, cf_ctxOf, zf_ctxOf, cf eff, zf eff, cmp_cf, cmp_zf,
      DecProv.kept ki inv active pc step, DecProv.kept ka inv active pc step,
      decide_eq_true_eq] at f ⊢
    omega)

theorem s_4060ca : StepOkS 0x4060ca := cmpS F406060.row4060ca (n := 0x4060cd)
theorem s_406381 : StepOkS 0x406381 := cmpS F406310.row406381 (n := 0x406384)

/-- `mov (%r14),%r8`: `r8 = Dec.buf`. -/
theorem s_4060d3 : StepOkS 0x4060d3 :=
  gateS F406060.row4060d3 (n := 0x4060d6) (cl' := .base)
    (move := fun {_ s _ i u _} inv sf active step pc before c eff => by
      have w : u.regValue .r8 = memLoad s.external (s.regValue .r14 + 0) 64 := eff.writes
      have r := r14_out_pc inv (parts_of_src sf) (past_of_src sf) active (by rw [pc]; decide)
      have d := struct_of inv sf active before (by rw [pc]; decide)
      have f : rv (ctxOf s) .rdi + rv (ctxOf s) .rax ≤ 0x3000 :=
        source (cl := .fit) (by decide) c
      simp only [Cl.Fact, rv_ctxOf, w, r,
        DecProv.kept (a := 0x4060d3) (r := .rdi) (by decide +kernel) inv active pc step,
        DecProv.kept (a := 0x4060d3) (r := .rax) (by decide +kernel) inv active pc step] at f ⊢
      refine ⟨?_, f⟩
      rw [show (0x447a50 : BitVec 64) + 0 = 0x447a50 from rfl, d.1]
      rfl)

/-- `add (%r14),%rdi`: the slice pointer `buf + pos`. -/
theorem s_406386 : StepOkS 0x406386 :=
  gateS F406310.row406386 (n := 0x406389) (cl' := .reqR .rdi .rax)
    (move := fun {_ s _ i u _} inv sf active step pc before c eff => by
      have w : u.regValue .rdi = s.regValue .rdi + memLoad s.external (s.regValue .r14 + 0) 64 :=
        eff.writes
      have r := r14_out_pc inv (parts_of_src sf) (past_of_src sf) active (by rw [pc]; decide)
      have d := struct_of inv sf active before (by rw [pc]; decide)
      have f : rv (ctxOf s) .rdi + rv (ctxOf s) .rax ≤ 0x3000 :=
        source (cl := .fit) (by decide) c
      have ka : u.regValue .rax = s.regValue .rax :=
        DecProv.kept (a := 0x406386) (by decide +kernel) inv active pc step
      rw [rv_ctxOf, rv_ctxOf] at f
      simp only [Cl.Fact, rv_ctxOf, w, r, ka]
      rw [show (0x447a50 : BitVec 64) + 0 = 0x447a50 from rfl, d.1]
      have sum : (s.regValue .rdi + 0x44e040).toNat = (s.regValue .rdi).toNat + 0x44e040 := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt (by have : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl; omega)
      unfold InRequest
      rw [sum]
      omega)

/-! ## The walk -/

/-- The sources of the walk. -/
def srcs : List Nat := [
  0x402f12, 0x402f18, 0x402f1e, 0x402f91, 0x402f94, 0x402f9a, 0x402fa3, 0x402fa9, 0x402fac,
  0x403012, 0x403015, 0x40301b, 0x403024, 0x40302a, 0x40305a, 0x40305d, 0x403063, 0x40306b,
  0x403073, 0x403079, 0x403081, 0x403084, 0x40308a, 0x403090, 0x403097,
  0x406094, 0x406098, 0x40609c, 0x40609f, 0x4060a2, 0x4060a5, 0x4060be, 0x4060c1, 0x4060c4,
  0x4060ca, 0x4060cd, 0x4060d3,
  0x406360, 0x406364, 0x406368, 0x40636b, 0x40636e, 0x406371, 0x406379, 0x40637c, 0x40637f,
  0x406381, 0x406384, 0x406386, 0x406389]

theorem allSteps : ∀ a ∈ srcs, StepOkS a := by
  simp only [srcs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨s_402f12, j_402f18, t_402f1e, s_402f91, j_402f94, s_402f9a, j_402fa3, t_402fa9,
    t_402fac, s_403012, j_403015, s_40301b, j_403024, t_40302a, s_40305a, j_40305d, t_403063,
    t_40306b, j_403073, s_403079, s_403081, t_403084, j_40308a, t_403090, s_403097,
    s_406094, t_406098, t_40609c, t_40609f, t_4060a2, j_4060a5, s_4060be, s_4060c1, j_4060c4,
    s_4060ca, j_4060cd, s_4060d3,
    s_406360, t_406364, t_406368, t_40636b, t_40636e, j_406371, s_406379, s_40637c, j_40637f,
    s_406381, j_406384, s_406386, t_406389⟩

set_option maxRecDepth 32768 in
theorem sweep : Census.All.allEntries.all (Pid1Entries.intoOk srcs zone) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem calls : Census.All.allEntries.all (Pid1Entries.callOk zone) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem zone_ok : zone.all (fun n => ReleasePC.reached n &&
    ReleasePC.cryptoCalls.all fun row => row.2.2 != n) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sys_ok : (Coverage.syscallRows.map Prod.fst).all (fun n =>
    decide (n + 2 < 2 ^ 64) && (table.lookup (n + 2)).isNone) = true := by decide +kernel

theorem bounds : ∀ n ∈ zone, ReleasePC.reached n = true ∧
    ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n := by
  intro n mem
  have ok := List.all_eq_true.mp zone_ok n mem
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ok
  exact ⟨ok.1, ok.2⟩

theorem clause_completed {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (v : BitVec 64) : Clause (entry.complete v).RIP.toNat (entry.complete v) := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst :=
    List.mem_map.mpr ⟨_, regs.row, rfl⟩
  have ok := List.all_eq_true.mp sys_ok _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  unfold Clause
  rw [Census.syscallComplete_rip, rip, Pid1Entries.Tail.toNat_add_two, Nat.mod_eq_of_lt ok.1, ok.2]
  trivial

theorem src_boot {b s} (loaded : sBoot installed gateElf b = some s) : SrcInv s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  intro ctx vis
  rw [Control.activeContext sel.1 sel.2] at vis
  cases Option.some.inj vis
  have at_ : (ThreadContext.capture s).RIP.toNat = 0x400000 := by
    change s.RIP.toNat = 0x400000
    rw [bm.entry]
    rfl
  unfold Clause
  rw [at_]
  trivial

/-- One selected PID-1 step keeps the clause at the successor. -/
theorem clause_step {h s w i u es} (inv : Invariant installed h s w)
    (sf : SourceFacts h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (selU : Control.selected u) (held : SrcInv s)
    (before : Before h) : Clause u.RIP.toNat (ctxOf u) := by
  cases look : table.lookup u.RIP.toNat with
  | none =>
    unfold Clause
    rw [look]
    trivial
  | some cl =>
    have target : u.RIP.toNat ∈ zone := zone_eq ▸ List.mem_map.mpr ⟨_, mem_of_lookup look, rfl⟩
    rcases Pid1Entries.Wipe.into_cryptoS srcs zone sweep calls bounds inv sf active step selU
        target with src | ⟨f, tail, head, call, landed⟩
    · exact allSteps _ src inv sf active step rfl before
        (held (ctxOf s) (Control.activeContext active.1 active.2))
    · exfalso
      rcases Pid1Entries.readCall_continuation (h := h) (by rw [head]; exact List.mem_cons_self)
          call with ⟨_, cont⟩ | ⟨_, cont⟩ <;>
        (rw [landed, cont] at target; exact absurd target (by decide))

/-- `SrcInv` at every reachable state, and at the source of every earlier edge. -/
theorem src_inv {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) :
    SrcInv s ∧ Before h := by
  refine (fun all => ⟨all.1 sf, fun split => (all.2 split).1 (src_prefix sf split)⟩)
    (History.historyOfInvariant (A := fun h s => SourceFacts h s → SrcInv s)
      (fun _ loaded _ => src_boot loaded) ?_ inv)
  intro h e held past w source step sfU
  have sfS : SourceFacts h e.before := src_prefix sfU (tail := []) rfl
  have heldS : SrcInv e.before := held sfS
  have before : Before h := fun split => (past split).1 (src_prefix sfS split)
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis
    rcases Census.pid1_run_row_or_syscall source active step with
      row | ⟨task, entry, found, phase, _⟩
    · have selU := Pid1Entries.selected_of_row row active
      cases Pid1Entries.visible_selected selU vis
      exact clause_step source sfS active step selU heldS before
    · rw [Pid1Entries.hidden_of_carries found (Or.inl phase)] at vis
      cases vis
  · have mi := sfS.machine
    obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact heldS ctx old
    · exact clause_completed (Sub.Pid1Stack.measured_of_carries mi found carries) v

/-- The clause at the successor of an ordinary run. -/
theorem RunAfter.clause {h s w i u} (r : RunAfter h s w i u) :
    Clause u.RIP.toNat (ctxOf u) := by
  obtain ⟨held, before⟩ := src_inv r.inv r.src
  exact clause_step r.inv r.src r.on r.step r.after held before

end DecProv
end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

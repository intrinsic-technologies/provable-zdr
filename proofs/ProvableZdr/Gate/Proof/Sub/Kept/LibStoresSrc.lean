import ProvableZdr.Gate.Proof.Sub.Kept.CopyWalkSrc
import ProvableZdr.Gate.Proof.Sub.Kept.FdStepCore
import ProvableZdr.Gate.Proof.Sub.Kept.CleanupCore
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400400

/-! # The `rep` stores of the shared `memset` and `memcpy`

`memset` (`0x4066d0`) stores with `rep stos` at `0x406704`, `0x406709`, `0x40670f`, `memcpy`
(`0x4067f0`) with `rep movs` at `0x406807`, `0x406813`, `0x40681c`, one element `[rdi, rdi + w)`
per step. The provenance table names one object per caller (`pointerStore_frame_of_table`): the
phase stack `[0x4479d0, 0x447fd0)` for every caller but two, and the whole session for `memset`'s
caller `0x402bfc` and `memcpy`'s caller `0x40309a` (`table_split`). For those two the destination
is above `0x5510e9`:
* `memset_session_rdi`: `rdx = 0x5510f5` there (`LibRows.lean`), and the machine invariant's
  `ScrubProgress` keeps `rdi` at or above `rdx` through the three `rep stos`;
* `memcpy_session_rdi`: `rax = 0x5510e9` there (`LibRows.lean`), and `CopyInv` (`CopyWalk.lean`)
  keeps `rdi` at or above `rax`.
An element at `rdi ≥ D` lands at or above `D`, or wraps below 8 (`rep_addr`). So every such store
keeps each byte of `RepClear`: in `[8, 0x5510e9)` and off the phase stack (`rep_keeps`). The child
slot and `ACTIVE` (`repStores_keep`) and the BSS descriptor bytes (`repStores_keepFd`) are inside
`RepClear`. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.LibStores
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept
open ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc (ctxOf here_of)

/-! ### Statements -/

/-- The loose stores of `ChildSlot` in this file's area. -/
def libStorePCs : List Nat := [0x406704, 0x406709, 0x40670f, 0x406807, 0x406813, 0x40681c, 0x400487]

/-- The six `rep` stores of `memset` and `memcpy`. -/
def repStorePCs : List Nat := [0x406704, 0x406709, 0x40670f, 0x406807, 0x406813, 0x40681c]

/-- PID 1's selected step at `pc` keeps every byte of `Q` (`SlotLoose.StoreKeeps` for any byte
set). -/
def StoreKeepsQ (Q : Nat → Prop) (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ a, Q a → Control.gateByte u a = Control.gateByte s a

/-- A selected store preserves the byte predicate at a state carrying source facts. -/
def StoreKeepsQS (Q : Nat → Prop) (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ a, Q a → Control.gateByte u a = Control.gateByte s a

/-- The bytes every `rep` store of `memset` and `memcpy` keeps: in `[8, 0x5510e9)` and off the
phase stack `[0x4479d0, 0x447fd0)`. -/
def RepClear (a : Nat) : Prop := 8 ≤ a ∧ a < 0x5510e9 ∧ (a < 0x4479d0 ∨ 0x447fd0 ≤ a)

/-- The top live frame was pushed by the CALL at `c`. -/
def TopCall (h : List Edge) (c : Nat) : Prop :=
  ∃ f, (callStack h)[0]? = some f ∧ f.edge.before.RIP.toNat = c

theorem chain_of_top {h : List Edge} {c : Nat} (top : TopCall h c) : [c] <+: callSites h := by
  obtain ⟨f, get, site⟩ := top
  unfold callSites
  cases hc : callStack h with
  | nil => rw [hc] at get; cases get
  | cons g t =>
    rw [hc] at get
    simp only [List.getElem?_cons_zero, Option.some.injEq] at get
    subst get
    exact ⟨t.map fun f => f.edge.before.RIP.toNat, by simp [site]⟩

/-! ### The table: the phase stack, or the session caller -/

/-- The object is the phase stack, or the alternative belongs to the caller `special`. -/
def altOK (special : Nat) (alt : PointerAlternative) : Bool :=
  (decide (alt.object.start = ⟨.phase, 0⟩) && decide (alt.object.capacity ≤ 0x600)) ||
    alt.caller.any fun c => c.1 == special

def repTableOK (pc special : Nat) : Bool :=
  pointerStorePCs.contains pc && ReleasePC.reached pc &&
    match pointerStoreAt pc with
    | some site => site.alternatives.all (altOK special)
    | none => false

set_option maxRecDepth 65536 in
theorem repTables_ok :
    (repTableOK 0x406704 0x402bfc && repTableOK 0x406709 0x402bfc && repTableOK 0x40670f 0x402bfc &&
      repTableOK 0x406807 0x40309a && repTableOK 0x406813 0x40309a &&
      repTableOK 0x40681c 0x40309a) = true := by
  decide +kernel

/-- At a `rep` store of the table, PID 1's step keeps every byte off the phase stack, or the top
live frame is the session caller's (the phase callers' address fact). -/
theorem table_split {pc special : Nat} (ok : repTableOK pc special = true) {h s w i u es}
    (inv : Invariant installed h s w) (parts : Parts h s) (active : Control.selected s)
    (at_ : s.RIP.toNat = pc) (step : Engine.step P s (.run i) = .next u es) :
    (∀ b, (b < 0x4479d0 ∨ 0x447fd0 ≤ b) → Control.gateByte u b = Control.gateByte s b) ∨
      TopCall h special := by
  subst at_
  unfold repTableOK at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨listed, reach⟩, ok⟩ := ok
  split at ok
  · rename_i site found
    have facts : HoldsAt gateTable h s (ThreadContext.capture s) :=
      parts.table.1 active (by simp [gateTable, ThreadContext.capture, reach])
    obtain ⟨alt, altMem, a0, start, guard, keep⟩ := pointerStore_frame_of_table inv active
      (by simpa using listed) found facts step
    have aok := List.all_eq_true.mp ok alt altMem
    unfold altOK at aok
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at aok
    rcases aok with ⟨st, cap⟩ | call
    · left
      intro b out
      apply keep b
      rw [st] at start
      obtain ⟨v, den, addr⟩ := start
      change v = Control.phaseSP at den
      subst den
      simp only [Int.add_zero] at addr
      have ps : Control.phaseSP = 0x4479d0 := rfl
      have e : a0 = 0x4479d0 := by omega
      omega
    · right
      cases hc : alt.caller with
      | none => rw [hc] at call; cases call
      | some c =>
        rw [hc] at call
        have eq : c.1 = special := by simpa using call
        have g := guard c (by simp [hc])
        obtain ⟨f, _, get, site, _⟩ := returnGuard_iff.mp g
        exact ⟨f, get, site.trans eq⟩
  · cases ok

/-! ### The session callers' destinations -/

/-- An element at `rdi ≥ D` lands at or above `D`, or wraps below 8. -/
theorem rep_addr {s : KernelState} {w D a : Nat} (le : D ≤ (s.regValue .rdi).toNat) (w8 : w ≤ 8)
    (may : (WriteCensus.WriteKind.rep w).MayWrite s a) : a < 8 ∨ D ≤ a := by
  obtain ⟨_, j, jlt, rfl⟩ := may
  have lt := (s.regValue .rdi).isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  by_cases wrap : (s.regValue .rdi).toNat + j < 2 ^ 64
  · rw [Nat.mod_eq_of_lt wrap]
    omega
  · left
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- `memset`'s caller `0x402bfc`: at its `rep stos`, `rdi ≥ 0x5510f5`. -/
theorem memset_session_rdiS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) (active : Control.selected s)
    (pc : s.RIP.toNat ∈ [0x406704, 0x406709, 0x40670f]) (top : TopCall h 0x402bfc) :
    0x5510f5 ≤ (s.regValue .rdi).toNat := by
  have pcs : s.RIP.toNat = 0x406704 ∨ s.RIP.toNat = 0x406709 ∨ s.RIP.toNat = 0x40670f := by
    simpa using pc
  have stos : (ThreadContext.capture s).RIP.toNat ∈ ReleasePC.stos := by
    change s.RIP.toNat ∈ _
    rcases pcs with e | e | e <;> rw [e] <;> decide
  obtain ⟨start, count, byte, prog⟩ :=
    inv.endpoint.refined.machine.scrub.stos _ (Control.activeContext active.1 active.2) stos
  have rdx : (ThreadContext.capture s).get .rdx = 0x5510f5 :=
    setRdx_atS inv sf (here_of active) ⟨⟨0x4066d6, 0x40670f, [0x402bfc]⟩, by simp [setRdxRow],
      by change 0x4066d6 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x40670f; omega,
      chain_of_top top⟩
  have r : (ThreadContext.capture s).RIP.toNat = s.RIP.toNat := rfl
  rcases prog.region with ⟨rec, _⟩ | ⟨site, rip, _⟩ | ⟨_, st, _⟩
  · rw [r] at rec
    exfalso
    rcases pcs with e | e | e <;> rw [e] at rec <;> exact absurd rec (by decide)
  · have n := congrArg BitVec.toNat rip
    rw [r] at n
    exfalso
    rcases pcs with e | e | e <;> rw [e] at n <;> cases site <;> exact absurd n (by decide)
  · have lower : start ≤ ((ThreadContext.capture s).get .rdi).toNat := prog.lower
    rw [st, rdx] at lower
    exact lower

/-- `memcpy`'s caller `0x40309a`: at its `rep movs`, `rdi ≥ 0x5510e9`. -/
theorem memcpy_session_rdiS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) (active : Control.selected s)
    (pc : s.RIP.toNat ∈ [0x406807, 0x406813, 0x40681c]) (top : TopCall h 0x40309a) :
    0x5510e9 ≤ (s.regValue .rdi).toNat := by
  have pcs : s.RIP.toNat = 0x406807 ∨ s.RIP.toNat = 0x406813 ∨ s.RIP.toNat = 0x40681c := by
    simpa using pc
  have rax : (ThreadContext.capture s).get .rax = 0x5510e9 :=
    cpyRax_atS inv sf (here_of active) ⟨⟨0x4067f3, 0x40681c, [0x40309a]⟩, by simp [cpyRaxRow],
      by change 0x4067f3 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x40681c; omega,
      chain_of_top top⟩
  have inC : (ThreadContext.capture s).RIP.toNat ∈ copyPCs := by
    change s.RIP.toNat ∈ copyPCs
    rcases pcs with e | e | e <;> rw [e] <;> decide
  have fact := copy_invS inv sf _ (Control.activeContext active.1 active.2) inC
  rw [rax] at fact
  exact fact

/-! ### The six `rep` stores -/

theorem rep_keepS {pc special D w : Nat} {a0 : BitVec 64} (spec : WriteCensus.WriteSpec a0 (.rep w))
    (pcEq : a0.toNat = pc) (w8 : w ≤ 8) (ok : repTableOK pc special = true) (dLe : 0x5510e9 ≤ D)
    (session : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = pc →
      TopCall h special → D ≤ (s.regValue .rdi).toNat) :
    StoreKeepsQS RepClear pc := by
  intro h s w' i u es inv sf active at_ step a q
  rcases table_split ok inv (parts_of_src sf) active at_ step with keep | top
  · exact keep a q.2.2
  · have le := session inv sf active at_ top
    refine (spec inv active (BitVec.eq_of_toNat_eq (at_.trans pcEq.symm)) step).1 a ?_
    intro may
    have q1 := q.1
    have q2 := q.2.1
    rcases rep_addr le w8 may with lt | ge <;> omega

theorem rep_keepsS : ∀ pc ∈ repStorePCs, StoreKeepsQS RepClear pc := by
  have t := repTables_ok
  simp only [Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩ := t
  have set {pc : Nat} (mem : pc ∈ [0x406704, 0x406709, 0x40670f]) :
      ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = pc →
        TopCall h 0x402bfc → 0x5510f5 ≤ (s.regValue .rdi).toNat :=
    fun inv sf act at_ top => memset_session_rdiS inv sf act (at_ ▸ mem) top
  have cpy {pc : Nat} (mem : pc ∈ [0x406807, 0x406813, 0x40681c]) :
      ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = pc →
        TopCall h 0x40309a → 0x5510e9 ≤ (s.regValue .rdi).toNat :=
    fun inv sf act at_ top => memcpy_session_rdiS inv sf act (at_ ▸ mem) top
  intro pc mem
  simp only [repStorePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rep_keepS WriteCensus.SpecialRows.w406704 rfl (by decide) t0 (by decide) (set (by decide))
  · exact rep_keepS WriteCensus.SpecialRows.w406709 rfl (by decide) t1 (by decide) (set (by decide))
  · exact rep_keepS WriteCensus.SpecialRows.w40670f rfl (by decide) t2 (by decide) (set (by decide))
  · exact rep_keepS WriteCensus.SpecialRows.w406807 rfl (by decide) t3 (by decide) (cpy (by decide))
  · exact rep_keepS WriteCensus.SpecialRows.w406813 rfl (by decide) t4 (by decide) (cpy (by decide))
  · exact rep_keepS WriteCensus.SpecialRows.w40681c rfl (by decide) t5 (by decide) (cpy (by decide))

/-! ### The child slot and the BSS descriptor bytes -/

theorem childSlot_clear {a : Nat} (q : Sub.MTruncate.ChildSlotAddress a) : RepClear a := by
  unfold Sub.MTruncate.ChildSlotAddress at q
  unfold RepClear
  omega

theorem bssFd_clear {a : Nat} (q : BssFdAddress a) : RepClear a := by
  unfold BssFdAddress at q
  unfold RepClear
  omega

theorem keepsQ_monoS {Q R : Nat → Prop} (sub : ∀ a, Q a → R a) {pc : Nat}
    (k : StoreKeepsQS R pc) : StoreKeepsQS Q pc :=
  fun inv sf active at_ step a q => k inv sf active at_ step a (sub a q)

theorem repStores_keepS : ∀ pc ∈ repStorePCs, StoreKeepsS pc := fun pc mem =>
  keepsQ_monoS (fun _ => childSlot_clear) (rep_keepsS pc mem)

theorem repStores_keepFdS : ∀ pc ∈ repStorePCs, StoreKeepsQS BssFdAddress pc := fun pc mem =>
  keepsQ_monoS (fun _ => bssFd_clear) (rep_keepsS pc mem)


theorem cleanup_40042eS : StoreKeepsQS BssFdAddress 0x40042e := by
  intro h s w i u es inv sf active at_ step a q
  have rb := rbp_body_src inv sf active (by omega) (by omega)
  refine (W400400.write40042e inv active (BitVec.eq_of_toNat_eq at_) step).1 a ?_
  rintro ⟨j, jlt, rfl⟩
  have g : gpr64 s 5 = 0x451080 := rb
  rw [g] at q
  unfold BssFdAddress at q
  have e : ((0x451080 : BitVec 64) + 0x18 + BitVec.ofNat 64 j).toNat = 0x451098 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ((0x451080 : BitVec 64) + 0x18).toNat = 0x451098 := by decide
    rw [this]
    omega
  rw [e] at q
  omega

/-! ### The store at `0x400487` -/

/-- At `movl $-1,(%rax)` (`0x400487`) `rax` points into the pipe pair. -/
theorem store487_raxS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) (active : Control.selected s)
    (at_ : s.RIP.toNat = 0x400487) :
    0x451080 ≤ (s.regValue .rax).toNat ∧ (s.regValue .rax).toNat ≤ 0x451094 := by
  have c : Loop.Clause 0x400487 (ctxOf s) := by
    have c := loop_inv_src inv sf (ctxOf s) (Control.activeContext active.1 active.2)
    rwa [show (ctxOf s).RIP.toNat = 0x400487 from at_] at c
  have f : Loop.OFact (some .baseA2) (ctxOf s) := Loop.source (j := .reg .baseA2) (by decide) c
  exact ⟨f.2.2.2.1, f.2.2.2.2.1⟩

/-- `movl $-1,(%rax)` at `0x400487` writes inside `[0x451080, 0x451098)`. -/
theorem cleanup_400487S : StoreKeepsQS (fun a => a < 0x451080 ∨ 0x451098 ≤ a) 0x400487 := by
  intro h s w i u es inv sf active at_ step a q
  obtain ⟨lo, hi⟩ := store487_raxS inv sf active at_
  refine (W400400.write400487 inv active (BitVec.eq_of_toNat_eq at_) step).1 a ?_
  rintro ⟨j, jlt, rfl⟩
  have g0 : (gpr64 s 0).toNat = (s.regValue .rax).toNat := rfl
  have z : (0x0 : BitVec 64).toNat = 0 := rfl
  have addr : (gpr64 s 0 + 0x0 + BitVec.ofNat 64 j).toNat = (s.regValue .rax).toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, g0, z, Nat.add_zero,
      Nat.mod_eq_of_lt (s.regValue .rax).isLt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [addr] at q
  omega

/-! ### The library stores -/

theorem slot_clear_487 {a : Nat} (q : Sub.MTruncate.ChildSlotAddress a) :
    a < 0x451080 ∨ 0x451098 ≤ a := by
  unfold Sub.MTruncate.ChildSlotAddress at q
  omega

/-- The seven library stores keep the child slot bytes (`ACTIVE`, `[0x451098, 0x4510a0)`). -/
theorem libStores_keepS : ∀ pc ∈ libStorePCs, StoreKeepsS pc := by
  intro pc mem
  simp only [libStorePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 · exact repStores_keepS _ (by decide)
  exact keepsQ_monoS (fun _ => slot_clear_487) cleanup_400487S

/-- All library stores but the pipe writer `0x400487` keep the BSS descriptor bytes. -/
theorem libStores_keepFdS :
    ∀ pc ∈ libStorePCs, pc ≠ 0x400487 → FdStoreKeepsS pc := by
  intro pc mem ne
  simp only [libStorePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 · exact repStores_keepFdS _ (by decide)
  exact absurd rfl ne

/-- The same, with `0x40042e` (`Request::cleanup`'s `movq $0,0x18(%rbp)`) added. -/
theorem libStores_keepFdS' :
    ∀ pc ∈ 0x40042e :: libStorePCs, pc ≠ 0x400487 → FdStoreKeepsS pc := by
  intro pc mem ne
  rcases List.mem_cons.mp mem with rfl | m
  · exact cleanup_40042eS
  · exact libStores_keepFdS pc m ne

end ProvableZdr.Gate.Proof.Sub.Kept.LibStores

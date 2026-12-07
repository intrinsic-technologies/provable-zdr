import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.TailLanes
import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc
import ProvableZdr.Gate.Proof.Sub.Kept.InCall
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApartSrc
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Clock
import ProvableZdr.Gate.Census.IdleScrub

/-! # The WEIGHTS marker behind the not-last exit

`midRow` keeps the keys, the wrapping key and the state byte from PID 1's step at the WEIGHTS marker
(`0x400da8`) through main's call, `record_phase`'s call and `gate_phase`'s WEIGHTS handler up to the
not-last exit at `0x403221`: the chunk open (crypto CALL `0x401398`, output in the receive buffer),
the model-file write loop (syscall stub `0x400160`, `write`) and the index increment at
`0x403216` (into `[0x5510d8, 0x5510dc)`, by hand with `rbx = 0x44e040`), and `memset`'s `rep`
stores (by hand, `LibStores.rep_keepsS`).

`mid_marker` returns the anchor at a selected `0x403221` under the WEIGHTS chain: PID 1's step at
the marker, no site entry after it (a site state is selected, so the stay puts it on the row, whose
only site PC is the marker, and PID 1's next own step from there would be a later anchor step), and
the row's bytes at `0x403221` equal to those after the marker step. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Sub.Kept Pid1Entries.Weights

def midRow : Row where
  anchors := [.at 0x400da8 []]
  live := [
    ⟨0x400daf, 0x400dbe, []⟩,
    ⟨0x4011a0, 0x4011c0, chain⟩,
    ⟨0x40133a, 0x4013a2, chain⟩,
    ⟨0x403111, 0x403221, chain⟩,
    ⟨0x400014, 0x400020, [0x400dbe]⟩,
    ⟨0x4066d0, 0x406714, [0x40313f, 0x400020, 0x400dbe]⟩,
    ⟨0x406720, 0x4067ef, [0x4031bd, 0x400020, 0x400dbe]⟩,
    ⟨0x400160, 0x400170, [0x4031e9, 0x400020, 0x400dbe]⟩,
    ⟨0x406820, 0x40698e, [0x406789, 0x4031bd, 0x400020, 0x400dbe]⟩]
  dead := beforeReady.dead
  bytes := [(0x451060, 0x451080), (0x4510a0, 0x4510b0), (0x5510e0, 0x5510e1)]
  byHand := [0x406704, 0x406709, 0x40670f, 0x403216]

set_option maxRecDepth 100000 in
theorem midRow_closed : midRow.closed = true := by decide +kernel

theorem mid_bounds {a : Nat} (q : midRow.Q a) :
    (0x451060 ≤ a ∧ a < 0x451080) ∨ (0x4510a0 ≤ a ∧ a < 0x4510b0) ∨ a = 0x5510e0 := by
  obtain ⟨p, mem, lo, hi⟩ := q
  simp only [midRow, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp only at lo hi <;> omega

/-! ## Stores by hand -/

theorem midRow_hand : ∀ pc ∈ midRow.byHand, OwnStepKeepsS midRow pc := by
  intro pc mem h s w i u es inv src sel ip _ step a q
  have b := mid_bounds q
  simp only [midRow, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact LibStores.rep_keepsS 0x406704 (by decide) inv src sel ip step a
      (by unfold LibStores.RepClear; omega)
  · exact LibStores.rep_keepsS 0x406709 (by decide) inv src sel ip step a
      (by unfold LibStores.RepClear; omega)
  · exact LibStores.rep_keepsS 0x40670f (by decide) inv src sel ip step a
      (by unfold LibStores.RepClear; omega)
  · -- `mov %eax,0x103098(%rbx)`: the chunk index, below the state byte.
    have rbx : s.regValue .rbx = 0x44e040 :=
      Session.Src.rbx_at h.length (Nat.le_refl _) inv src (PhaseSrc.ctxOf s) (PhaseSrc.here_of sel)
        ⟨⟨0x403111, 0x4032bb, []⟩, by decide, on_live _ ip (by decide) (by decide) List.nil_prefix⟩
    have ipB : s.RIP = 0x403216 := BitVec.eq_of_toNat_eq ip
    have g : WriteCensus.gpr64 s 3 = 0x44e040 := rbx
    refine keep_of_regDispQ WriteCensus.W4011a0P08.write403216 inv sel ipB step ?_ ?_ a q
    · rw [g]; decide
    · intro j hj qj
      rw [g] at qj
      have e1 : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
      have e2 : (0x103098 : BitVec 64).toNat = 0x103098 := rfl
      rw [e1, e2] at qj
      have := mid_bounds qj
      omega

/-! ## Calls -/

set_option maxRecDepth 100000 in
theorem mid_sys : midRow.live.all (fun span => Coverage.syscallRows.all (fun row =>
    !span.has row.1 || decide (row.2 = 1 ∨ row.2 = 3))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mid_crypto : midRow.live.all (fun span => ReleasePC.cryptoCalls.all (fun row =>
    !span.has row.1 || row.1 == 0x401398)) = true := by decide +kernel

/-- The file write is the only syscall within the row (`fileCall` of `WeightsReadyKeys`). -/
theorem mid_fileCall {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    {p : Span} (mem : p ∈ midRow.live) {h} (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    Extra.CallWriteBounds midRow.Q s entry := by
  have yes := List.all_eq_true.mp (List.all_eq_true.mp mid_sys p mem) _
    (PhaseSrc.saved_row mi found carries)
  rw [Bool.or_eq_true] at yes
  rcases yes with off | nr
  · simp only [Bool.not_eq_true'] at off
    exact (PhaseSrc.not_has off on.1 on.2.1).elim
  · change decide ((Engine.syscallNumber entry.context).toNat = 1 ∨
      (Engine.syscallNumber entry.context).toNat = 3) = true at nr
    rcases of_decide_eq_true nr with write | close
    · simp [Extra.CallWriteBounds, AvoidRel.SyscallWriteDisjoint, write]
    · simp [Extra.CallWriteBounds, AvoidRel.SyscallWriteDisjoint, close]

/-- The chunk open at `0x401398` writes `[0x4510c0, 0x4510c0 + r9)` with `r9 ≤ 0x100010`. -/
theorem crypto_401398 {h w im e ret} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (call : CryptoCall im e ret) (pc : e.before.RIP.toNat = 0x401398)
    (a : Nat) (apart : a < 0x4510c0 ∨ 0x5510d0 ≤ a) : ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro out
  obtain ⟨s, d, u, es⟩ := e
  obtain ⟨i, dec, ordinary⟩ := call.run
  dsimp only at dec ordinary pc
  subst dec
  have ev : es = [] := call.events
  subst ev
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have active : Control.selected s := Sub.Kept.cryptoCall_selected call
  have m := inv.endpoint.refined.machine
  have push := CallSetup.call_push m call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have mem := call.call
  dsimp only at mem img out
  have t1 : u.RIP.toNat = 0x30001240 := by
    simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff,
      or_false] at mem
    rw [pc] at mem
    omega
  rw [t1] at img
  simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
  subst img
  have ne : s.RIP ≠ 0x401547 := fun e => by rw [e] at pc; exact absurd pc (by decide)
  have gate : Control.GateInstruction s :=
    (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
      m active (by rw [pc]; decide) (by rw [pc]; decide)
  have R := Sub.Pid1Stack.cryptoOutputRegistersSrc inv src src.machine src.extra.stack
    src.extra.liveFrames src.extra.pid1Frames (fun cut => (src_prefix src cut).extra.pid1Frames)
    active gate ne step _ ret call
  unfold Sub.Pid1Stack.ClaimsJCopy.RegsAt at R
  rw [pc] at R
  obtain ⟨hp, hl⟩ := R _ _ _ _ rfl
  have hl' := hl _ rfl
  dsimp only at hp hl'
  simp only [CryptoImage.output, CryptoBridge.inRange, t1] at out
  simp only [pR .r8 (by decide), pR .r9 (by decide)] at out
  simp at out
  omega

theorem midRow_calls : ∀ p ∈ midRow.live, CallMissesS midRow p := by
  intro p mem
  exact {
    pending := fun _ src call on => by
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      exact mid_fileCall src.machine found (.inl phase) mem on
    blocked := fun _ src _ _ wait found phase on =>
      src.extra.stop.pid1_blocked_write_disjoint found phase
        (mid_fileCall src.machine found (.inr (.inl ⟨wait, phase⟩)) mem on)
    crypto := fun {h w im e ret} inv src call on a q => by
      have ok := List.all_eq_true.mp (List.all_eq_true.mp mid_crypto p mem) _ call.call
      dsimp only at ok
      rw [Bool.or_eq_true] at ok
      have pc : e.before.RIP.toNat = 0x401398 := by
        rcases ok with off | yes
        · simp only [Bool.not_eq_true'] at off
          exact (PhaseSrc.not_has off on.1 on.2.1).elim
        · exact beq_iff_eq.mp yes
      have b := mid_bounds q
      exact crypto_401398 inv src call pc a (by omega) }

theorem midRow_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    midRow.Holds h s :=
  holds_srcS midRow midRow_closed midRow_hand midRow_calls
    (fun p mem => Never.toS (beforeReady_dead p mem)) inv src

/-! ## No site after the marker -/

set_option maxRecDepth 100000 in
theorem mid_sites : (midRow.live ++ midRow.anchors).all (fun p => QuietPid1.sitePCs.all (fun pc =>
    !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi)) || pc == 0x400da8)) = true := by decide +kernel

/-- From a state whose PID-1 context sits at the marker, PID 1's next own step is an anchor step
of `midRow`, so after `midRow`'s last anchor no such state comes before the end state, which is
selected away from the marker. -/
theorem marker_not_again {hist : List Edge} {t : KernelState} {w : Cursor}
    (inv : Invariant installed hist t w) (src : SourceFacts hist t)
    (selT : Control.selected t) (ipT : t.RIP.toNat ≠ 0x400da8)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} (split : hist = h0 ++ e0 :: rest)
    (last : ∀ pre x post j, rest = pre ++ x :: post → x.decision = .run j →
      Control.selected x.before → ¬ midRow.Anchored (h0 ++ e0 :: pre) x)
    {ctx : ThreadContext} (at_ : ctx.RIP.toNat = 0x400da8) :
    ∀ L pre st, rest = pre ++ L → (L = [] → st = t) → (∀ x L', L = x :: L' → x.before = st) →
      Control.scrubContext st = some ctx → False := by
  intro L
  induction L with
  | nil =>
    intro pre st _ isT _ sc
    rw [isT rfl, Control.activeContext selT.1 selT.2] at sc
    have c := Option.some.inj sc
    rw [← c] at at_
    exact ipT at_
  | cons x L' ih =>
    intro pre st eq _ isX sc
    have xs := isX x L' rfl
    subst xs
    have whole : hist = (h0 ++ e0 :: pre) ++ x :: L' := by rw [split, eq]; simp
    obtain ⟨lastX, nextX, stepX⟩ := PhaseSrc.reached_link inv.reached whole
    cases q : parentInstruction x with
    | some pc =>
      obtain ⟨j, dec, selX, ipX⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
        ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.parentInstr_source) q
      rw [Control.activeContext selX.1 selX.2] at sc
      have c := Option.some.inj sc
      rw [← c] at at_
      refine last pre x L' j eq dec selX (.inl ⟨?_, .at 0x400da8 [], List.mem_singleton_self _,
        by show 0x400da8 ≤ x.before.RIP.toNat; exact Nat.le_of_eq at_.symm,
        by show x.before.RIP.toNat ≤ 0x400da8; exact Nat.le_of_eq at_, List.nil_prefix⟩)
      change ReleasePC.reached x.before.RIP.toNat = true
      rw [show x.before.RIP.toNat = 0x400da8 from at_]
      decide +kernel
    | none =>
      obtain ⟨c, invX⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
        ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.inv_at_split) inv whole
      have mi : MachineInv x.before := src.prefixMachine x (by rw [whole]; simp)
      obtain ⟨xb, xd, xa, xe⟩ := x
      have sc' := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invX mi stepX q sc
      exact ih (pre ++ [⟨xb, xd, xa, xe⟩]) xa (by rw [eq]; simp)
        (fun nil => by subst nil; exact (lastX rfl).symm)
        (fun y L'' e => nextX y L'' e) sc'

/-- **The marker behind the not-last exit.** At a selected `0x403221` under the WEIGHTS chain:
PID 1's last step at the marker, no site entry after it, and `midRow`'s bytes kept since. -/
theorem mid_marker {hd : List Edge} {t : KernelState} {wd : Cursor}
    (inv : Invariant installed hd t wd) (src : SourceFacts hd t) (sel : Control.selected t)
    (pc : t.RIP = 0x403221) (ch : chain <+: callSites hd) :
    ∃ pre first tail w0 j, hd = pre ++ first :: tail ∧ Invariant installed pre first.before w0 ∧
      first.decision = .run j ∧ Control.selected first.before ∧ first.before.RIP = 0x400da8 ∧
      Engine.step P first.before (.run j) = .next first.after first.events ∧
      (∀ e ∈ tail, enterSite e.before = none) ∧
      (∀ a, midRow.Q a → Control.gateByte t a = Control.gateByte first.after a) := by
  have n : t.RIP.toNat = 0x403221 := by rw [pc]; rfl
  obtain ⟨h0, e0, w0, rest, i, split, inv0, dec, sel0, anch, _, bytes, stay, last⟩ :=
    midRow_holds inv src (PhaseSrc.ctxOf t) (PhaseSrc.here_of sel)
      ⟨⟨0x403111, 0x403221, chain⟩, by decide, on_live _ n (by decide) (by decide) ch⟩
  obtain ⟨p, pm, on⟩ := anchor_on rfl anch
  simp only [midRow, List.mem_singleton] at pm
  subst pm
  have ip0 : e0.before.RIP = 0x400da8 := pc_of_on on
  refine ⟨h0, e0, rest, w0, i, split, inv0, dec, sel0, ip0, PhaseSrc.anchor_step inv split dec,
    ?_, bytes⟩
  intro e mem
  apply Classical.byContradiction
  intro site
  obtain ⟨selE, sitePC⟩ := QuietPid1.enterSite_some site
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  have reached : ReleasePC.reached e.before.RIP.toNat = true :=
    List.all_eq_true.mp QuietPid1.sitePCs_reached _ sitePC
  obtain ⟨q, qm, lo, hi, _⟩ := stay a e b eq (PhaseSrc.ctxOf e.before) (PhaseSrc.here_of selE) reached
  have ok := List.all_eq_true.mp (List.all_eq_true.mp mid_sites q qm) _ sitePC
  rw [Bool.or_eq_true] at ok
  have atM : e.before.RIP.toNat = 0x400da8 := by
    rcases ok with off | yes
    · simp only [Bool.not_eq_true'] at off
      exact (PhaseSrc.not_has off lo hi).elim
    · exact beq_iff_eq.mp yes
  exact marker_not_again inv src sel (by rw [n]; decide) split last (ctx := PhaseSrc.ctxOf e.before)
    atM (e :: b) a e.before eq (fun h => by cases h) (fun x L' h => by cases h; rfl)
    (Control.activeContext selE.1 selE.2)

end ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc

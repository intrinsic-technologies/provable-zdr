import ProvableZdr.Gate.Proof.Sub.SealSite.SendRowsClosed
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSitesSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.FdScrubSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Census.Rows.F400330
import ProvableZdr.Gate.Census.Rows.F400980P2

/-! # The send rows hold from the source facts

`SendHolds.lean` (`send_holds`, `tail_holds`) with `Row.holds_srcNP` in place of `Row.holds`, so
the rows hold at a state with source facts (`send_holds_src`, `tail_holds_src`):

* Dead spans: `Kept.never_*_src` (`OtherArmsSrc.lean`).
* Calls: as `SendHolds.lean`. The sleep's zero remainder pointer comes from the register rows
  `sleepR10Row`/`sleepRdxRow` run on the engine's own parts (`Row.holds_of_regs`), so the sleep
  span's obligation is a `CallMissesP`.
* The body-wipe stores: the scrub at `0x400edf` from the source facts
  (`scrub_400edfS (phaseR14Slot_src outputSpill)`), with its pointer and end bounds `a_atS`,
  `c_atS`, `cb_atS`.

The copies live under `SendSrc` because `SendHolds.lean` imports `OfInv`-dependent modules. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov
open X86.Syntax (Reg)

namespace Sub.SealSite.SendSrc
open Sub.Kept Sub.Kept.SlotLoops Pid1Entries.Phase

/-! ## The sleep's remainder pointer -/

/-- RDX from the caller's `xor edx,edx` to the sleep wrapper's entry. -/
def sleepRdxRow : Row where
  anchors := [.at 0x400f54]
  live := [.at 0x400f56, .at 0x400330 [0x400f56]]
  regs := [.rdx]

/-- R10 from the wrapper's `mov r10,rdx` to its SYSCALL. -/
def sleepR10Row : Row where
  anchors := [.at 0x400330 [0x400f56]]
  live := [⟨0x400333, 0x400349, [0x400f56]⟩]
  regs := [.r10]

set_option maxRecDepth 100000 in
theorem sleepRdxRow_closed : sleepRdxRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sleepR10Row_closed : sleepR10Row.closed = true := by decide +kernel

theorem xor_400f54 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f54) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = 0 := by
  have holds := (Census.F400980P2.row400f54.step inv.endpoint.refined.machine sel pc step).1
  have wrote : u.regValue .rdx =
      ((s.regValue .rdx).setWidth 32 ^^^ (s.regValue .rdx).setWidth 32).setWidth 64 := holds.writes
  rw [wrote, BitVec.xor_self]
  rfl

theorem mov_400330 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400330) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .r10 = s.regValue .rdx := by
  have holds := (Census.F400330.row400330.step inv.endpoint.refined.machine sel pc step).1
  exact holds.writes

/-- The engine's parts at the earlier edges of a prefix. -/
theorem past_prefix {h h0 : List Edge} {t0 : Edge} {rest : List Edge} (hEq : h = h0 ++ t0 :: rest)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) :
    ∀ {pre x tail}, h0 = pre ++ x :: tail → Parts pre x.before :=
  fun {pre x tail} split => past (pre := pre) (x := x) (tail := tail ++ t0 :: rest) (by rw [hEq, split]; simp)

/-- At the sleep wrapper's entry under the call at `0x400f56`, RDX is zero. -/
theorem rdx_at_wrapper {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x400330) (chain : [0x400f56] <+: callSites h) : s.regValue .rdx = 0 := by
  have holds := Row.holds_of_regs sleepRdxRow sleepRdxRow_closed (by simp [sleepRdxRow]) rfl
    (by simp [sleepRdxRow]) inv parts past
  have on : ∃ p ∈ sleepRdxRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨.at 0x400330 [0x400f56], by simp [sleepRdxRow],
      by show 0x400330 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x400330; omega, chain⟩
  obtain ⟨h0, t0, w0, rest, i0, hEq, inv0, dec0, sel0, anch0, regs, _, _, _⟩ :=
    holds _ (here_capture sel) on
  have ip0 : t0.before.RIP = 0x400f54 := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [sleepRdxRow, List.mem_singleton] at pm
      subst pm
      exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
    · simp [sleepRdxRow] at pm
  have step0 := (after_edge (hEq ▸ inv.reached)).1
  rw [dec0] at step0
  have kept : s.regValue .rdx = t0.after.regValue .rdx := regs .rdx (by simp [sleepRdxRow])
  rw [kept, xor_400f54 inv0 sel0 ip0 step0]

/-- At a context of PID 1 in the sleep wrapper after its `mov r10,rdx`, R10 is zero. -/
theorem r10_at_sleep {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) {ctx : ThreadContext}
    (here : Here s ctx) (on : onSpan h ctx ⟨0x400333, 0x400349, [0x400f56]⟩) :
    ctx.get .r10 = 0 := by
  have holds := Row.holds_of_regs sleepR10Row sleepR10Row_closed (by simp [sleepR10Row]) rfl
    (by simp [sleepR10Row]) inv parts past
  obtain ⟨h0, t0, w0, rest, i0, hEq, inv0, dec0, sel0, anch0, regs, _, _, _⟩ :=
    holds ctx here ⟨_, by simp [sleepR10Row], on⟩
  obtain ⟨ip0, chain0⟩ : t0.before.RIP.toNat = 0x400330 ∧ [0x400f56] <+: callSites h0 := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [sleepR10Row, List.mem_singleton] at pm
      subst pm
      exact rip_of_on pon
    · simp [sleepR10Row] at pm
  have step0 := (after_edge (hEq ▸ inv.reached)).1
  rw [dec0] at step0
  have kept : ctx.get .r10 = t0.after.regValue .r10 := regs .r10 (by simp [sleepR10Row])
  rw [kept, mov_400330 inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0]
  exact rdx_at_wrapper inv0 (past hEq) (past_prefix hEq past) sel0 ip0 chain0

/-! ## The calls of the live spans -/

def sleepSpan : Span := ⟨0x400330, 0x40034b, [0x400f56]⟩
def writeSpan : Span := ⟨0x400160, 0x40016e, [0x400f7d]⟩

theorem sleep_rows : ∀ row ∈ Coverage.syscallRows, sleepSpan.has row.1 = true →
    row = (0x400349, 230) := by decide +kernel

theorem write_rows : ∀ row ∈ Coverage.syscallRows, writeSpan.has row.1 = true → row.2 = 1 := by
  decide +kernel

theorem sleep_disjoint {Q : Nat → Prop} {k : KernelData} {h s w} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    {task entry} (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) sleepSpan) :
    AvoidRel.SyscallWriteDisjoint Q k (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context) := by
  have row := saved_row parts.machine found carries
  have e := sleep_rows _ row (Span.has_iff.mpr ⟨on.1, on.2.1⟩)
  simp only [Prod.mk.injEq] at e
  obtain ⟨ip, nr⟩ := e
  have r10 : (Pid1Prov.savedIssueContext entry).get .r10 = 0 :=
    r10_at_sleep inv parts past (.inr ⟨task, entry, found, carries, rfl⟩)
      ⟨by show 0x400333 ≤ _; omega, by show _ ≤ 0x400349; omega, on.2.2⟩
  unfold AvoidRel.SyscallWriteDisjoint
  rw [nr]
  exact .inr (.inl r10)

theorem write_disjoint {Q : Nat → Prop} {k : KernelData} {s : KernelState} (mi : MachineInv s)
    {task entry} (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) {g : List Edge}
    (on : onSpan g (Pid1Prov.savedIssueContext entry) writeSpan) :
    AvoidRel.SyscallWriteDisjoint Q k (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context) := by
  have row := saved_row mi found carries
  have nr := write_rows _ row (Span.has_iff.mpr ⟨on.1, on.2.1⟩)
  unfold AvoidRel.SyscallWriteDisjoint
  dsimp only at nr
  rw [nr]
  trivial

theorem sleep_calls (r : Row) : CallMissesP r sleepSpan where
  pending := fun inv parts past call on => by
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact sleep_disjoint inv parts past found (Or.inl phase) on
  blocked := fun inv parts past task entry wait found phase on =>
    parts.stop.pid1_blocked_write_disjoint found phase
      (sleep_disjoint inv parts past found (Or.inr (Or.inl ⟨wait, phase⟩)) on)
  crypto := fun _ _ _ call on => (crypto_off (by decide +kernel) call on).elim

theorem write_calls (r : Row) : CallMisses r writeSpan where
  pending := fun _ parts call on => by
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact write_disjoint parts.machine found (Or.inl phase) on
  blocked := fun _ parts task entry wait found phase on =>
    parts.stop.pid1_blocked_write_disjoint found phase
      (write_disjoint parts.machine found (Or.inr (Or.inl ⟨wait, phase⟩)) on)
  crypto := fun _ _ call on => (crypto_off (by decide +kernel) call on).elim

theorem tail_calls (r : Row) : ∀ p ∈ tailLive, CallMissesP r p := by
  intro p mem
  simp only [tailLive, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact (calls_quiet (by decide +kernel) (by decide +kernel)).toP
  · exact sleep_calls r
  · exact (write_calls r).toP

theorem restore_calls (r : Row) : ∀ p ∈ restoreLive, CallMissesP r p := by
  intro p mem
  simp only [restoreLive, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact (calls_quiet (by decide +kernel) (by decide +kernel)).toP

/-! ## The body-wipe stores -/

/-- A `regDisp` store of the write census that ends at or below `0x5510e1` keeps the bytes
from `0x5510e1` on. -/
theorem keep_regDisp {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (below : (WriteCensus.gpr64 s reg).toNat + disp.toNat + wd ≤ 0x5510e1) :
    ∀ a, 0x5510e1 ≤ a → Control.gateByte u a = Control.gateByte s a := by
  intro a lo
  apply (spec inv sel ip step).1 a
  rintro ⟨j, hj, rfl⟩
  have one : (WriteCensus.gpr64 s reg + disp).toNat =
      (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [add_toNat_of_lt (by rw [one]; omega), one] at lo
  omega

variable {b : Nat} {rP rC : Reg}

theorem storeF (F : ScrubS b rP rC) {pc k : Nat} (hk : k < 8) (lo : b + 40 ≤ pc) (hi : pc ≤ b + 67)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1))
    {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = pc)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, 0x5510e1 ≤ a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨c1, c2, _⟩ := c_atS F inv sf sel (by omega) (by omega)
  have bnd := cb_atS F inv sf sel (by omega) (by omega)
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine keep_regDisp spec inv sel (ripOf ip (by have := F.small; omega)) step ?_
  rw [gpr_eq, kk]
  omega

theorem storeA (F : ScrubS b rP rC) {h s w i u es} (inv : Invariant installed h s w)
    (sf : SourceFacts h s) (sel : Control.selected s) (ip : s.RIP.toNat = b + 16)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, 0x5510e1 ≤ a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨_, a2, a3, _⟩ := a_atS F inv sf sel ip
  have kk : (BitVec.ofNat 64 0).toNat = 0 := rfl
  refine keep_regDisp F.w16 inv sel (ripOf ip (by have := F.small; omega)) step ?_
  rw [gpr_eq, kk]
  omega

/-- The body-wipe stores keep the frame, at a state with source facts. -/
theorem wipe_keeps {r : Row} (hb : r.bytes = frameBytes) :
    ∀ pc ∈ bodyWipeStores, OwnStepKeepsSrc r pc := by
  have F := scrub_400edfS (SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill)
  intro pc mem h s w i u es sf inv _ _ sel ip _ step a q
  have lo : 0x5510e1 ≤ a := by
    obtain ⟨p, pm, l, _⟩ := q
    rw [hb] at pm
    simp only [frameBytes, List.mem_singleton] at pm
    subst pm
    exact l
  simp only [bodyWipeStores, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeA F inv sf sel (by omega) step a lo
  · exact storeF F (k := 0) (pc := 0x400edf + 40) (by omega) (by omega) (by omega) F.w40 inv sf sel
      (by omega) step a lo
  · exact storeF F (k := 1) (pc := 0x400edf + 43) (by omega) (by omega) (by omega) F.w43 inv sf sel
      (by omega) step a lo
  · exact storeF F (k := 2) (pc := 0x400edf + 47) (by omega) (by omega) (by omega) F.w47 inv sf sel
      (by omega) step a lo
  · exact storeF F (k := 3) (pc := 0x400edf + 51) (by omega) (by omega) (by omega) F.w51 inv sf sel
      (by omega) step a lo
  · exact storeF F (k := 4) (pc := 0x400edf + 55) (by omega) (by omega) (by omega) F.w55 inv sf sel
      (by omega) step a lo
  · exact storeF F (k := 5) (pc := 0x400edf + 59) (by omega) (by omega) (by omega) F.w59 inv sf sel
      (by omega) step a lo
  · exact storeF F (k := 6) (pc := 0x400edf + 63) (by omega) (by omega) (by omega) F.w63 inv sf sel
      (by omega) step a lo
  · exact storeF F (k := 7) (pc := 0x400edf + 67) (by omega) (by omega) (by omega) F.w67 inv sf sel
      (by omega) step a lo

/-! ## The rows hold -/

theorem send_never : ∀ p ∈ sendRow.dead, NeverSrc p := by
  intro p mem
  simp only [sendRow, otherArmExits, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact never_401327_src
  · exact never_402bd1_src
  · exact never_403221_src
  · exact never_4032c2_src
  · exact never_4030db_src
  · exact never_4030e6_src
  · exact never_40310c_src

theorem send_calls : ∀ p ∈ sendRow.live, CallMissesP sendRow p := by
  intro p mem
  rcases List.mem_append.mp mem with m | m
  · exact restore_calls sendRow p m
  · exact tail_calls sendRow p m

/-- `sendRow` holds at a state with source facts. -/
theorem send_holds_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    sendRow.Holds h s :=
  Row.holds_srcNP sendRow sendRow_closed (wipe_keeps rfl) send_calls send_never inv src

/-- `tailRow` holds at a state with source facts. -/
theorem tail_holds_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    tailRow.Holds h s :=
  Row.holds_srcNP tailRow tailRow_closed (wipe_keeps rfl) (tail_calls tailRow)
    (fun _ m => by simp [tailRow] at m) inv src

end Sub.SealSite.SendSrc
end ProvableZdr.Gate.Proof

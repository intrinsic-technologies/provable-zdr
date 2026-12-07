import ProvableZdr.Gate.Proof.Sub.SealSite.SendRowsClosed
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseSend
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSites
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArms
import ProvableZdr.Gate.Census.Rows.F400330
import ProvableZdr.Gate.Census.Rows.F400980P2

/-! The send rows hold (`KeptHolds sendRow`, `KeptHolds tailRow`), with the premise
`PhaseSaveApart` (the body length bound in R14) as the only premise.

* Dead spans: the jumps of `gate_phase`'s other arms (`Sub.Kept.never_*`).
* Calls: the live spans hold no crypto call, and SYSCALLs only in the two wrappers. The write
  (`0x40016e`, nr 1) has no copy-out. The sleep (`0x400349`, nr 230) saves no remainder: its
  R10 is the wrapper's `mov r10,rdx` (`sleepR10Row`) of the caller's `xor edx,edx` at `0x400f54`
  (`sleepRdxRow`), so `arg4 = 0`.
* The body-wipe stores (`0x400edf` scrub, pointer `rax`, end `rcx`) write below
  `0x4510c0 + r14 ≤ 0x5510d0`, under the frame `[0x5510e1, 0x554722)`: the byte loop by `IA`, the
  unrolled loop by `IC` and `rcx ≤ 0x5510d0` (`rc_ind`, the `lea` bound carried by `rowC`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov
open X86.Syntax (Reg)

namespace Sub.SealSite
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

/-- At the sleep wrapper's entry under the call at `0x400f56`, RDX is zero. -/
theorem rdx_at_wrapper {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x400330) (chain : [0x400f56] <+: callSites h) : s.regValue .rdx = 0 := by
  have holds := Row.holds_regs sleepRdxRow sleepRdxRow_closed (by simp [sleepRdxRow]) rfl
    (by simp [sleepRdxRow]) inv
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
theorem r10_at_sleep {h s w} (inv : Invariant installed h s w) {ctx : ThreadContext}
    (here : Here s ctx) (on : onSpan h ctx ⟨0x400333, 0x400349, [0x400f56]⟩) :
    ctx.get .r10 = 0 := by
  have holds := Row.holds_regs sleepR10Row sleepR10Row_closed (by simp [sleepR10Row]) rfl
    (by simp [sleepR10Row]) inv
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
  exact rdx_at_wrapper inv0 sel0 ip0 chain0

/-! ## The calls of the live spans -/

def sleepSpan : Span := ⟨0x400330, 0x40034b, [0x400f56]⟩
def writeSpan : Span := ⟨0x400160, 0x40016e, [0x400f7d]⟩

theorem sleep_rows : ∀ row ∈ Coverage.syscallRows, sleepSpan.has row.1 = true →
    row = (0x400349, 230) := by decide +kernel

theorem write_rows : ∀ row ∈ Coverage.syscallRows, writeSpan.has row.1 = true → row.2 = 1 := by
  decide +kernel

theorem sleep_disjoint {Q : Nat → Prop} {k : KernelData} {h s w} (inv : Invariant installed h s w)
    (parts : Parts h s) {task entry} (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) sleepSpan) :
    AvoidRel.SyscallWriteDisjoint Q k (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context) := by
  have row := saved_row parts.machine found carries
  have e := sleep_rows _ row (Span.has_iff.mpr ⟨on.1, on.2.1⟩)
  simp only [Prod.mk.injEq] at e
  obtain ⟨ip, nr⟩ := e
  have r10 : (Pid1Prov.savedIssueContext entry).get .r10 = 0 :=
    r10_at_sleep inv (.inr ⟨task, entry, found, carries, rfl⟩)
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

theorem sleep_calls (r : Row) : CallMisses r sleepSpan where
  pending := fun inv parts call on => by
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact sleep_disjoint inv parts found (Or.inl phase) on
  blocked := fun inv parts task entry wait found phase on =>
    parts.stop.pid1_blocked_write_disjoint found phase
      (sleep_disjoint inv parts found (Or.inr (Or.inl ⟨wait, phase⟩)) on)
  crypto := fun _ _ call on => (crypto_off (by decide +kernel) call on).elim

theorem write_calls (r : Row) : CallMisses r writeSpan where
  pending := fun _ parts call on => by
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact write_disjoint parts.machine found (Or.inl phase) on
  blocked := fun _ parts task entry wait found phase on =>
    parts.stop.pid1_blocked_write_disjoint found phase
      (write_disjoint parts.machine found (Or.inr (Or.inl ⟨wait, phase⟩)) on)
  crypto := fun _ _ call on => (crypto_off (by decide +kernel) call on).elim

theorem tail_calls (r : Row) : ∀ p ∈ tailLive, CallMisses r p := by
  intro p mem
  simp only [tailLive, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact calls_quiet (by decide +kernel) (by decide +kernel)
  · exact sleep_calls r
  · exact write_calls r

theorem restore_calls (r : Row) : ∀ p ∈ restoreLive, CallMisses r p := by
  intro p mem
  simp only [restoreLive, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact calls_quiet (by decide +kernel) (by decide +kernel)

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

/-- At the unrolled loop's stores, the end pointer is at most `0x4510c0 + 0x100010`: it is the
`lea` of a bounded R14, carried by `rowC`. -/
theorem rc_ind (F : Scrub b rP rC) : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w →
    Control.selected s → b + 40 ≤ s.RIP.toNat → s.RIP.toNat ≤ b + 67 →
    (s.regValue rC).toNat ≤ 0x5510d0 := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv sel lo hi
    obtain ⟨h0, e0, _, rest, _, hEq, _⟩ :=
      holds_of F.closedC rfl rfl inv _ (here_capture sel) (onC b rP rC lo hi)
    rw [hEq] at len
    simp at len
  | succ n ih =>
    intro h s w len inv sel lo hi
    have on := onC b rP rC (h := h) lo hi
    obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, _, _⟩ :=
      holds_of F.closedC rfl rfl inv _ (here_capture sel) on
    have st := (after_edge (hEq ▸ inv.reached)).1
    rw [dec] at st
    have len0 : h0.length + 1 ≤ n + 1 := by rw [hEq] at len; simp at len; omega
    have eC : s.regValue rC = e0.after.regValue rC := regs rC (by simp [rowC])
    rw [eC]
    rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [rowC, List.mem_cons, List.mem_nil_iff, or_false] at pm
      rcases pm with rfl | rfl
      · -- `lea` at `b+33`
        obtain ⟨ipN, _⟩ := rip_of_on pon
        obtain ⟨_, cL, _⟩ := F.s33.step inv0 sel0 ipN st
        obtain ⟨_, e1, _, _, _, sel1, ip1, inv1, ⟨k1, _, _, _⟩, cap1⟩ :=
          prev_step inv0 sel0 ipN F.p33 F.j31
        have ib := b_at F inv1 sel1 (by omega) (by omega)
        have r0 : e0.before.regValue .r14 = e1.before.regValue .r14 := by
          rw [reg_of_cap cap1 .r14, k1 .r14]
        have bnd := ib.1
        rw [cL, r0]
        bv_omega
      · -- `jne` at `b+78`, back from the last store
        obtain ⟨ipN, _⟩ := rip_of_on pon
        obtain ⟨_, keep, _, _, _⟩ := F.j78.step inv0 sel0 ipN st
        obtain ⟨pre, x, w3, lt, inv3, sel3, ip3, _, tC, _⟩ := loop F inv0 sel0 ipN
        have ic := ih (h := pre) (by omega) inv3 sel3 (by omega) (by omega)
        rw [keep rC, tC]
        exact ic
    · simp [rowC] at pm

theorem storeF (F : Scrub b rP rC) {pc k : Nat} (hk : k < 8) (lo : b + 40 ≤ pc) (hi : pc ≤ b + 67)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP.toNat = pc) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, 0x5510e1 ≤ a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨c1, c2, _⟩ := c_at F inv sel (by omega) (by omega)
  have bnd := rc_ind F _ (Nat.le_refl _) inv sel (by omega) (by omega)
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine keep_regDisp spec inv sel (ripOf ip (by have := F.small; omega)) step ?_
  rw [gpr_eq, kk]
  omega

theorem storeA (F : Scrub b rP rC) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP.toNat = b + 16)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, 0x5510e1 ≤ a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨_, a2, a3, _⟩ := a_at F inv sel ip
  have kk : (BitVec.ofNat 64 0).toNat = 0 := rfl
  refine keep_regDisp F.w16 inv sel (ripOf ip (by have := F.small; omega)) step ?_
  rw [gpr_eq, kk]
  omega

/-- The body-wipe stores keep the frame. -/
theorem wipe_keeps (apart : PhaseSaveApart) {r : Row} (hb : r.bytes = frameBytes) :
    ∀ pc ∈ bodyWipeStores, OwnStepKeeps r pc := by
  have F := scrub_400edf apart
  intro pc mem h s w i u es inv _ _ sel ip _ step a q
  have lo : 0x5510e1 ≤ a := by
    obtain ⟨p, pm, l, _⟩ := q
    rw [hb] at pm
    simp only [frameBytes, List.mem_singleton] at pm
    subst pm
    exact l
  simp only [bodyWipeStores, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeA F inv sel (by omega) step a lo
  · exact storeF F (k := 0) (pc := 0x400edf + 40) (by omega) (by omega) (by omega) F.w40 inv sel
      (by omega) step a lo
  · exact storeF F (k := 1) (pc := 0x400edf + 43) (by omega) (by omega) (by omega) F.w43 inv sel
      (by omega) step a lo
  · exact storeF F (k := 2) (pc := 0x400edf + 47) (by omega) (by omega) (by omega) F.w47 inv sel
      (by omega) step a lo
  · exact storeF F (k := 3) (pc := 0x400edf + 51) (by omega) (by omega) (by omega) F.w51 inv sel
      (by omega) step a lo
  · exact storeF F (k := 4) (pc := 0x400edf + 55) (by omega) (by omega) (by omega) F.w55 inv sel
      (by omega) step a lo
  · exact storeF F (k := 5) (pc := 0x400edf + 59) (by omega) (by omega) (by omega) F.w59 inv sel
      (by omega) step a lo
  · exact storeF F (k := 6) (pc := 0x400edf + 63) (by omega) (by omega) (by omega) F.w63 inv sel
      (by omega) step a lo
  · exact storeF F (k := 7) (pc := 0x400edf + 67) (by omega) (by omega) (by omega) F.w67 inv sel
      (by omega) step a lo

/-! ## The rows hold -/

theorem send_never : ∀ p ∈ sendRow.dead, Never p := by
  intro p mem
  simp only [sendRow, otherArmExits, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact never_401327
  · exact never_402bd1
  · exact never_403221
  · exact never_4032c2
  · exact never_4030db
  · exact never_4030e6
  · exact never_40310c

theorem send_calls : ∀ p ∈ sendRow.live, CallMisses sendRow p := by
  intro p mem
  rcases List.mem_append.mp mem with m | m
  · exact restore_calls sendRow p m
  · exact tail_calls sendRow p m

theorem send_holds (apart : PhaseSaveApart) : KeptHolds sendRow := fun inv =>
  Row.holds sendRow sendRow_closed (wipe_keeps apart rfl) send_calls send_never inv

theorem tail_holds (apart : PhaseSaveApart) : KeptHolds tailRow := fun inv =>
  Row.holds tailRow tailRow_closed (wipe_keeps apart rfl) (tail_calls tailRow)
    (fun _ m => by simp [tailRow] at m) inv

/-- `release_sending` with the send rows and the engine parts discharged. -/
theorem release_sending_apart (apart : PhaseSaveApart)
    (origin : ReplyReturnOrigin) (noFail : ReplyNoFailExit)
    (coverage : CallSetup.GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (table : SelectedTable) (frame : FramePointerAtHeader) (plain : ReplyPlaintext)
    (site : Contracts.Reply.NsmReplySite) (attest : Contracts.Reply.AttestRequestSite)
    (seals : Crypto.AtCall Crypto.sealOp) (blockedRes : BlockedShownByResume)
    {h s w} (inv : Invariant installed h s w) (owner : siteAt h s = .reply)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76) :
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧
      bytesAt s 0x5510e1 f.encode ∧ s.regValue .rdx = BitVec.ofNat 64 f.encode.size :=
  release_sending (send_holds apart) (tail_holds apart) origin noFail coverage machine table frame
    plain site attest seals (fun inv => parts_of_inv inv) blockedRes inv owner sel pc

end Sub.SealSite
end ProvableZdr.Gate.Proof

import ProvableZdr.Gate.Proof.Sub.SealSite.SendHolds
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt

/-! The arguments of the release sleep.

At a saved PID-1 call issued on `sleepSpan` (the wrapper `0x400330` under the call at `0x400f56`),
the call is `clock_nanosleep` (230) at `0x400349`, it returns to `0x40034b`, and its arguments are
`CLOCK_MONOTONIC` (1), `TIMER_ABSTIME` (1), the timespec at `0x44bfb0` and no remainder (0):
`gate_main` passes `edi = 1` (`0x400f4c`), `rsi = r15 = rsp + 0x10` (`0x400f47`, `0x400f51`, RSP is
`0x44bfa0` there) and `edx = 0` (`0x400f54`); the wrapper moves them to `rdi = 1` (`0x400339`),
`rsi = rdi` (`0x400336`), `rdx = rsi` (`0x400333`), `r10 = rdx` (`0x400330`). Each move is a register
row of the kept-since engine, read at the saved issue context. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov
open X86.Syntax (Reg)

namespace Sub.SealSite
open Sub.Kept Pid1Entries.Phase

/-! ## One hop of a register row -/

/-- A register row with one anchor: at a context on its live spans, the register is the one after
PID 1's last step at the anchor. -/
theorem row_hop {r : Row} (closed : r.closed = true) (noBytes : r.bytes = []) (noDead : r.dead = [])
    (noHand : r.byHand = []) (noRet : r.returns = []) {pc : Nat} {chain : List Nat}
    (anchors : r.anchors = [Span.at pc chain]) {reg : Reg} (mem : reg ∈ r.regs)
    {h s w} (inv : Invariant installed h s w) {ctx : ThreadContext} (here : Here s ctx)
    (on : ∃ p ∈ r.live, onSpan h ctx p) :
    ∃ h0 t0 w0 rest i, h = h0 ++ t0 :: rest ∧ Invariant installed h0 t0.before w0 ∧
      Control.selected t0.before ∧ Engine.step P t0.before (.run i) = .next t0.after t0.events ∧
      t0.before.RIP.toNat = pc ∧ chain <+: callSites h0 ∧ ctx.get reg = t0.after.regValue reg := by
  have holds := Row.holds_regs r closed (fun _ m => by rw [noHand] at m; cases m) noBytes
    (fun _ m => by rw [noDead] at m; cases m) inv
  obtain ⟨h0, t0, w0, rest, i0, hEq, inv0, dec0, sel0, anch0, regs, _, _, _⟩ := holds ctx here on
  obtain ⟨ip0, ch0⟩ : t0.before.RIP.toNat = pc ∧ chain <+: callSites h0 := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · rw [anchors, List.mem_singleton] at pm
      subst pm
      exact rip_of_on pon
    · rw [noRet] at pm; cases pm
  have step0 := (after_edge (hEq ▸ inv.reached)).1
  rw [dec0] at step0
  exact ⟨h0, t0, w0, rest, i0, hEq, inv0, sel0, step0, ip0, ch0, regs reg mem⟩

/-! ## The rows -/

/-- RDI from the wrapper's `mov edi,1`. -/
def relRdiRow : Row where
  anchors := [.at 0x400339 [0x400f56]]
  live := [⟨0x40033e, 0x400349, [0x400f56]⟩]
  regs := [.rdi]

/-- RSI from the wrapper's `mov rsi,rdi`. -/
def relRsiRow : Row where
  anchors := [.at 0x400336 [0x400f56]]
  live := [⟨0x400339, 0x400349, [0x400f56]⟩]
  regs := [.rsi]

/-- RDI from the caller's `mov edi,1`. -/
def callerRdiRow : Row where
  anchors := [.at 0x400f4c]
  live := [⟨0x400f51, 0x400f56, []⟩, ⟨0x400330, 0x400336, [0x400f56]⟩]
  regs := [.rdi]

/-- RDX from the wrapper's `mov rdx,rsi`. -/
def relRdxRow : Row where
  anchors := [.at 0x400333 [0x400f56]]
  live := [⟨0x400336, 0x400349, [0x400f56]⟩]
  regs := [.rdx]

/-- RSI from the caller's `mov rsi,r15`. -/
def callerRsiRow : Row where
  anchors := [.at 0x400f51]
  live := [⟨0x400f54, 0x400f56, []⟩, ⟨0x400330, 0x400333, [0x400f56]⟩]
  regs := [.rsi]

/-- R15 from `lea r15,[rsp+0x10]` through the release loop. -/
def r15Row : Row where
  anchors := [.at 0x400f47]
  live := [⟨0x400f4c, 0x400f56, []⟩, ⟨0x400330, 0x40034b, [0x400f56]⟩, ⟨0x400f5b, 0x400f5f, []⟩]
  regs := [.r15]

set_option maxRecDepth 100000 in
theorem relRdiRow_closed : relRdiRow.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem relRsiRow_closed : relRsiRow.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem callerRdiRow_closed : callerRdiRow.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem relRdxRow_closed : relRdxRow.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem callerRsiRow_closed : callerRsiRow.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem r15Row_closed : r15Row.closed = true := by decide +kernel

/-! ## The steps -/

theorem mov_400339 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400339) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = 1 := by
  have holds := (Census.F400330.row400339.step inv.endpoint.refined.machine sel pc step).1
  have wrote : u.regValue .rdi = (0x1 : BitVec 32).setWidth 64 := holds.writes
  rw [wrote]
  rfl

theorem mov_400336 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400336) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rsi = s.regValue .rdi := by
  have holds := (Census.F400330.row400336.step inv.endpoint.refined.machine sel pc step).1
  exact holds.writes

theorem mov_400333 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400333) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rsi := by
  have holds := (Census.F400330.row400333.step inv.endpoint.refined.machine sel pc step).1
  exact holds.writes

theorem mov_400f4c {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f4c) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = 1 := by
  have holds := (Census.F400980P2.row400f4c.step inv.endpoint.refined.machine sel pc step).1
  have wrote : u.regValue .rdi = (0x1 : BitVec 32).setWidth 64 := holds.writes
  rw [wrote]
  rfl

theorem mov_400f51 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f51) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rsi = s.regValue .r15 := by
  have holds := (Census.F400980P2.row400f51.step inv.endpoint.refined.machine sel pc step).1
  exact holds.writes

theorem lea_400f47 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f47) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .r15 = s.regValue .rsp + 0x10 := by
  have holds := (Census.F400980P2.row400f47.step inv.endpoint.refined.machine sel pc step).1
  have wrote := holds.writes
  exact wrote

/-! ## The arguments -/

/-- RSP at the release `lea` is `0x44bfa0`. -/
theorem rsp_400f47 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x400f47) : s.regValue .rsp = 0x44bfa0 := by
  have r := Sub.Pid1Stack.rsp_in_of_selected (parts_of_inv inv).frames.2.1 sel
  rw [pc] at r
  have e : Sub.Pid1Stack.rspIn 0x400f47 = (0x44bfa0, 0x44bfa0) := by decide
  rw [e] at r
  exact BitVec.eq_of_toNat_eq (by simp only at r; show _ = 0x44bfa0; omega)

theorem on_at_chain {h : List Edge} {s : KernelState} {pc : Nat} {chain : List Nat}
    (ip : s.RIP.toNat = pc) (ch : chain <+: callSites h) {lo hi : Nat} (l : lo ≤ pc) (r : pc ≤ hi) :
    onSpan h (ThreadContext.capture s) ⟨lo, hi, chain⟩ :=
  ⟨by show lo ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ hi; omega, ch⟩

/-- R15 at a selected PID 1 at the caller's `mov rsi,r15`. -/
theorem r15_at_400f51 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x400f51) : s.regValue .r15 = 0x44bfb0 := by
  obtain ⟨h0, t0, w0, _, _, _, inv0, sel0, step0, ip0, _, val⟩ :=
    row_hop r15Row_closed rfl rfl rfl rfl rfl (reg := .r15) (by simp [r15Row]) inv (here_capture sel)
      ⟨_, by simp [r15Row], on_at_chain pc List.nil_prefix (lo := 0x400f4c) (hi := 0x400f56)
        (by omega) (by omega)⟩
  change s.regValue .r15 = _ at val
  rw [val, lea_400f47 inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0, rsp_400f47 inv0 sel0 ip0]
  rfl

/-- RSI at the wrapper's `mov rdx,rsi`. -/
theorem rsi_at_400333 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x400333) (ch : [0x400f56] <+: callSites h) : s.regValue .rsi = 0x44bfb0 := by
  obtain ⟨h0, t0, w0, _, _, _, inv0, sel0, step0, ip0, _, val⟩ :=
    row_hop callerRsiRow_closed rfl rfl rfl rfl rfl (reg := .rsi) (by simp [callerRsiRow]) inv
      (here_capture sel)
      ⟨_, by simp [callerRsiRow], on_at_chain pc ch (lo := 0x400330) (hi := 0x400333) (by omega)
        (by omega)⟩
  change s.regValue .rsi = _ at val
  rw [val, mov_400f51 inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0]
  exact r15_at_400f51 inv0 sel0 ip0

/-- RDI at the wrapper's `mov rsi,rdi`. -/
theorem rdi_at_400336 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x400336) (ch : [0x400f56] <+: callSites h) : s.regValue .rdi = 1 := by
  obtain ⟨h0, t0, w0, _, _, _, inv0, sel0, step0, ip0, _, val⟩ :=
    row_hop callerRdiRow_closed rfl rfl rfl rfl rfl (reg := .rdi) (by simp [callerRdiRow]) inv
      (here_capture sel)
      ⟨_, by simp [callerRdiRow], on_at_chain pc ch (lo := 0x400330) (hi := 0x400336) (by omega)
        (by omega)⟩
  change s.regValue .rdi = _ at val
  rw [val, mov_400f4c inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0]

/-- At a PID-1 context in the wrapper at its SYSCALL (under the release call): RDI, RSI, RDX and R10
are `1`, `1`, `0x44bfb0` and `0`. -/
theorem sleep_regs {h s w} (inv : Invariant installed h s w) {ctx : ThreadContext} (here : Here s ctx)
    (ip : ctx.RIP.toNat = 0x400349) (ch : [0x400f56] <+: callSites h) :
    ctx.get .rdi = 1 ∧ ctx.get .rsi = 1 ∧ ctx.get .rdx = 0x44bfb0 ∧ ctx.get .r10 = 0 := by
  have on : ∀ lo, lo ≤ 0x400349 → onSpan h ctx ⟨lo, 0x400349, [0x400f56]⟩ :=
    fun lo l => ⟨by show lo ≤ ctx.RIP.toNat; omega, by show ctx.RIP.toNat ≤ 0x400349; omega, ch⟩
  refine ⟨?_, ?_, ?_, r10_at_sleep inv here (on 0x400333 (by omega))⟩
  · obtain ⟨_, t0, _, _, _, _, inv0, sel0, step0, ip0, _, val⟩ :=
      row_hop relRdiRow_closed rfl rfl rfl rfl rfl (reg := .rdi) (by simp [relRdiRow]) inv here
        ⟨_, by simp [relRdiRow], on 0x40033e (by omega)⟩
    rw [val, mov_400339 inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0]
  · obtain ⟨_, t0, _, _, _, _, inv0, sel0, step0, ip0, ch0, val⟩ :=
      row_hop relRsiRow_closed rfl rfl rfl rfl rfl (reg := .rsi) (by simp [relRsiRow]) inv here
        ⟨_, by simp [relRsiRow], on 0x400339 (by omega)⟩
    rw [val, mov_400336 inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0]
    exact rdi_at_400336 inv0 sel0 ip0 ch0
  · obtain ⟨_, t0, _, _, _, _, inv0, sel0, step0, ip0, ch0, val⟩ :=
      row_hop relRdxRow_closed rfl rfl rfl rfl rfl (reg := .rdx) (by simp [relRdxRow]) inv here
        ⟨_, by simp [relRdxRow], on 0x400336 (by omega)⟩
    rw [val, mov_400333 inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0]
    exact rsi_at_400333 inv0 sel0 ip0 ch0

/-- A saved PID-1 call issued on `sleepSpan`: the release `clock_nanosleep`, its return point and its
arguments. -/
theorem release_issue {h s w} (inv : Invariant installed h s w) {task : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) sleepSpan) :
    entry.returnPoint.rip = 0x40034b ∧ (Engine.syscallNumber entry.context).toNat = 230 ∧
      (Engine.syscallArguments entry.context).arg1 = 1 ∧
      (Engine.syscallArguments entry.context).arg2 = 1 ∧
      (Engine.syscallArguments entry.context).arg3 = 0x44bfb0 ∧
      (Engine.syscallArguments entry.context).arg4 = 0 := by
  have row := saved_row (parts_of_inv inv).machine found carries
  have e := sleep_rows _ row (Span.has_iff.mpr ⟨on.1, on.2.1⟩)
  simp only [Prod.mk.injEq] at e
  obtain ⟨ip, nr⟩ := e
  obtain ⟨r1, r2, r3, r4⟩ := sleep_regs inv (.inr ⟨task, entry, found, carries, rfl⟩) ip on.2.2
  refine ⟨?_, nr, r1, r2, r3, r4⟩
  have sub : entry.returnPoint.rip - 2 = 0x400349 := BitVec.eq_of_toNat_eq ip
  have := congrArg (· + 2) sub
  simp only [BitVec.sub_add_cancel] at this
  exact this

end Sub.SealSite
end ProvableZdr.Gate.Proof

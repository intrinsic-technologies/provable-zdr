import ProvableZdr.Gate.Census.All
import ProvableZdr.Gate.Census.SwitchBounds
import ProvableZdr.Gate.Census.LiveCryptoDF
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Proof.AttestPrologueSwitch
import ProvableZdr.Gate.Proof.AttestPrologue
import ProvableZdr.Gate.Proof.AttestIoctlCompletion
import ProvableZdr.Gate.Proof.AttestCensusGeneric
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # CFG closure of the entire ATTEST site (`0x400d32` to exit markers)

Starting from `enterSite first.before = some .attest` (`0x400d32`), every accepted
non-entering step (`enterSite u = none`) stays inside `AttestRegionInv`:
- `.proOp` (`0x400d39..0x4011b1`): ATTEST prologue into `record_phase` → `gate_phase`;
- `.proSwitch` (`0x4011b4..0x4011c0`): phase switch with `EDX = 1` → `0x4013fd`;
- `.sub`: 1,086-PC ATTEST subgraph (checked over `Census.All.allEntries` by `decide +kernel`);
- `.crypto`: the two P-256 calls (`0x401547 → 0x1019f0`, `0x40191a → 0x101d10`);
- `.pending`: the only two reachable syscalls (`0x4000f6` nr 16, `0x400155` nr 318);
- `.main` / `.startExit` / `.panic`: post-`record_phase` / `gate_main` epilogue / noreturn panic
  paths ending at `0x400d56` (`.document`) or `0x400083` (`.cleanup`).

Main theorem `attest_pending_nr`: at any reached ATTEST-site state where PID 1 has a pending or
blocked syscall `entry`, `Engine.syscallNumber entry.context` is `16` (NSM ioctl) or `318`
(getrandom), and PID 1 is in `.syscall entry` (never `.blocked`). -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge Census

/-! ### Computable region predicates and kernel-checked CFG closure -/

def inSubNat (n : Nat) : Bool :=
  (decide (0x400025 ≤ n) && decide (n ≤ 0x400082)) ||
  (decide (0x4000e0 ≤ n) && decide (n ≤ 0x4000f8)) ||
  (decide (0x400140 ≤ n) && decide (n ≤ 0x400157)) ||
  (decide (0x4013fd ≤ n) && decide (n ≤ 0x401dc0)) ||
  (decide (0x402d20 ≤ n) && decide (n ≤ 0x4030db)) ||
  (decide (0x4057dd ≤ n) && decide (n ≤ 0x4057f5)) ||
  (decide (0x405e09 ≤ n) && decide (n ≤ 0x405e1a)) ||
  (decide (0x405e70 ≤ n) && decide (n ≤ 0x405ffd)) ||
  (decide (0x406010 ≤ n) && decide (n ≤ 0x40629e)) ||
  (decide (0x4062b0 ≤ n) && decide (n ≤ 0x40639c)) ||
  (decide (0x4063b0 ≤ n) && decide (n ≤ 0x406577)) ||
  (decide (0x4066d0 ≤ n) && decide (n ≤ 0x406714)) ||
  (decide (0x4067f0 ≤ n) && decide (n ≤ 0x40681e))

def inPanicNat (n : Nat) : Bool :=
  n == 0x4003f0 || n == 0x4003f1 ||
  n == 0x405e1f || n == 0x405e20 || n == 0x405e23 ||
  n == 0x405e30 || n == 0x405e31 || n == 0x405e34 ||
  n == 0x405e40 || n == 0x405e41 || n == 0x405e44 ||
  n == 0x405e49 || n == 0x405e4a || n == 0x405e4d ||
  n == 0x405e60 || n == 0x405e61 || n == 0x405e64

def inAttestMainNat (n : Nat) : Bool :=
  n == 0x400d4d || n == 0x400d50 ||
  n == 0x4009a6 || n == 0x4009aa || n == 0x4009ab || n == 0x4009ad ||
  n == 0x4009af || n == 0x4009b1 || n == 0x4009b3 || n == 0x4009b4

private def seIsKeep : StackEffect → Bool
  | .keep | .add _ | .setConst _ | .fromR12 => true
  | .retireConst _ | .callPush _ | .retPop => false

private def optCheck (f : BitVec 64 → Bool) : Option (BitVec 64) → Bool
  | none => true
  | some x => f x

private def isRetOpcode (pc : Nat) : Bool :=
  decide (0x400000 ≤ pc ∧ pc < 0x407000) &&
  (Qemu.image.byte (0x23000 + (pc - 0x400000)) == 0xc3)

private def isCryptoCallNat (pc : Nat) : Bool :=
  pc == 0x401547 || pc == 0x40191a

private def checkSubEntry (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1.toNat
  match p.2 with
  | .sys => pc == 0x4000f6 || pc == 0x400155
  | .ord se np =>
    match np with
    | .fall t => seIsKeep se && (inSubNat t.toNat || inPanicNat t.toNat)
    | .branch t fallOpt =>
      seIsKeep se && (inSubNat t.toNat || inPanicNat t.toNat) &&
      optCheck (fun f => inSubNat f.toNat || inPanicNat f.toNat) fallOpt
    | .rep f => seIsKeep se && (inSubNat f.toNat || inPanicNat f.toNat)
    | .callDirect t | .callIndirect t =>
      match se with
      | .callPush len =>
        let cont := (p.1 + BitVec.ofNat 64 len).toNat
        (isCryptoCallNat pc && inSubNat cont && decide (t.toNat < 0x400000 ∨ 0x407000 ≤ t.toNat)) ||
        inPanicNat t.toNat ||
        (inSubNat t.toNat && inSubNat cont)
      | _ => false
    | .switch j =>
      match j with
      | .panicFormat =>
        seIsKeep se &&
        inSubNat (rodataTarget (GateJumpTable.panicFormat.offset + 8 * 0)).toNat &&
        inSubNat (rodataTarget (GateJumpTable.panicFormat.offset + 8 * 1)).toNat &&
        inSubNat (rodataTarget (GateJumpTable.panicFormat.offset + 8 * 2)).toNat &&
        inSubNat (rodataTarget (GateJumpTable.panicFormat.offset + 8 * 3)).toNat
      | _ => false
    | .ret => (se == .retPop) && isRetOpcode pc

private def checkPanicEntry (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .sys => false
  | .ord se np =>
    match np with
    | .fall t => seIsKeep se && inPanicNat t.toNat
    | .callDirect t =>
      match se with
      | .callPush _ => inPanicNat t.toNat || (t.toNat == 0x400083)
      | _ => false
    | _ => false

private def checkMainEntry (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1.toNat
  match p.2 with
  | .sys => false
  | .ord se np =>
    match np with
    | .fall t => seIsKeep se && inAttestMainNat t.toNat
    | .branch t fallOpt =>
      seIsKeep se && (inAttestMainNat t.toNat || t.toNat == 0x400d56) &&
      optCheck (fun f => inAttestMainNat f.toNat || f.toNat == 0x400d56) fallOpt
    | .ret => (se == .retPop) && (pc == 0x4009b4) && isRetOpcode pc
    | _ => false

private def checkProEntry (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1.toNat
  if pc == 0x400d48 || pc == 0x400020 then
    match p.2 with
    | .ord (.callPush 5) (.callDirect _) => true
    | _ => false
  else if pc == 0x400d39 || pc == 0x400d40 || pc == 0x400d45 ||
          pc == 0x400014 || pc == 0x400016 || pc == 0x400019 ||
          pc == 0x4011a0 || pc == 0x4011a1 || pc == 0x4011a3 ||
          pc == 0x4011a5 || pc == 0x4011a7 || pc == 0x4011a9 ||
          pc == 0x4011aa || pc == 0x4011b1 ||
          pc == 0x4011b4 || pc == 0x4011b7 || pc == 0x4011ba || pc == 0x4011c0 then
    match p.2 with
    | .ord se _ => seIsKeep se
    | .sys => false
  else true

private def checkAttestEntry (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1.toNat
  (if inSubNat pc then checkSubEntry p
   else if inPanicNat pc then checkPanicEntry p
   else if inAttestMainNat pc then checkMainEntry p
   else true) && checkProEntry p

set_option maxRecDepth 32768 in
private theorem allEntries_attest_ok : All.allEntries.all checkAttestEntry = true := by
  decide +kernel

private theorem inSub_bounds {n : Nat} (h : inSubNat n = true) : 0x400000 ≤ n ∧ n < 0x407000 := by
  unfold inSubNat at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem inPanic_bounds {n : Nat} (h : inPanicNat n = true) : 0x400000 ≤ n ∧ n < 0x407000 := by
  unfold inPanicNat at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

private theorem inAttestMain_bounds {n : Nat} (h : inAttestMainNat n = true) : 0x400000 ≤ n ∧ n < 0x407000 := by
  unfold inAttestMainNat at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

private theorem inSub_disjoint_panic {n : Nat} (h1 : inSubNat n = true) (h2 : inPanicNat n = true) : False := by
  unfold inSubNat at h1; unfold inPanicNat at h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
  omega

private theorem inSub_disjoint_main {n : Nat} (h1 : inSubNat n = true) (h2 : inAttestMainNat n = true) : False := by
  unfold inSubNat at h1; unfold inAttestMainNat at h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
  omega

private theorem inPanic_disjoint_main {n : Nat} (h1 : inPanicNat n = true) (h2 : inAttestMainNat n = true) : False := by
  unfold inPanicNat at h1; unfold inAttestMainNat at h2
  simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2
  omega

private theorem stackChange_keep_of_seIsKeep {se : StackEffect} {s u : KernelState}
    {i : StepInputs} {es : List Event}
    (hk : seIsKeep se = true) (h : se.Holds s u i es) :
    stackChange ⟨s, .run i, u, es⟩ = .keep := by
  cases se with
  | keep | add _ | setConst _ | fromR12 => exact h.2
  | retireConst _ | callPush _ | retPop => cases hk

private theorem selected_of_runRow {s u : KernelState} (sel : Control.selected s)
    (row : Pid1Phase.RunRow s u) : Control.selected u :=
  ⟨row.current.trans sel.1, row.task ▸ sel.2⟩

private theorem enterSite_some_at_attestStop {s : KernelState} (sel : Control.selected s)
    (stop : s.RIP = 0x400d56 ∨ s.RIP = 0x400083) : enterSite s ≠ none := by
  rcases stop with pc | pc <;>
    simp [enterSite, sel.1, sel.2, pc, ReleasePC.failHeaders]

private theorem priorTransfers_of_coverage (coverage : GateTransferCoverage)
    {h s w} (inv : Invariant installed h s w) : PriorTransfers h := by
  intro pre e post split
  obtain ⟨_, inv0⟩ := inv_step_source inv split
  obtain ⟨st, _⟩ := last_segment (e := e) (split ▸ inv.reached)
  exact coverage inv0 st

private theorem gate_of_in_range {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    ReleasePC.reached s.RIP.toNat = true := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  rcases inv.endpoint.refined.machine.control sel with gate | live
  · exact gate_reached_of_gateInstruction gate
  · exfalso
    obtain ⟨_, _, _, im, _, _, _, c, _, _, r, _, _, hlive⟩ := live
    obtain ⟨_, hsite, _⟩ := c.formBytes (c.cert.covered hlive sel.1)
    have hrip : r.RIP = s.RIP := (c.active hlive sel.1).1.rip
    have hout := LiveCryptoDF.crypto_site_outside_gate im hsite
    rw [hrip] at hout
    omega

private theorem gate_of_live_contradiction {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (out : s.RIP.toNat < 0x400000 ∨ 0x407000 ≤ s.RIP.toNat) :
    Control.LiveCrypto h s := by
  rcases inv.endpoint.refined.machine.control sel with gate | live
  · exfalso
    have ⟨lo, hi⟩ := reached_bounds (gate_reached_of_gateInstruction gate)
    omega
  · exact live

private theorem syscall_nr_of_measured {entry : SyscallEntry} {pc : BitVec 64}
    (measured : Coverage.MeasuredEntry entry)
    (retEq : entry.returnPoint.rip = BitVec.add pc 2)
    (which : pc = 0x4000f6 ∨ pc = 0x400155) :
    (entry.returnPoint.rip = 0x4000f8 ∧ Engine.syscallNumber entry.context = 16) ∨
    (entry.returnPoint.rip = 0x400157 ∧ Engine.syscallNumber entry.context = 318) := by
  obtain ⟨pc', retEq', regs, _, _⟩ := measured
  have sameAdd : BitVec.add pc' 2 = BitVec.add pc 2 := retEq'.symm.trans retEq
  have samePC : pc' = pc := by
    have h1 := congrArg (fun x : BitVec 64 => x - 2) sameAdd
    simpa [BitVec.add_sub_cancel] using h1
  subst samePC
  have hrow := regs.row
  rcases which with rfl | rfl
  · left
    refine ⟨retEq, BitVec.toNat_inj.mp ?_⟩
    have h16 : ∀ nr, ((0x4000f6 : BitVec 64).toNat, nr) ∈ Coverage.syscallRows → nr = 16 := by
      intro nr hm; simp [Coverage.syscallRows] at hm; exact hm
    exact h16 _ hrow
  · right
    refine ⟨retEq, BitVec.toNat_inj.mp ?_⟩
    have h318 : ∀ nr, ((0x400155 : BitVec 64).toNat, nr) ∈ Coverage.syscallRows → nr = 318 := by
      intro nr hm; simp [Coverage.syscallRows] at hm; exact hm
    exact h318 _ hrow

/-! ### `AttestRegion` and `AttestRegionInv` -/

inductive AttestRegion (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop where
  | proOp (solo : Solo pid1 s) (op : AttestOpAt s)
      (stk : ∀ j : Fin 17, s.RIP = attestOpPC j →
        (j.val ≤ 4 → callStack h = base) ∧
        (5 ≤ j.val → j.val ≤ 8 → ∃ f_rec, callStack h = f_rec :: base ∧ f_rec.continuation = 0x400d4d) ∧
        (9 ≤ j.val → ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
          f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400d4d))
  | proSwitch (solo : Solo pid1 s) (sw : AttestSwitchAt s)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400d4d)
  | sub (solo : Solo pid1 s) (pc : inSubNat s.RIP.toNat = true)
      (extra : List CallFrame) (f_rec : CallFrame)
      (stk : callStack h = extra ++ f_rec :: base) (recCont : f_rec.continuation = 0x400d4d)
      (extraOk : ∀ f ∈ extra, inSubNat f.continuation.toNat = true)
  | crypto (solo : Solo pid1 s) (out : s.RIP.toNat < 0x400000 ∨ 0x407000 ≤ s.RIP.toNat)
      (f_crypto : CallFrame) (extra : List CallFrame) (f_rec : CallFrame)
      (stk : callStack h = f_crypto :: extra ++ f_rec :: base)
      (cryptoCont : inSubNat f_crypto.continuation.toNat = true)
      (recCont : f_rec.continuation = 0x400d4d)
      (extraOk : ∀ f ∈ extra, inSubNat f.continuation.toNat = true)
  | pending (task : Task) (entry : SyscallEntry)
      (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
      (retPC : (entry.returnPoint.rip = 0x4000f8 ∧ Engine.syscallNumber entry.context = 16) ∨
               (entry.returnPoint.rip = 0x400157 ∧ Engine.syscallNumber entry.context = 318))
      (extra : List CallFrame) (f_rec : CallFrame)
      (stk : callStack h = extra ++ f_rec :: base) (recCont : f_rec.continuation = 0x400d4d)
      (extraOk : ∀ f ∈ extra, inSubNat f.continuation.toNat = true)
  | main (solo : Solo pid1 s) (pc : inAttestMainNat s.RIP.toNat = true)
  | startExit (solo : Solo pid1 s) (pc : s.RIP = 0x40000f)
  | panic (solo : Solo pid1 s) (pc : inPanicNat s.RIP.toNat = true)

structure AttestRegionInv (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop where
  noChild : outstandingChild h = none
  region : AttestRegion base h s

private theorem opPC_inj : ∀ {j k : Fin 17}, attestOpPC j = attestOpPC k → j = k := by
  decide

private theorem opPC_bounds : ∀ j : Fin 17, 0x400000 ≤ (attestOpPC j).toNat ∧ (attestOpPC j).toNat < 0x407000 := by
  decide

private theorem pro_step_stackChange {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    (s.RIP = 0x400d48 → stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, es⟩, 5⟩) ∧
    (s.RIP = 0x400020 → stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, es⟩, 5⟩) ∧
    (s.RIP ∈ ([0x400d39, 0x400d40, 0x400d45, 0x400014, 0x400016, 0x400019,
               0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa,
               0x4011b1, 0x4011b4, 0x4011b7, 0x4011ba, 0x4011c0] : List (BitVec 64)) →
      stackChange ⟨s, .run i, u, es⟩ = .keep) := by
  obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (gate_of_in_range inv sel lo hi)
  have hchk := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp allEntries_attest_ok (s.RIP, kind) hmem) |>.2
  have hspec := hspecFn inv sel rfl step
  refine ⟨fun h48 => ?_, fun h20 => ?_, fun hkeep => ?_⟩
  · have hc : checkProEntry (s.RIP, kind) = true := hchk
    simp only [checkProEntry, h48, show ((0x400d48 : BitVec 64).toNat == 0x400d48) = true from rfl,
      Bool.true_or, ↓reduceIte] at hc
    cases kind with
    | sys => cases hc
    | ord se np =>
      cases se with
      | callPush len =>
        cases np with
        | callDirect _ =>
          match len with
          | 5 => exact hspec.2.1.2
          | 0 | 1 | 2 | 3 | 4 | _ + 6 => simp at hc
        | _ => simp at hc
      | _ => simp at hc
  · have hc : checkProEntry (s.RIP, kind) = true := hchk
    simp only [checkProEntry, h20, show ((0x400020 : BitVec 64).toNat == 0x400020) = true from rfl,
      Bool.or_true, ↓reduceIte] at hc
    cases kind with
    | sys => cases hc
    | ord se np =>
      cases se with
      | callPush len =>
        cases np with
        | callDirect _ =>
          match len with
          | 5 => exact hspec.2.1.2
          | 0 | 1 | 2 | 3 | 4 | _ + 6 => simp at hc
        | _ => simp at hc
      | _ => simp at hc
  · have hc : checkProEntry (s.RIP, kind) = true := hchk
    have hnot : (s.RIP.toNat == 0x400d48 || s.RIP.toNat == 0x400020) = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkeep
      rcases hkeep with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    have hmem2 : (s.RIP.toNat == 0x400d39 || s.RIP.toNat == 0x400d40 || s.RIP.toNat == 0x400d45 ||
          s.RIP.toNat == 0x400014 || s.RIP.toNat == 0x400016 || s.RIP.toNat == 0x400019 ||
          s.RIP.toNat == 0x4011a0 || s.RIP.toNat == 0x4011a1 || s.RIP.toNat == 0x4011a3 ||
          s.RIP.toNat == 0x4011a5 || s.RIP.toNat == 0x4011a7 || s.RIP.toNat == 0x4011a9 ||
          s.RIP.toNat == 0x4011aa || s.RIP.toNat == 0x4011b1 ||
          s.RIP.toNat == 0x4011b4 || s.RIP.toNat == 0x4011b7 || s.RIP.toNat == 0x4011ba ||
          s.RIP.toNat == 0x4011c0) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkeep
      rcases hkeep with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    dsimp only [checkProEntry] at hc
    rw [hnot, hmem2] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    cases kind with
    | sys => cases hc
    | ord se np => exact stackChange_keep_of_seIsKeep hc hspec.2.1

/-! ### Non-run interleaving step on a `Solo pid1` state -/

private theorem solo_nonrun_view {s d u es} (solo : Solo pid1 s)
    (notRun : ∀ i, d ≠ .run i) (step : Engine.step P s d = .next u es) :
    SameProcessView s u ∧ (Edge.mk s d u es).call = none := by
  obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
  · refine ⟨view, ?_⟩
    cases d with
    | run i => exact (notRun i rfl).elim
    | reply ans =>
      obtain ⟨t, f, ph⟩ := solo.user
      rw [VM.engine_reply_user ans solo.current f ph] at step; cases step
    | resume t ans =>
      obtain ⟨t0, f0, ph0⟩ := solo.user
      have clear : ∀ v, s.external.task? t = some v → ∀ entry wait, v.phase ≠ .blocked entry wait := by
        intro v hv _ _
        obtain rfl := solo.only _ _ hv
        obtain rfl := Option.some.inj (hv.symm.trans f0)
        rw [ph0]; intro h; cases h
      rw [VM.engine_resume_notBlocked t ans clear] at step; cases step
    | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => rfl
  · exact dead.elim

private theorem outstanding_snoc_none (h : List Edge) (e : Edge)
    (hnone : outstandingChild h = none) (neFork : ∀ c, e.call = some c → c.nr ≠ 57) :
    outstandingChild (h ++ [e]) = none := by
  rw [outstandingChild_snoc, hnone, childAfter]
  cases hc : e.call with
  | none => rfl
  | some c =>
    have h57 := neFork c hc
    dsimp only
    split
    · rfl
    · cases hr : c.result with
      | none => simp
      | some n =>
        by_cases h1 : c.nr = 57
        · exact (h57 h1).elim
        · by_cases h2 : c.nr = 61
          · simp [h2]
          · simp [h1, h2]

/-! ### Step preservation for `.pending` -/

private theorem pending_step
    (machine : ReachedMachineInv)
    {base h s w d u es w' task entry extra f_rec}
    (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es)
    (noChild : outstandingChild h = none)
    (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry)
    (retPC : (entry.returnPoint.rip = 0x4000f8 ∧ Engine.syscallNumber entry.context = 16) ∨
             (entry.returnPoint.rip = 0x400157 ∧ Engine.syscallNumber entry.context = 318))
    (stk : callStack h = extra ++ f_rec :: base)
    (recCont : f_rec.continuation = 0x400d4d)
    (extraOk : ∀ f ∈ extra, inSubNat f.continuation.toNat = true) :
    AttestRegionInv base (h ++ [⟨s, d, u, es⟩]) u := by
  let e : Edge := ⟨s, d, u, es⟩
  have dom : ProcessDomain s.external none := noChild ▸ inv.endpoint.refined.lifetime.domain
  have mi := machine inv
  cases d with
  | run i =>
    cases hcur : s.external.current with
    | none => simp [Engine.step, hcur] at step
    | some tid =>
      cases hex : s.external.userExecution? tid with
      | none => simp [Engine.step, hcur, hex] at step
      | some ref =>
        have hfound : s.external.task? tid = some ref.task := Option.get_mem ref.present
        obtain rfl := dom.onlyTask tid ref.task hfound
        have htaskEq : ref.task = task := Option.some.inj (hfound.symm.trans found)
        have hph : ref.task.phase = .syscall entry := (congrArg Task.phase htaskEq).trans phase
        have huser : ref.task.phase.isUser = true := ref.user
        rw [hph] at huser; cases huser
  | resume tid answers =>
    have clear : ∀ v, s.external.task? tid = some v → ∀ en wt, v.phase ≠ .blocked en wt := by
      intro v hv _ _
      obtain rfl := dom.onlyTask tid v hv
      obtain rfl := Option.some.inj (hv.symm.trans found)
      rw [phase]; intro h; cases h
    rw [VM.engine_resume_notBlocked tid answers clear] at step; cases step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step; cases step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, hprocs⟩ := mi.procs
    rw [reapExternal_rejected hprocs.parents mi.pid1.pid1Process] at step; cases step
  | network id ev =>
    have hstkU : callStack (h ++ [e]) = extra ++ f_rec :: base := by
      rw [callStack_snoc, stackChange_of_nonrun (fun _ eq => by cases eq)]; exact stk
    have hnoChildU : outstandingChild (h ++ [e]) = none :=
      (outstanding_snoc_noCall h e rfl).trans noChild
    have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    have htasks : u.external.task? pid1 = s.external.task? pid1 := by
      simpa [EngineProjection.engineSocketView, EngineProjection.withoutNetworkObjects, KernelData.task?] using
        congrArg (fun k : KernelState => k.external.task? pid1) view
    exact ⟨hnoChildU, .pending task entry (htasks.trans found) phase retPC extra f_rec hstkU recCont extraOk⟩
  | schedule tid =>
    have hstkU : callStack (h ++ [e]) = extra ++ f_rec :: base := by
      rw [callStack_snoc, stackChange_of_nonrun (fun _ eq => by cases eq)]; exact stk
    have hnoChildU : outstandingChild (h ++ [e]) = none :=
      (outstanding_snoc_noCall h e rfl).trans noChild
    cases href : s.external.taskAt? tid with
    | none => simp [Engine.step, Engine.schedule, href] at step
    | some ref =>
      have hfound : s.external.task? tid = some ref.task := Option.get_mem ref.present
      obtain rfl := dom.onlyTask tid ref.task hfound
      have htaskEq : ref.task = task := Option.some.inj (hfound.symm.trans found)
      by_cases hcur : s.external.current = some pid1
      · obtain ⟨rfl, _⟩ := schedule_current_silent hcur step
        exact ⟨hnoChildU, .pending task entry found phase retPC extra f_rec hstkU recCont extraOk⟩
      · have hne : (s.external.current == some pid1) = false := beq_eq_false_iff_ne.mpr hcur
        have hph : ref.task.phase = .syscall entry := htaskEq ▸ phase
        simp [Engine.step, Engine.schedule, href, hne, hph, Id.run] at step
        split at step <;> cases step
  | reply answers =>
    cases hcur : s.external.current with
    | none =>
      obtain ⟨_, hprocs⟩ := mi.procs
      simp [Engine.step, hcur, hprocs.noNotification] at step
    | some tid =>
      cases hpend : s.external.pendingSyscall? tid with
      | none =>
        cases ht : s.external.task? tid with
        | none => simp [Engine.step, hcur, hpend, ht] at step
        | some t' =>
          obtain rfl := dom.onlyTask tid t' ht
          have htEq : t' = task := Option.some.inj (ht.symm.trans found)
          simp [Engine.step, hcur, hpend, ht, htEq, phase] at step
      | some p =>
        have hfound : s.external.task? tid = some p.task := Option.get_mem p.present
        obtain rfl := dom.onlyTask tid p.task hfound
        have hpTask : p.task = task := Option.some.inj (hfound.symm.trans found)
        have hpEntry : p.entry = entry := by
          have hp := (Contracts.Attempt.ref_task p).2.1
          rw [hpTask, phase] at hp
          exact (Task.Phase.syscall.inj hp).symm
        have hstkU : callStack (h ++ [e]) = extra ++ f_rec :: base := by
          rw [callStack_snoc, stackChange_of_nonrun (fun _ eq => by cases eq)]; exact stk
        have hnoChildU : outstandingChild (h ++ [e]) = none := by
          apply outstanding_snoc_none h e noChild
          intro c hc
          obtain ⟨p', hp', hnr, hargs, hres⟩ := Contracts.Attempt.call_reply (e := e) rfl hc
          clear hargs hres
          have htid : c.tid = pid1 := by
            have := call_actor hc
            simp [actor, hcur] at this
            exact this.symm
          revert p' hp' hnr
          rw [htid]
          intro p' hp' hnr
          obtain rfl := Option.some.inj (hp'.symm.trans hpend)
          rw [hpEntry] at hnr
          rcases retPC with ⟨_, h16⟩ | ⟨_, h318⟩
          · rw [hnr, h16]; decide
          · rw [hnr, h318]; decide
        rcases retPC with ⟨_, h16⟩ | ⟨hret, h318⟩
        · obtain ⟨selU, ripU⟩ := attest_ioctl_reply_selected inv mi p hpend (hpEntry ▸ h16) step
          exact ⟨hnoChildU, .sub (solo_of_selected invU selU hnoChildU)
            (by rw [ripU]; decide) extra f_rec hstkU recCont extraOk⟩
        · obtain ⟨selU, ripU, _⟩ := attest_draw_resume inv p hpend (hpEntry ▸ h318) step
          rw [hpEntry, hret] at ripU
          exact ⟨hnoChildU, .sub (solo_of_selected invU selU hnoChildU)
            (by rw [ripU]; decide) extra f_rec hstkU recCont extraOk⟩

/-! ### Step preservation for `d = .run i` on `Solo pid1` states -/

set_option maxHeartbeats 4000000 in
private theorem attestRegion_step_run
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {base h s w i u es w'}
    (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (notStop : enterSite u = none)
    (noChild : outstandingChild h = none)
    (reg : AttestRegion base h s) :
    AttestRegionInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have noChildU : outstandingChild (h ++ [e]) = none :=
    (outstanding_snoc_noCall h e rfl).trans noChild
  have m := inv.endpoint.refined.machine
  cases reg with
  | pending task entry found phase retPC extra f_rec stk recCont extraOk =>
    exact pending_step machine inv invU step noChild found phase retPC stk recCont extraOk
  | proOp solo op stk =>
    have sel := selected_of_solo solo
    obtain ⟨j, hge1, hpc, hrdi, hed⟩ := op
    have hbounds := opPC_bounds j
    have hlo : 0x400000 ≤ s.RIP.toNat := hpc ▸ hbounds.1
    have hhi : s.RIP.toNat < 0x407000 := hpc ▸ hbounds.2
    have hsc := pro_step_stackChange inv sel step hlo hhi
    by_cases h16 : s.RIP = 0x4011b1
    · have hj16 : j = ⟨16, by decide⟩ := opPC_inj (hpc.symm.trans h16)
      subst hj16
      obtain ⟨_, _, h9⟩ := stk ⟨16, by decide⟩ hpc
      obtain ⟨f_phase, f_rec, hstk, hphCont, hrecCont⟩ := h9 (by decide)
      obtain ⟨tables, swU⟩ := attest_pro_mov_step m sel h16 (hed (by decide)) step
      have selU := selected_of_tables sel tables
      have hkeep : stackChange e = .keep := hsc.2.2 (by rw [h16]; decide)
      have hstkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
        rw [callStack_snoc, hkeep]; exact hstk
      exact ⟨noChildU, .proSwitch (solo_of_selected invU selU noChildU) swU
        f_phase f_rec hstkU hphCont hrecCont⟩
    · obtain ⟨tables, opU, hnext⟩ := attest_pro_op_step m sel ⟨j, hge1, hpc, hrdi, hed⟩ h16 step
      have selU := selected_of_tables sel tables
      have hstkU : ∀ k : Fin 17, u.RIP = attestOpPC k →
          (k.val ≤ 4 → callStack (h ++ [e]) = base) ∧
          (5 ≤ k.val → k.val ≤ 8 → ∃ f_rec, callStack (h ++ [e]) = f_rec :: base ∧ f_rec.continuation = 0x400d4d) ∧
          (9 ≤ k.val → ∃ f_phase f_rec, callStack (h ++ [e]) = f_phase :: f_rec :: base ∧
            f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400d4d) := by
        intro k hk
        obtain ⟨h1, h2, h3⟩ := stk j hpc
        have hjne16 : j.val ≠ 16 := fun eq => h16 (hpc.trans (by
          have : j = ⟨16, by decide⟩ := Fin.ext eq; rw [this]; rfl))
        have huNext : u.RIP = attestOpPC (j.val + 1) := hnext j hpc
        have hkNext : k = ⟨j.val + 1, by omega⟩ := opPC_inj (hk.symm.trans huNext)
        have hkv : k.val = j.val + 1 := congrArg Fin.val hkNext
        by_cases hj4 : j.val = 4
        · have hpc48 : s.RIP = 0x400d48 := hpc.trans (by
            have : j = ⟨4, by decide⟩ := Fin.ext hj4; rw [this]; rfl)
          have hpush : stackChange e = .push ⟨e, 5⟩ := hsc.1 hpc48
          have hbase : callStack h = base := h1 (by omega)
          have hcsU : callStack (h ++ [e]) = ⟨e, 5⟩ :: base := by
            rw [callStack_snoc, hpush, hbase]; rfl
          have hcont : (⟨e, 5⟩ : CallFrame).continuation = 0x400d4d := by
            unfold CallFrame.continuation; dsimp only [e]; rw [hpc48]; decide
          refine ⟨fun h => by omega, fun _ _ => ⟨⟨e, 5⟩, hcsU, hcont⟩, fun h => by omega⟩
        · by_cases hj8 : j.val = 8
          · have hpc20 : s.RIP = 0x400020 := hpc.trans (by
              have : j = ⟨8, by decide⟩ := Fin.ext hj8; rw [this]; rfl)
            have hpush : stackChange e = .push ⟨e, 5⟩ := hsc.2.1 hpc20
            obtain ⟨f_rec, hcsH, hrecCont⟩ := h2 (by omega) (by omega)
            have hcsU : callStack (h ++ [e]) = ⟨e, 5⟩ :: f_rec :: base := by
              rw [callStack_snoc, hpush, hcsH]; rfl
            have hcont : (⟨e, 5⟩ : CallFrame).continuation = 0x400025 := by
              unfold CallFrame.continuation; dsimp only [e]; rw [hpc20]; decide
            refine ⟨fun h => by omega, fun _ h => by omega, fun _ => ⟨⟨e, 5⟩, f_rec, hcsU, hcont, hrecCont⟩⟩
          · have hmemKeepAll : ∀ idx : Fin 17, 1 ≤ idx.val → idx.val ≠ 4 → idx.val ≠ 8 → idx.val ≠ 16 →
                attestOpPC idx ∈ ([0x400d39, 0x400d40, 0x400d45, 0x400014, 0x400016, 0x400019,
                0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa,
                0x4011b1, 0x4011b4, 0x4011b7, 0x4011ba, 0x4011c0] : List (BitVec 64)) := by decide
            have hmemKeep := hpc ▸ hmemKeepAll j hge1 hj4 hj8 hjne16
            have hkeep : stackChange e = .keep := hsc.2.2 hmemKeep
            have hcsU : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, hkeep]; rfl
            rw [hcsU]
            refine ⟨fun hk4 => h1 (by omega), fun hk5 hk8 => h2 (by omega) (by omega), fun hk9 => h3 (by omega)⟩
      exact ⟨noChildU, .proOp (solo_of_selected invU selU noChildU) opU hstkU⟩
  | proSwitch solo sw f_phase f_rec stk phCont recCont =>
    have sel := selected_of_solo solo
    have hpcMem : s.RIP ∈ ([0x4011b4, 0x4011b7, 0x4011ba, 0x4011c0] : List (BitVec 64)) := by
      rcases sw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
    have hlo : 0x400000 ≤ s.RIP.toNat := by
      rcases sw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
    have hhi : s.RIP.toNat < 0x407000 := by
      rcases sw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
    have hkeep : stackChange e = .keep :=
      (pro_step_stackChange inv sel step hlo hhi).2.2 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpcMem ⊢
        rcases hpcMem with h|h|h|h <;> rw [h] <;> decide)
    have hstkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
      rw [callStack_snoc, hkeep]; exact stk
    obtain ⟨tables, next⟩ := attest_pro_switch_step inv sel sw step
    have selU := selected_of_tables sel tables
    rcases next with swU | h3fd
    · exact ⟨noChildU, .proSwitch (solo_of_selected invU selU noChildU) swU f_phase f_rec hstkU phCont recCont⟩
    · refine ⟨noChildU, .sub (solo_of_selected invU selU noChildU) (by rw [h3fd]; decide)
        [f_phase] f_rec hstkU recCont ?_⟩
      intro f hf
      cases List.mem_singleton.mp hf
      rw [phCont]; decide
  | startExit solo pc =>
    have sel := selected_of_solo solo
    obtain ⟨selU, _, _, dest⟩ :=
      reqEnd_jump_step (pc := 0x40000f) (f := .jmp32 0x0000006f) (by simp [reqEndJumps]) m sel pc step
    rcases dest with eqT | ⟨hc, _⟩
    · exact (enterSite_some_at_attestStop selU (.inr eqT) notStop).elim
    · cases hc
  | panic solo pc =>
    have sel := selected_of_solo solo
    have ⟨hlo, hhi⟩ := inPanic_bounds pc
    obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (gate_of_in_range inv sel hlo hhi)
    have hchkAll := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp allEntries_attest_ok (s.RIP, kind) hmem) |>.1
    have hnotSub : inSubNat s.RIP.toNat = false := by
      cases hs : inSubNat s.RIP.toNat with
      | false => rfl
      | true => exact (inSub_disjoint_panic hs pc).elim
    simp only [hnotSub, pc, Bool.false_eq_true, ↓reduceIte] at hchkAll
    have hspec := hspecFn inv sel rfl step
    cases kind with
    | sys => cases hchkAll
    | ord se np =>
      have selU := selected_of_runRow sel hspec.1
      cases np with
      | fall t =>
        obtain ⟨_, ht⟩ := (Bool.and_eq_true _ _).mp hchkAll
        exact ⟨noChildU, .panic (solo_of_selected invU selU noChildU) (hspec.2.2.1 ▸ ht)⟩
      | callDirect t =>
        cases se with
        | callPush _ =>
          rcases (Bool.or_eq_true _ _).mp hchkAll with hp | h83
          · exact ⟨noChildU, .panic (solo_of_selected invU selU noChildU) (hspec.2.2.1 ▸ hp)⟩
          · have h83' : u.RIP = 0x400083 := hspec.2.2.1.trans (BitVec.toNat_inj.mp (beq_iff_eq.mp h83))
            exact (enterSite_some_at_attestStop selU (.inr h83') notStop).elim
        | _ => cases hchkAll
      | branch _ _ | callIndirect _ | rep _ | switch _ | ret => cases hchkAll
  | main solo pc =>
    have sel := selected_of_solo solo
    have ⟨hlo, hhi⟩ := inAttestMain_bounds pc
    obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (gate_of_in_range inv sel hlo hhi)
    have hchkAll := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp allEntries_attest_ok (s.RIP, kind) hmem) |>.1
    have hnotSub : inSubNat s.RIP.toNat = false := by
      cases hs : inSubNat s.RIP.toNat with
      | false => rfl
      | true => exact (inSub_disjoint_main hs pc).elim
    have hnotPanic : inPanicNat s.RIP.toNat = false := by
      cases hp : inPanicNat s.RIP.toNat with
      | false => rfl
      | true => exact (inPanic_disjoint_main hp pc).elim
    simp only [hnotSub, hnotPanic, pc, Bool.false_eq_true, ↓reduceIte] at hchkAll
    have hspec := hspecFn inv sel rfl step
    cases kind with
    | sys => cases hchkAll
    | ord se np =>
      have selU := selected_of_runRow sel hspec.1
      cases np with
      | fall t =>
        obtain ⟨_, ht⟩ := (Bool.and_eq_true _ _).mp hchkAll
        exact ⟨noChildU, .main (solo_of_selected invU selU noChildU) (hspec.2.2.1 ▸ ht)⟩
      | branch t fallOpt =>
        obtain ⟨h1', h2⟩ := (Bool.and_eq_true _ _).mp hchkAll
        obtain ⟨_, h1⟩ := (Bool.and_eq_true _ _).mp h1'
        rcases hspec.2.2.2.2.2.2 with ht | ⟨f, hfOpt, hf, _⟩
        · rcases (Bool.or_eq_true _ _).mp h1 with hm | h56
          · exact ⟨noChildU, .main (solo_of_selected invU selU noChildU) (ht ▸ hm)⟩
          · have h56' : u.RIP = 0x400d56 := ht.trans (BitVec.toNat_inj.mp (beq_iff_eq.mp h56))
            exact (enterSite_some_at_attestStop selU (.inl h56') notStop).elim
        · rw [hfOpt] at h2
          rcases (Bool.or_eq_true _ _).mp h2 with hm | h56
          · exact ⟨noChildU, .main (solo_of_selected invU selU noChildU) (hf ▸ hm)⟩
          · have h56' : u.RIP = 0x400d56 := hf.trans (BitVec.toNat_inj.mp (beq_iff_eq.mp h56))
            exact (enterSite_some_at_attestStop selU (.inl h56') notStop).elim
      | ret =>
        cases se with
        | retPop =>
          simp only [checkMainEntry, isRetOpcode, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchkAll
          have h9b4 : s.RIP = 0x4009b4 := BitVec.toNat_inj.mp hchkAll.1.2
          obtain ⟨fTop, tail', head', top'⟩ := retAligned inv sel hchkAll.2.1.1 hchkAll.2.1.2 hchkAll.2.2
          have saved := liveFrames inv fTop (head' ▸ List.mem_cons_self)
          have hcont := gate_main_ret_frame onlyStart replyFrame resumeFrame liveFrames retAligned
            machine inv sel h9b4 head'
          have hrip : u.RIP = 0x40000f := hspec.2.2.2.trans ((saved.stackTop_eq sel top').trans hcont)
          exact ⟨noChildU, .startExit (solo_of_selected invU selU noChildU) hrip⟩
        | _ => cases hchkAll
      | callDirect _ | callIndirect _ | rep _ | switch _ => cases hchkAll
  | crypto solo out f_crypto extra f_rec stk cryptoCont recCont extraOk =>
    have sel := selected_of_solo solo
    have hlive := gate_of_live_contradiction inv sel out
    obtain ⟨_, _, selU, hnext⟩ := LiveCryptoDF.liveCrypto_step_stack inv hlive sel step
    rcases hnext with ⟨_, houtU, hkeep⟩ |
        ⟨pre, ec, suffix, im, ret, _, _, hcsH, hcont, _, huRip, _, _, _, _, hpop⟩
    · have hstkU : callStack (h ++ [e]) = f_crypto :: extra ++ f_rec :: base := by
        rw [callStack_snoc, hkeep]; exact stk
      exact ⟨noChildU, .crypto (solo_of_selected invU selU noChildU) houtU f_crypto extra f_rec hstkU cryptoCont recCont extraOk⟩
    · have hfEq : f_crypto = ⟨ec, 5⟩ := (List.cons.inj (stk.symm.trans hcsH)).1
      have hripU : u.RIP = f_crypto.continuation := by rw [hfEq]; exact huRip.trans hcont.symm
      have hstkU : callStack (h ++ [e]) = extra ++ f_rec :: base := by
        rw [callStack_snoc, hpop]; simp [adjustStack, stk]
      exact ⟨noChildU, .sub (solo_of_selected invU selU noChildU) (hripU ▸ cryptoCont) extra f_rec hstkU recCont extraOk⟩
  | sub solo pc extra f_rec stk recCont extraOk =>
    have sel := selected_of_solo solo
    have ⟨hlo, hhi⟩ := inSub_bounds pc
    obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (gate_of_in_range inv sel hlo hhi)
    have hchk := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp allEntries_attest_ok (s.RIP, kind) hmem) |>.1
    simp only [pc, ↓reduceIte] at hchk
    have hspec := hspecFn inv sel rfl step
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, issued, _, _⟩ := hspec
      have hwhich : s.RIP = 0x4000f6 ∨ s.RIP = 0x400155 := by
        rcases (Bool.or_eq_true _ _).mp hchk with h1 | h2
        · exact .inl (BitVec.toNat_inj.mp (beq_iff_eq.mp h1))
        · exact .inr (BitVec.toNat_inj.mp (beq_iff_eq.mp h2))
      have measured : Coverage.MeasuredEntry entry := (machine invU).pid1Ctx.pending found phase
      have hretPC := syscall_nr_of_measured measured issued.ret hwhich
      have hkeep : stackChange e = .keep :=
        stackChange_of_keepPC (e := e) (by
          dsimp only [e]
          rcases hwhich with h | h <;> rw [h] <;> decide +kernel)
      have hstkU : callStack (h ++ [e]) = extra ++ f_rec :: base := by
        rw [callStack_snoc, hkeep]; exact stk
      exact ⟨noChildU, .pending task entry found phase hretPC extra f_rec hstkU recCont extraOk⟩
    | ord se np =>
      have selU := selected_of_runRow sel hspec.1
      have hse := hspec.2.1
      have hnp := hspec.2.2
      have goKeep : ∀ (t : BitVec 64), seIsKeep se = true →
          (inSubNat t.toNat || inPanicNat t.toNat) = true → u.RIP = t →
          AttestRegionInv base (h ++ [e]) u := by
        intro t hk htarget hrip
        rcases (Bool.or_eq_true _ _).mp htarget with hs | hp
        · have stkU : callStack (h ++ [e]) = extra ++ f_rec :: base := by
            rw [callStack_snoc, stackChange_keep_of_seIsKeep hk hse]; exact stk
          exact ⟨noChildU, .sub (solo_of_selected invU selU noChildU) (hrip ▸ hs) extra f_rec stkU recCont extraOk⟩
        · exact ⟨noChildU, .panic (solo_of_selected invU selU noChildU) (hrip ▸ hp)⟩
      have goCall : ∀ (len : Nat) (t : BitVec 64), se = .callPush len →
          ((isCryptoCallNat s.RIP.toNat && inSubNat (BitVec.add s.RIP (BitVec.ofNat 64 len)).toNat &&
              decide (t.toNat < 0x400000 ∨ 0x407000 ≤ t.toNat)) ||
            inPanicNat t.toNat ||
            (inSubNat t.toNat && inSubNat (BitVec.add s.RIP (BitVec.ofNat 64 len)).toNat)) = true →
          u.RIP = t → AttestRegionInv base (h ++ [e]) u := by
        intro len t hseEq htarget hrip
        subst hseEq
        let fNew : CallFrame := ⟨e, len⟩
        have hcontEq : fNew.continuation = BitVec.add s.RIP (BitVec.ofNat 64 len) := rfl
        have stkU : callStack (h ++ [e]) = fNew :: extra ++ f_rec :: base := by
          rw [callStack_snoc, hse.2]; simp [adjustStack, stk, fNew, e]
        rcases (Bool.or_eq_true _ _).mp htarget with hleft | hboth
        · rcases (Bool.or_eq_true _ _).mp hleft with hcr | hp
          · obtain ⟨hcr1, hout⟩ := (Bool.and_eq_true _ _).mp hcr
            obtain ⟨_, hcontSub⟩ := (Bool.and_eq_true _ _).mp hcr1
            exact ⟨noChildU, .crypto (solo_of_selected invU selU noChildU)
              (hrip ▸ of_decide_eq_true hout) fNew extra f_rec stkU (hcontEq ▸ hcontSub) recCont extraOk⟩
          · exact ⟨noChildU, .panic (solo_of_selected invU selU noChildU) (hrip ▸ hp)⟩
        · obtain ⟨hs, hcontSub⟩ := (Bool.and_eq_true _ _).mp hboth
          refine ⟨noChildU, .sub (solo_of_selected invU selU noChildU) (hrip ▸ hs) (fNew :: extra) f_rec stkU recCont ?_⟩
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hold
          · exact hcontEq ▸ hcontSub
          · exact extraOk f hold
      cases np with
      | fall t =>
        obtain ⟨hk, ht⟩ := (Bool.and_eq_true _ _).mp hchk
        exact goKeep t hk ht hnp.1
      | branch t fallOpt =>
        obtain ⟨h1', h2⟩ := (Bool.and_eq_true _ _).mp hchk
        obtain ⟨hk, h1⟩ := (Bool.and_eq_true _ _).mp h1'
        rcases hnp.2.2.2.2 with ht | ⟨f, hfOpt, hf, _⟩
        · exact goKeep t hk h1 ht
        · rw [hfOpt] at h2; exact goKeep f hk h2 hf
      | rep f =>
        obtain ⟨hk, hfChk⟩ := (Bool.and_eq_true _ _).mp hchk
        rcases hnp.2.2.2 with hsame | hf
        · have stkU : callStack (h ++ [e]) = extra ++ f_rec :: base := by
            rw [callStack_snoc, stackChange_keep_of_seIsKeep hk hse]; exact stk
          exact ⟨noChildU, .sub (solo_of_selected invU selU noChildU) (hsame ▸ pc) extra f_rec stkU recCont extraOk⟩
        · exact goKeep f hk hfChk hf
      | callDirect t =>
        cases se with
        | callPush len => exact goCall len t rfl hchk hnp.1
        | _ => cases hchk
      | callIndirect t =>
        cases se with
        | callPush len => exact goCall len t rfl hchk hnp.1
        | _ => cases hchk
      | switch j =>
        cases j with
        | panicFormat =>
          obtain ⟨h012, h3⟩ := (Bool.and_eq_true _ _).mp hchk
          obtain ⟨h01, h2⟩ := (Bool.and_eq_true _ _).mp h012
          obtain ⟨h0', h1⟩ := (Bool.and_eq_true _ _).mp h01
          obtain ⟨hk, h0⟩ := (Bool.and_eq_true _ _).mp h0'
          have hidx : (GateJumpTable.panicFormat.index s).toNat < 4 :=
            Census.switch_bound_of_prior visibleKept machine
              (priorTransfers_of_coverage coverage inv) inv sel .panicFormat hnp.1
          have hrip : u.RIP = rodataTarget (GateJumpTable.panicFormat.offset + 8 * (GateJumpTable.panicFormat.index s).toNat) :=
            (hnp.2 hidx).1
          have hInSub : inSubNat u.RIP.toNat = true := by
            rw [hrip]
            match h : (GateJumpTable.panicFormat.index s).toNat, hidx with
            | 0, _ => exact h0
            | 1, _ => exact h1
            | 2, _ => exact h2
            | 3, _ => exact h3
          have stkU : callStack (h ++ [e]) = extra ++ f_rec :: base := by
            rw [callStack_snoc, stackChange_keep_of_seIsKeep hk hse]; exact stk
          exact ⟨noChildU, .sub (solo_of_selected invU selU noChildU) hInSub extra f_rec stkU recCont extraOk⟩
        | mainOp | mainTag | mainPhase | phase => cases hchk
      | ret =>
        cases se with
        | retPop =>
          simp only [checkSubEntry, isRetOpcode, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
          obtain ⟨fTop, tail', head', top'⟩ := retAligned inv sel hlo hhi hchk.2.2
          cases extra with
          | nil =>
            simp only [List.nil_append] at stk
            obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
            have saved := liveFrames inv f_rec (stk ▸ List.mem_cons_self)
            have hrip : u.RIP = 0x400d4d := hnp.2.trans ((saved.stackTop_eq sel top').trans recCont)
            exact ⟨noChildU, .main (solo_of_selected invU selU noChildU) (by rw [hrip]; decide)⟩
          | cons f0 extra' =>
            simp only [List.cons_append] at stk
            obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
            have saved := liveFrames inv f0 (stk ▸ List.mem_cons_self)
            have hrip : u.RIP = f0.continuation := hnp.2.trans (saved.stackTop_eq sel top')
            have hstkU : callStack (h ++ [e]) = extra' ++ f_rec :: base := by
              rw [callStack_snoc, hse.2]; simp [adjustStack, stk]
            exact ⟨noChildU, .sub (solo_of_selected invU selU noChildU) (hrip ▸ extraOk f0 List.mem_cons_self)
              extra' f_rec hstkU recCont (fun f hf => extraOk f (List.mem_cons_of_mem _ hf))⟩
        | _ => cases hchk

/-! ### Full one-step and multi-step preservation -/

theorem attestRegionInv_step
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {base h s w d u es w'}
    (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es)
    (notStop : enterSite u = none)
    (cur : AttestRegionInv base h s) :
    AttestRegionInv base (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨noChild, reg⟩ := cur
  let e : Edge := ⟨s, d, u, es⟩
  by_cases isRun : ∃ i, d = .run i
  · obtain ⟨i, rfl⟩ := isRun
    exact attestRegion_step_run coverage onlyStart replyFrame resumeFrame liveFrames retAligned
      visibleKept machine inv invU step notStop noChild reg
  · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
    cases reg with
    | pending task entry found phase retPC extra f_rec stk recCont extraOk =>
      exact pending_step machine inv invU step noChild found phase retPC stk recCont extraOk
    | proOp solo op stk =>
      obtain ⟨view, noCall⟩ := solo_nonrun_view solo notRun step
      have hstkU : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      have hnoChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hcpu := view.cpu
      have opU : AttestOpAt u := by obtain ⟨j, hge, hpc, hrdi, hed⟩ := op; rw [hcpu]; exact ⟨j, hge, hpc, hrdi, hed⟩
      have hripEq : u.RIP = s.RIP := (congrArg (·.RIP) hcpu).trans rfl
      exact ⟨hnoChildU, .proOp (view.solo solo) opU (fun j hj => by rw [hstkU]; exact stk j (hripEq.symm.trans hj))⟩
    | proSwitch solo sw f_phase f_rec stk phCont recCont =>
      obtain ⟨view, noCall⟩ := solo_nonrun_view solo notRun step
      have hstkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
        rw [callStack_snoc, stackChange_of_nonrun notRun]; exact stk
      have hnoChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have swU : AttestSwitchAt u := by
        have hcpu := view.cpu
        unfold AttestSwitchAt at sw ⊢
        rw [hcpu]; exact sw
      exact ⟨hnoChildU, .proSwitch (view.solo solo) swU f_phase f_rec hstkU phCont recCont⟩
    | sub solo pc extra f_rec stk recCont extraOk =>
      obtain ⟨view, noCall⟩ := solo_nonrun_view solo notRun step
      have hstkU : callStack (h ++ [e]) = extra ++ f_rec :: base := by
        rw [callStack_snoc, stackChange_of_nonrun notRun]; exact stk
      have hnoChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hripEq : u.RIP = s.RIP := (congrArg (·.RIP) view.cpu).trans rfl
      exact ⟨hnoChildU, .sub (view.solo solo) (hripEq ▸ pc) extra f_rec hstkU recCont extraOk⟩
    | crypto solo out f_crypto extra f_rec stk cryptoCont recCont extraOk =>
      obtain ⟨view, noCall⟩ := solo_nonrun_view solo notRun step
      have hstkU : callStack (h ++ [e]) = f_crypto :: extra ++ f_rec :: base := by
        rw [callStack_snoc, stackChange_of_nonrun notRun]; exact stk
      have hnoChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hripEq : u.RIP = s.RIP := (congrArg (·.RIP) view.cpu).trans rfl
      exact ⟨hnoChildU, .crypto (view.solo solo) (hripEq ▸ out) f_crypto extra f_rec hstkU cryptoCont recCont extraOk⟩
    | main solo pc =>
      obtain ⟨view, noCall⟩ := solo_nonrun_view solo notRun step
      have hnoChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hripEq : u.RIP = s.RIP := (congrArg (·.RIP) view.cpu).trans rfl
      exact ⟨hnoChildU, .main (view.solo solo) (hripEq ▸ pc)⟩
    | startExit solo pc =>
      obtain ⟨view, noCall⟩ := solo_nonrun_view solo notRun step
      have hnoChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hripEq : u.RIP = s.RIP := (congrArg (·.RIP) view.cpu).trans rfl
      exact ⟨hnoChildU, .startExit (view.solo solo) (hripEq.trans pc)⟩
    | panic solo pc =>
      obtain ⟨view, noCall⟩ := solo_nonrun_view solo notRun step
      have hnoChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hripEq : u.RIP = s.RIP := (congrArg (·.RIP) view.cpu).trans rfl
      exact ⟨hnoChildU, .panic (view.solo solo) (hripEq ▸ pc)⟩

theorem attestRegionInv_path
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {base front steps s w}
    (inv : Invariant installed (front ++ steps) s w)
    (clear : ∀ e ∈ steps, enterSite e.before = none) (endClear : enterSite s = none)
    (a : KernelState) (path : DispatcherPath a steps s)
    (startInv : AttestRegionInv base front a) :
    AttestRegionInv base (front ++ steps) s := by
  induction path generalizing front with
  | nil => simpa using startInv
  | @cons a d u es tail b step _ rest ih =>
    let e : Edge := ⟨a, d, u, es⟩
    obtain ⟨_, invA⟩ := inv_step_source inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    obtain ⟨_, invU⟩ := archive_step inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    have clearTail : ∀ x ∈ tail, enterSite x.before = none :=
      fun x mem => clear x (List.mem_cons_of_mem _ mem)
    have uClear : enterSite u = none := by
      cases rest with
      | nil => exact endClear
      | cons _ _ _ => exact clearTail _ List.mem_cons_self
    have nextInv := attestRegionInv_step coverage onlyStart replyFrame resumeFrame
      liveFrames retAligned visibleKept machine invA invU step uClear startInv
    have hEq : front ++ e :: tail = (front ++ [e]) ++ tail := by simp
    rw [hEq] at inv ⊢
    exact ih inv clearTail endClear nextInv

/-! ### Main corollary: at any hidden ATTEST-site state, PID 1 is pending on nr 16 or 318 -/

/-- The ATTEST session entry of a hidden ATTEST-site state, with the region
invariant established just after it. -/
theorem attest_region_start
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (site : siteAt h s = .attest)
    (clear : enterSite s = none) (hidden : Control.scrubContext s = none) :
    ∃ pre first tail cursor, h = pre ++ first :: tail ∧ Invariant installed pre first.before cursor ∧
      enterSite first.before = some .attest ∧ (∀ e ∈ tail, enterSite e.before = none) ∧
      parentInstruction first = some 0x400d32 ∧
      AttestRegionInv (callStack (pre ++ [first])) (pre ++ [first]) first.after := by
  obtain ⟨pre, first, tail, cursor, rfl, atFirst, mark, silent, solo1, pFirst, rip1, rdi1⟩ :=
    attest_hidden_session_origin visibleKept machine inv site clear hidden
  obtain ⟨_, path⟩ := last_segment (e := first) inv.reached
  have hnoChildPre : outstandingChild pre = none := by
    cases hc : outstandingChild pre with
    | none => rfl
    | some tid =>
      exfalso
      let pcs : List (BitVec 64) :=
        [0x400d32, 0x400d39, 0x400d40, 0x400d45, 0x400d48, 0x400014, 0x400016, 0x400019, 0x400020]
      refine no_child_at_prologue visibleKept machine (pcs := pcs) (outside := 0x4011a0)
        (by decide +kernel) ?_ inv hc ?_ hidden
      · intro h' s' i' u' es' m' active' pc' step'
        simp only [pcs, List.mem_cons, List.not_mem_nil, or_false] at pc'
        rcases pc' with pc' | pc' | pc' | pc' | pc' | pc' | pc' | pc' | pc'
        · obtain ⟨sel', rip'⟩ := attest_main_selected_next 0 m' active' pc' step'
          exact ⟨sel', .inl (by rw [rip']; decide)⟩
        · obtain ⟨sel', rip'⟩ := attest_main_selected_next 1 m' active' pc' step'
          exact ⟨sel', .inl (by rw [rip']; decide)⟩
        · obtain ⟨sel', rip'⟩ := attest_main_selected_next 2 m' active' pc' step'
          exact ⟨sel', .inl (by rw [rip']; decide)⟩
        · obtain ⟨sel', rip'⟩ := attest_main_selected_next 3 m' active' pc' step'
          exact ⟨sel', .inl (by rw [rip']; decide)⟩
        · obtain ⟨_, _, sel', rip', _, _, _⟩ := direct_call_exec (dest := 0x400014) m' active'
            (by rw [pc']; decide +kernel) (by rw [pc']; decide +kernel) step'
          exact ⟨sel', .inl (by rw [rip']; decide)⟩
        · obtain ⟨sel', rip'⟩ := ReqEndRows.step400014 m' active' pc' step'
          exact ⟨sel', .inl (by rw [rip']; decide)⟩
        · obtain ⟨sel', rip'⟩ := ReqEndRows.step400016 m' active' pc' step'
          exact ⟨sel', .inl (by rw [rip']; decide)⟩
        · obtain ⟨sel', rip'⟩ := ReqEndRows.step400019 m' active' pc' step'
          exact ⟨sel', .inl (by rw [rip']; decide)⟩
        · obtain ⟨_, _, sel', rip', _, _, _⟩ := direct_call_exec (dest := 0x4011a0) m' active'
            (by rw [pc']; decide +kernel) (by rw [pc']; decide +kernel) step'
          exact ⟨sel', .inr rip'⟩
      · intro s0 path0
        cases path0 with
        | cons =>
          obtain ⟨active0, pc0⟩ := attest_marked mark
          exact ⟨_, Control.activeContext active0.1 active0.2, by
            change s0.RIP ∈ pcs
            change s0.RIP = 0x400d32 at pc0
            rw [pc0]; decide⟩
  obtain ⟨i1, hdec1, hsel0, hpc0⟩ := parentInstruction_source pFirst
  have hnoChild1 : outstandingChild (pre ++ [first]) = none :=
    (outstanding_snoc_noCall pre first (by cases first; simp only [Edge.call] at *; simp [hdec1])).trans hnoChildPre
  have startInv : AttestRegionInv (callStack (pre ++ [first])) (pre ++ [first]) first.after := by
    refine ⟨hnoChild1, .proOp solo1 ⟨⟨1, by decide⟩, by decide, rip1, rdi1, fun h => absurd h (by decide)⟩ ?_⟩
    intro j hj
    have hj1 : j = ⟨1, by decide⟩ := opPC_inj (hj.symm.trans rip1)
    subst hj1
    exact ⟨fun _ => rfl, fun h _ => absurd h (by decide), fun h => absurd h (by decide)⟩
  exact ⟨pre, first, tail, cursor, rfl, atFirst, mark, silent, pFirst, startInv⟩

/-- The region invariant holds at every state after the ATTEST session entry. -/
theorem attest_region_prefix
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {pre first g x rest s w base} (inv : Invariant installed (pre ++ first :: (g ++ x :: rest)) s w)
    (silent : ∀ e ∈ g ++ x :: rest, enterSite e.before = none)
    (startInv : AttestRegionInv base (pre ++ [first]) first.after) :
    AttestRegionInv base (pre ++ first :: g) x.before := by
  have pos : (pre ++ first :: (g ++ x :: rest))[(pre ++ first :: g).length]? = some x := by
    have : pre ++ first :: (g ++ x :: rest) = (pre ++ first :: g) ++ x :: rest := by simp
    rw [this]; simp
  obtain ⟨v, snap⟩ := inv.prefix _ x pos
  have take : (pre ++ first :: (g ++ x :: rest)).take (pre ++ first :: g).length = pre ++ first :: g := by
    have : pre ++ first :: (g ++ x :: rest) = (pre ++ first :: g) ++ x :: rest := by simp
    rw [this, List.take_left]
  rw [take] at snap
  have path := (last_segment (e := first) (pre := pre) (post := g) snap.reached).2
  have snap' : Invariant installed ((pre ++ [first]) ++ g) x.before v := by simpa using snap
  have reg := attestRegionInv_path coverage onlyStart replyFrame resumeFrame liveFrames retAligned
    visibleKept machine snap' (fun e mem => silent e (List.mem_append_left _ mem))
    (silent x (List.mem_append_right _ List.mem_cons_self)) first.after path startInv
  simpa using reg

theorem attest_hidden_pending_nr
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (site : siteAt h s = .attest)
    (clear : enterSite s = none) (hidden : Control.scrubContext s = none) :
    ∃ task entry, s.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      ((entry.returnPoint.rip = 0x4000f8 ∧ Engine.syscallNumber entry.context = 16) ∨
       (entry.returnPoint.rip = 0x400157 ∧ Engine.syscallNumber entry.context = 318)) := by
  obtain ⟨pre, first, tail, cursor, rfl, _, _, silent, _, startInv⟩ :=
    attest_region_start coverage onlyStart replyFrame resumeFrame liveFrames retAligned
      visibleKept machine inv site clear hidden
  obtain ⟨_, path⟩ := last_segment (e := first) inv.reached
  have hsplit : pre ++ first :: tail = (pre ++ [first]) ++ tail := by simp
  have invEnd : Invariant installed ((pre ++ [first]) ++ tail) s w := hsplit ▸ inv
  have endInv := attestRegionInv_path coverage onlyStart replyFrame resumeFrame
    liveFrames retAligned visibleKept machine invEnd silent clear first.after path startInv
  have notSolo : ∀ (solo : Solo pid1 s), False := by
    intro solo
    have sel := selected_of_solo solo
    have vis := Control.activeContext sel.1 sel.2
    rw [hidden] at vis; cases vis
  cases endInv.region with
  | pending task entry found phase retPC _ _ _ _ _ => exact ⟨task, entry, found, phase, retPC⟩
  | proOp solo _ _ => exact (notSolo solo).elim
  | proSwitch solo _ _ _ _ _ _ => exact (notSolo solo).elim
  | sub solo _ _ _ _ _ _ => exact (notSolo solo).elim
  | crypto solo _ _ _ _ _ _ _ _ => exact (notSolo solo).elim
  | main solo _ => exact (notSolo solo).elim
  | startExit solo _ => exact (notSolo solo).elim
  | panic solo _ => exact (notSolo solo).elim

end ProvableZdr.Gate.Proof.Receive

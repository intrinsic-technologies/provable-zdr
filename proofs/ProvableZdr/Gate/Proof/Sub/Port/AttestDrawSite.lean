import ProvableZdr.Gate.Census.All
import ProvableZdr.Gate.Census.LiveCryptoDF
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Contracts.CallSetup.FramesAt
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Contracts.Boot.Fetch
import ProvableZdr.Gate.Contracts.Wire.AttestReturnPC
import ProvableZdr.Gate.Proof.AttestSiteEmission
import ProvableZdr.Gate.Proof.Sub.Port.AttestMonitorAlign

/-! # Draw-site invariant for `attestValid` (Sub-goal B)

Proves by forward induction over `Invariant installed h s w` that every PID-1
`getrandom` (`nr = 318`) completion occurs while `siteAt h s = .attest`:

1. `attest_getrandom_site`: whenever an accepted edge `⟨s, d, u, es⟩` completes a PID-1
   syscall with `nr = 318`, `siteAt h s = .attest`.
2. `attest_no_early_draw`: if every strict prefix of `pre` is in monitor class `.attest`
   (`Contracts.Reply.cls = .attest`), then `(rxAt installed pre).draws = []`.

The forward invariant tracks the ATTEST draw loop `[0x4013fd, 0x401dc5)`, its three
callees (`getrandom` `[0x400140, 0x400158)`, `memcpy` `[0x4067f0, 0x40681f)`, and
`LiveCrypto`), the 6 return continuations from the draw loop, and the 36-PC `record_phase`
/ `gate_phase` prologue proving that `0x4011c0` (`jmp *0x407078(,%rax,8)`) can take index
`0` (`0x4013fd`) only when `siteAt h s = .attest`.

Uses ONLY `Census.All`, `LiveCryptoDF`, `NonPid1Frame`, `SwitchBounds`, `AttestReturnPC`,
and the explicit named premises (`Pid1HandlerPremises`, `ReachedMachineInv`,
`GateTransferCoverage`, `Pid1VisibleKept`, `Pid1LiveFramesOwn`, `Pid1RetAlignedOwn`,
`AttestSiteSteps`, `AttestReturnPhase`). Zero dependency on `Pid1Phase.syscall_registers`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open CallSetup Census

namespace AttestDrawSite

/-! ## 1. Regions, PC sets, and static `decide +kernel` checks -/

def inAttestLoop (pc : BitVec 64) : Bool :=
  decide (0x4013fd ≤ pc.toNat ∧ pc.toNat < 0x401dc5)

def inGetrandom (pc : BitVec 64) : Bool :=
  decide (0x400140 ≤ pc.toNat ∧ pc.toNat < 0x400158)

def inMemcpy (pc : BitVec 64) : Bool :=
  decide (0x4067f0 ≤ pc.toNat ∧ pc.toNat < 0x40681f)

def inCrypto (pc : BitVec 64) : Bool :=
  decide (pc.toNat < 0x400000 ∨ 0x407000 ≤ pc.toNat)

def inDrawCallee (pc : BitVec 64) : Bool :=
  inGetrandom pc || inMemcpy pc || inCrypto pc

def attestDrawConts : List (BitVec 64) :=
  [0x401458, 0x40154c, 0x40191f, 0x401950, 0x401bf3, 0x401c0e]

def attestCallerPCs : List (BitVec 64) :=
  [0x400d39, 0x400d40, 0x400d45, 0x400d48]

def nonAttestEdxPCs : List (BitVec 64) :=
  [0x400dbb, 0x400dbe, 0x400e43, 0x400e45, 0x400e9a, 0x400e9d,
   0x400ec8, 0x400eca, 0x400fcb, 0x400fce]

def reqEndR12PCs : List (BitVec 64) :=
  [0x400e89, 0x400e90, 0x400e97]

def sharedEdxPCs : List (BitVec 64) :=
  [0x400014, 0x400016, 0x400019, 0x400020,
   0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9,
   0x4011aa, 0x4011b1, 0x4011b4]

def sharedAxPCs : List (BitVec 64) :=
  [0x4011b7, 0x4011ba, 0x4011c0]

def sitePCs : List Nat :=
  ReleasePC.failHeaders ++
    [ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document, ReleasePC.load,
     ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd,
     ReleasePC.launch, ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock,
     ReleasePC.replySeal, ReleasePC.replyAES, ReleasePC.launchReturn,
     ReleasePC.cleanup, ReleasePC.overflowCleanup]

def isSitePC (pc : Nat) : Bool :=
  sitePCs.contains pc

def trackedPC (pc : BitVec 64) : Bool :=
  inAttestLoop pc || inGetrandom pc ||
  attestCallerPCs.contains pc || nonAttestEdxPCs.contains pc ||
  reqEndR12PCs.contains pc ||
  pc == 0x400e7d || pc == 0x400e80 || pc == 0x400e83 ||
  sharedEdxPCs.contains pc || sharedAxPCs.contains pc

private theorem enterSite_none_of_not_sitePC {s : KernelState}
    (h : isSitePC s.RIP.toNat = false) : enterSite s = none := by
  unfold enterSite
  split
  · rfl
  · split
    · rename_i hfail
      have hmem : s.RIP.toNat ∈ sitePCs := List.mem_append_left _ hfail
      have hc : isSitePC s.RIP.toNat = true := List.contains_iff_mem.mpr hmem
      rw [h] at hc; cases hc
    · split
      all_goals
        first
        | rfl
        | (have hmem : s.RIP.toNat ∈ sitePCs := by
             rename_i heq; rw [heq]; decide
           have hc : isSitePC s.RIP.toNat = true := List.contains_iff_mem.mpr hmem
           rw [h] at hc; cases hc)

private theorem enterSite_none_of_not_selected {s : KernelState}
    (h : ¬ Control.selected s) : enterSite s = none := by
  unfold enterSite
  have hcond : (s.external.current != some pid1 ||
      !(s.external.task? pid1).any (fun t => t.phase.isUser)) = true := by
    by_cases hc : s.external.current = some pid1
    · have hu : (s.external.task? pid1).any (fun t => t.phase.isUser) = false := by
        cases h1 : (s.external.task? pid1).any (fun t => t.phase.isUser) with
        | false => rfl
        | true => exact (h ⟨hc, h1⟩).elim
      simp [hc, hu]
    · simp [hc]
  simp [hcond]

private theorem enterSite_at_0x400d32 {s : KernelState}
    (sel : Control.selected s) (ip : s.RIP = 0x400d32) :
    enterSite s = some .attest := by
  have hn : s.RIP.toNat = ReleasePC.attest := by rw [ip]; decide
  unfold enterSite
  simp [sel.1, sel.2, hn, ReleasePC.failHeaders, ReleasePC.attest]

private theorem sitePCs_not_inAttestLoop :
    sitePCs.all (fun pc => !(decide (0x4013fd ≤ pc ∧ pc < 0x401dc5))) = true := by decide

private theorem sitePCs_not_inGetrandom :
    sitePCs.all (fun pc => !(decide (0x400140 ≤ pc ∧ pc < 0x400158))) = true := by decide

private theorem sitePCs_not_inMemcpy :
    sitePCs.all (fun pc => !(decide (0x4067f0 ≤ pc ∧ pc < 0x40681f))) = true := by decide

private theorem sitePCs_in_gateText :
    sitePCs.all (fun pc => decide (0x400000 ≤ pc ∧ pc < 0x407000)) = true := by decide

private theorem not_sitePC_of_inAttestLoop {pc : BitVec 64} (h : inAttestLoop pc = true) :
    isSitePC pc.toNat = false := by
  cases hs : isSitePC pc.toNat with
  | false => rfl
  | true =>
    have hmem := List.contains_iff_mem.mp hs
    have hchk := List.all_eq_true.mp sitePCs_not_inAttestLoop _ hmem
    unfold inAttestLoop at h
    rw [h] at hchk; cases hchk

private theorem not_sitePC_of_inGetrandom {pc : BitVec 64} (h : inGetrandom pc = true) :
    isSitePC pc.toNat = false := by
  cases hs : isSitePC pc.toNat with
  | false => rfl
  | true =>
    have hmem := List.contains_iff_mem.mp hs
    have hchk := List.all_eq_true.mp sitePCs_not_inGetrandom _ hmem
    unfold inGetrandom at h
    rw [h] at hchk; cases hchk

private theorem not_sitePC_of_inMemcpy {pc : BitVec 64} (h : inMemcpy pc = true) :
    isSitePC pc.toNat = false := by
  cases hs : isSitePC pc.toNat with
  | false => rfl
  | true =>
    have hmem := List.contains_iff_mem.mp hs
    have hchk := List.all_eq_true.mp sitePCs_not_inMemcpy _ hmem
    unfold inMemcpy at h
    rw [h] at hchk; cases hchk

private theorem not_sitePC_of_inCrypto {pc : BitVec 64} (h : inCrypto pc = true) :
    isSitePC pc.toNat = false := by
  cases hs : isSitePC pc.toNat with
  | false => rfl
  | true =>
    have hmem := List.contains_iff_mem.mp hs
    have hchk := of_decide_eq_true (List.all_eq_true.mp sitePCs_in_gateText _ hmem)
    have hout := of_decide_eq_true h
    omega

private theorem not_sitePC_of_inDrawCallee {pc : BitVec 64} (h : inDrawCallee pc = true) :
    isSitePC pc.toNat = false := by
  unfold inDrawCallee at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hg | hm) | hc
  · exact not_sitePC_of_inGetrandom hg
  · exact not_sitePC_of_inMemcpy hm
  · exact not_sitePC_of_inCrypto hc

private theorem not_sitePC_of_attestCaller {pc : BitVec 64} (h : pc ∈ attestCallerPCs) :
    isSitePC pc.toNat = false := by
  have hall : attestCallerPCs.all (fun p => !isSitePC p.toNat) = true := by decide
  have hc := List.all_eq_true.mp hall pc h
  simpa using hc

private theorem not_sitePC_of_sharedEdx {pc : BitVec 64} (h : pc ∈ sharedEdxPCs) :
    isSitePC pc.toNat = false := by
  have hall : sharedEdxPCs.all (fun p => !isSitePC p.toNat) = true := by decide
  have hc := List.all_eq_true.mp hall pc h
  simpa using hc

private theorem not_sitePC_of_sharedAx {pc : BitVec 64} (h : pc ∈ sharedAxPCs) :
    isSitePC pc.toNat = false := by
  have hall : sharedAxPCs.all (fun p => !isSitePC p.toNat) = true := by decide
  have hc := List.all_eq_true.mp hall pc h
  simpa using hc

private theorem not_tracked_of_inCrypto {pc : BitVec 64} (h : inCrypto pc = true) :
    trackedPC pc = false := by
  have hout := of_decide_eq_true h
  have h1 : inAttestLoop pc = false := decide_eq_false (by omega)
  have h2 : inGetrandom pc = false := decide_eq_false (by omega)
  have h3 : attestCallerPCs.contains pc = false := by
    cases hc : attestCallerPCs.contains pc with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have hbd : attestCallerPCs.all (fun p => decide (0x400000 ≤ p.toNat ∧ p.toNat < 0x407000)) = true := by decide
      have := of_decide_eq_true (List.all_eq_true.mp hbd pc hm); omega
  have h4 : nonAttestEdxPCs.contains pc = false := by
    cases hc : nonAttestEdxPCs.contains pc with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have hbd : nonAttestEdxPCs.all (fun p => decide (0x400000 ≤ p.toNat ∧ p.toNat < 0x407000)) = true := by decide
      have := of_decide_eq_true (List.all_eq_true.mp hbd pc hm); omega
  have h5 : reqEndR12PCs.contains pc = false := by
    cases hc : reqEndR12PCs.contains pc with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have hbd : reqEndR12PCs.all (fun p => decide (0x400000 ≤ p.toNat ∧ p.toNat < 0x407000)) = true := by decide
      have := of_decide_eq_true (List.all_eq_true.mp hbd pc hm); omega
  have h6 : sharedEdxPCs.contains pc = false := by
    cases hc : sharedEdxPCs.contains pc with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have hbd : sharedEdxPCs.all (fun p => decide (0x400000 ≤ p.toNat ∧ p.toNat < 0x407000)) = true := by decide
      have := of_decide_eq_true (List.all_eq_true.mp hbd pc hm); omega
  have h7 : sharedAxPCs.contains pc = false := by
    cases hc : sharedAxPCs.contains pc with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have hbd : sharedAxPCs.all (fun p => decide (0x400000 ≤ p.toNat ∧ p.toNat < 0x407000)) = true := by decide
      have := of_decide_eq_true (List.all_eq_true.mp hbd pc hm); omega
  have h8 : (pc == 0x400e7d) = false := beq_false_of_ne (fun eq => by subst eq; revert hout; decide)
  have h9 : (pc == 0x400e80) = false := beq_false_of_ne (fun eq => by subst eq; revert hout; decide)
  have h10 : (pc == 0x400e83) = false := beq_false_of_ne (fun eq => by subst eq; revert hout; decide)
  simp only [trackedPC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rfl

private theorem attestDrawConts_in_attestLoop {pc : BitVec 64} (h : pc ∈ attestDrawConts) :
    inAttestLoop pc = true := by
  have hall : attestDrawConts.all inAttestLoop = true := by decide
  exact List.all_eq_true.mp hall pc h

private theorem attestDrawConts_not_other {pc : BitVec 64} (h : pc ∈ attestDrawConts) :
    inGetrandom pc = false ∧ pc ∉ attestCallerPCs ∧ pc ∉ nonAttestEdxPCs ∧
    pc ∉ reqEndR12PCs ∧ pc ≠ 0x400e7d ∧ pc ≠ 0x400e80 ∧ pc ≠ 0x400e83 ∧
    pc ∉ sharedEdxPCs ∧ pc ∉ sharedAxPCs := by
  have hall : attestDrawConts.all (fun p =>
      !inGetrandom p && !attestCallerPCs.contains p && !nonAttestEdxPCs.contains p &&
      !reqEndR12PCs.contains p && (p != 0x400e7d) && (p != 0x400e80) && (p != 0x400e83) &&
      !sharedEdxPCs.contains p && !sharedAxPCs.contains p) = true := by decide
  have hc := List.all_eq_true.mp hall pc h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1,
    fun m => (by rw [List.contains_iff_mem.mpr m] at hc; cases hc.1.1.1.1.1.1.1.2),
    fun m => (by rw [List.contains_iff_mem.mpr m] at hc; cases hc.1.1.1.1.1.1.2),
    fun m => (by rw [List.contains_iff_mem.mpr m] at hc; cases hc.1.1.1.1.1.2),
    hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2,
    fun m => (by rw [List.contains_iff_mem.mpr m] at hc; cases hc.1.2),
    fun m => (by rw [List.contains_iff_mem.mpr m] at hc; cases hc.2)⟩

/-- Static CFG checker for non-switch, non-ret ordinary steps in `Census.All.allEntries`. -/
def nonSwitchStepOk (pc nxt : BitVec 64) : Bool :=
  (!inAttestLoop nxt || inAttestLoop pc) &&
  (!inGetrandom nxt || inGetrandom pc || (pc == 0x401453 && nxt == 0x400140)) &&
  (!attestCallerPCs.contains nxt || pc == 0x400d32 || attestCallerPCs.contains pc) &&
  (!nonAttestEdxPCs.contains nxt ||
    (pc == 0x400db6 && nxt == 0x400dbb) || (pc == 0x400dbb && nxt == 0x400dbe) ||
    (pc == 0x400e3e && nxt == 0x400e43) || (pc == 0x400e43 && nxt == 0x400e45) ||
    (pc == 0x400e97 && nxt == 0x400e9a) || (pc == 0x400e9a && nxt == 0x400e9d) ||
    (pc == 0x400ec3 && nxt == 0x400ec8) || (pc == 0x400ec8 && nxt == 0x400eca) ||
    (pc == 0x400fc6 && nxt == 0x400fcb) || (pc == 0x400fcb && nxt == 0x400fce)) &&
  (!reqEndR12PCs.contains nxt ||
    (pc == 0x400e83 && nxt == 0x400e89) ||
    (pc == 0x400e89 && nxt == 0x400e90) ||
    (pc == 0x400e90 && nxt == 0x400e97)) &&
  (!(nxt == 0x400e7d) || pc == 0x400e7a) &&
  (!(nxt == 0x400e80) || pc == 0x400e7d) &&
  (!(nxt == 0x400e83) || pc == 0x400e80) &&
  (!sharedEdxPCs.contains nxt ||
    (nxt == 0x400014 && (pc == 0x400d48 || pc == 0x400dbe || pc == 0x400e45 ||
      pc == 0x400e9d || pc == 0x400eca || pc == 0x400fce)) ||
    (nxt != 0x400014 && sharedEdxPCs.contains pc && pc != 0x4011b4)) &&
  (!sharedAxPCs.contains nxt ||
    (pc == 0x4011b4 && nxt == 0x4011b7) ||
    (pc == 0x4011b7 && nxt == 0x4011ba) ||
    (pc == 0x4011ba && nxt == 0x4011c0)) &&
  (!inGetrandom pc || inGetrandom nxt) &&
  (!inMemcpy pc || inMemcpy nxt)

def entryDrawOk (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1
  match p.2 with
  | .sys =>
    (!inMemcpy pc) && (if inGetrandom pc then pc == 0x400155 else pc != 0x400155)
  | .ord se np =>
    let seOk :=
      match se with
      | .callPush len =>
        (!inGetrandom pc) && (!inMemcpy pc) &&
        if attestDrawConts.contains (BitVec.add pc (BitVec.ofNat 64 len)) then
          inAttestLoop pc &&
          match np with
          | .callDirect t | .callIndirect t => inDrawCallee t
          | _ => false
        else true
      | .retireConst _ => (!inGetrandom pc) && (!inMemcpy pc)
      | _ => true
    let npOk :=
      match np with
      | .fall nxt => (se != .retPop) && nonSwitchStepOk pc nxt
      | .branch tgt none => (se != .retPop) && nonSwitchStepOk pc tgt
      | .branch tgt (some fl) => (se != .retPop) && nonSwitchStepOk pc tgt && nonSwitchStepOk pc fl
      | .callDirect tgt => (se != .retPop) && nonSwitchStepOk pc tgt
      | .callIndirect tgt => (se != .retPop) && nonSwitchStepOk pc tgt
      | .rep fl => (se != .retPop) && nonSwitchStepOk pc pc && nonSwitchStepOk pc fl
      | .switch _ => (se == .keep) && (!inGetrandom pc) && (!inMemcpy pc)
      | .ret => se == .retPop
    seOk && npOk

set_option maxRecDepth 16384 in
private theorem allEntries_draw_ok :
    All.allEntries.all entryDrawOk = true := by decide +kernel

private theorem gateCallSites_cont_ok :
    CallSetup.gateCallSites.all (fun r =>
      let cont := BitVec.add r.pc (BitVec.ofNat 64 r.form.length)
      if attestDrawConts.contains cont then inAttestLoop cont else !trackedPC cont) = true := by
  decide +kernel

private theorem cryptoCalls_cont_ok :
    ReleasePC.cryptoCalls.all (fun row =>
      let cont := BitVec.ofNat 64 row.2.2
      if attestDrawConts.contains cont then inAttestLoop cont else !trackedPC cont) = true := by
  decide +kernel

private theorem syscallPCs_ret_ok :
    CallSetup.syscallPCs.all (fun pc =>
      let ret := BitVec.add pc 2
      ret == 0x400157 || (!trackedPC ret && !inDrawCallee ret)) = true := by
  decide +kernel

private theorem switchTables_ok :
    ([GateJumpTable.mainOp, .mainTag, .mainPhase, .phase, .panicFormat] : List GateJumpTable).all
      (fun j => (List.range j.count).all fun k =>
        let tgt := rodataTarget (j.offset + 8 * k)
        (match j with | .phase => k == 0 && tgt == 0x4013fd | _ => false) || !trackedPC tgt) = true := by
  decide +kernel

/-! ## 2. Site-tracking helpers -/

private theorem siteAt_snoc (h : List Edge) (s : KernelState) (d : Decision) (u : KernelState)
    (es : List Event) :
    siteAt (h ++ [⟨s, d, u, es⟩]) u = (enterSite u).getD (siteAt h s) := by
  simp [siteAt, List.foldl_append]

private theorem siteAt_snoc_of_none (h : List Edge) (s : KernelState) (d : Decision) (u : KernelState)
    (es : List Event) (hnone : enterSite u = none) :
    siteAt (h ++ [⟨s, d, u, es⟩]) u = siteAt h s := by
  rw [siteAt_snoc, hnone]; rfl

/-! ## 3. Single-instruction register effect helpers -/

private def writeIsReg (idx : Nat) (w : X86Proofs.Write) : Bool :=
  match w.component with
  | .reg r => r == idx
  | _ => false

private def effectKeepsReg (idx : Nat) (e : X86Proofs.Effect) : Bool :=
  !(e.writes.any (writeIsReg idx))

private theorem not_mem_components_reg_of_keeps {idx : Nat} {e : X86Proofs.Effect}
    (h : effectKeepsReg idx e = true) :
    Component.reg (BitVec.ofNat 5 idx) ∉ e.components := by
  have hno : ∀ w ∈ e.writes, writeIsReg idx w = false := by
    simp only [effectKeepsReg, Bool.not_eq_true', List.any_eq_false] at h
    intro w hw
    cases hr : writeIsReg idx w with
    | false => rfl
    | true => exact (h w hw hr).elim
  unfold Effect.components
  intro hm
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (⟨w, hw, heq⟩ | hfl) | hrip
  · have hwf := hno w hw
    unfold writeIsReg at hwf
    rw [heq] at hwf
    simp at hwf
  · cases hf : e.flags <;> simp [hf] at hfl
  · cases hrip

private theorem row_keeps_rdx (row : GateEffectSite)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es)
    (hno : ∀ st, effectKeepsReg 2 (row.effect st) = true := by intro _; rfl) :
    u.regValue .rdx = s.regValue .rdx := by
  obtain ⟨holds, _⟩ := row.step m active atPC step
  exact holds.agrees.agree (.reg 2) (not_mem_components_reg_of_keeps (hno _)) rfl

private theorem row_keeps_r12 (row : GateEffectSite)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es)
    (hno : ∀ st, effectKeepsReg 12 (row.effect st) = true := by intro _; rfl) :
    u.regValue .r12 = s.regValue .r12 := by
  obtain ⟨holds, _⟩ := row.step m active atPC step
  exact holds.agrees.agree (.reg 12) (not_mem_components_reg_of_keeps (hno _)) rfl

private theorem directCall_keeps_rdx {pc : BitVec 64}
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (step : Engine.step P s (.run i) = .next u es)
    (hlen : CallSetup.gateCallLength pc.toNat = some 5 := by decide +kernel) :
    u.regValue .rdx = s.regValue .rdx := by
  obtain ⟨row, _, atRow, _⟩ := CallSetup.gateCallSite_of_length (atPC ▸ hlen)
  exact row.register m active atRow step 2 (by decide)

private theorem step_400db6_edx {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400db6)
    (step : Engine.step P s (.run i) = .next u es) :
    (u.regValue .rdx).setWidth 32 ≠ 1 := by
  obtain ⟨holds, _⟩ := F400980P1.row400db6.step m active atPC step
  have hw : u.regValue .rdx = (3 : BitVec 32).setWidth 64 := holds.writes
  rw [hw]; decide

private theorem step_400e3e_edx {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400e3e)
    (step : Engine.step P s (.run i) = .next u es) :
    (u.regValue .rdx).setWidth 32 ≠ 1 := by
  obtain ⟨holds, _⟩ := F400980P1.row400e3e.step m active atPC step
  have hw : u.regValue .rdx = (0x85 : BitVec 32).setWidth 64 := holds.writes
  rw [hw]; decide

private theorem step_400ec3_edx {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400ec3)
    (step : Engine.step P s (.run i) = .next u es) :
    (u.regValue .rdx).setWidth 32 ≠ 1 := by
  obtain ⟨holds, _⟩ := F400980P1.row400ec3.step m active atPC step
  have hw : u.regValue .rdx = (0x82 : BitVec 32).setWidth 64 := holds.writes
  rw [hw]; decide

private theorem step_400fc6_edx {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400fc6)
    (step : Engine.step P s (.run i) = .next u es) :
    (u.regValue .rdx).setWidth 32 ≠ 1 := by
  obtain ⟨holds, _⟩ := F400980P2.row400fc6.step m active atPC step
  have hw : u.regValue .rdx = (4 : BitVec 32).setWidth 64 := holds.writes
  rw [hw]; decide

private theorem step_400e7a_ax {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400e7a)
    (step : Engine.step P s (.run i) = .next u es) :
    (u.regValue .rax).setWidth 32 = (u.regValue .r12).setWidth 32 := by
  obtain ⟨holds, _⟩ := F400980P1.row400e7a.step m active atPC step
  have hr12 : u.regValue .r12 = s.regValue .r12 :=
    holds.agrees.agree (.reg 12) (not_mem_components_reg_of_keeps (idx := 12) rfl) rfl
  have hax : u.regValue .rax = ((s.regValue .r12).setWidth 32).setWidth 64 := holds.writes
  rw [hax, hr12, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

private theorem step_400e7d_ax {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400e7d)
    (hprev : (s.regValue .rax).setWidth 32 = (s.regValue .r12).setWidth 32)
    (step : Engine.step P s (.run i) = .next u es) :
    (u.regValue .rax).setWidth 32 = ((u.regValue .r12).setWidth 32 ||| 4) := by
  obtain ⟨holds, _⟩ := F400980P1.row400e7d.step m active atPC step
  have hr12 : u.regValue .r12 = s.regValue .r12 :=
    holds.agrees.agree (.reg 12) (not_mem_components_reg_of_keeps (idx := 12) rfl) rfl
  have hax : u.regValue .rax = (((s.regValue .rax).setWidth 32) ||| (4 : BitVec 32)).setWidth 64 :=
    holds.writes
  rw [hax, hr12, hprev, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

private theorem step_400e80_zf {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400e80)
    (hprev : (s.regValue .rax).setWidth 32 = ((s.regValue .r12).setWidth 32 ||| 4))
    (step : Engine.step P s (.run i) = .next u es) :
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true → (u.regValue .r12).setWidth 32 ≠ 1 := by
  obtain ⟨holds, _⟩ := F400980P1.row400e80.step m active atPC step
  have hr12 : u.regValue .r12 = s.regValue .r12 :=
    holds.agrees.agree (.reg 12) (not_mem_components_reg_of_keeps (idx := 12) rfl) rfl
  have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 32) 6).ZF :=
    holds.flags.2.2.2.1
  intro hz heq
  rw [hr12] at heq
  rw [hzf, hprev, heq] at hz
  revert hz; decide

private theorem step_400e83_fall {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400e83)
    (step : Engine.step P s (.run i) = .next u es) (fall : u.RIP = 0x400e89) :
    (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true ∧ u.regValue .r12 = s.regValue .r12 := by
  obtain ⟨task, live, _⟩ := m.user active
  have gate := m.gateAt active (by rw [atPC]; decide) (by rw [atPC]; decide)
  have ready := gate.ready (by rw [atPC]; decide +kernel) i
  have text : ∀ x ∈ codeRange 0x400e83 [0x0f, 0x85, 0xd3, 0x01, 0x00, 0x00], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0xe83 6 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (atPC ▸ fetch) (by decide) (by decide)
  letI := Platform.Profile.bindings i.tsc
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨v, ran, _, holds, _⟩ := engineStep_of_stepExact s pid1 task i live ready
    (jcc_rel32_effect_step (σ := KernelData) 0x400e83 5 0x1d3)
    (jcc_rel32_effect_exact (σ := KernelData) 0x400e83 5 0x1d3) fetch
    ⟨atPC, fun _ => by change _ < 2^47; decide⟩
    (refusal_of_codeAt s [0x0f, 0x85, 0xd3, 0x01, 0x00, 0x00] (by decide) encoded low)
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  have rip := holds.rip
  change v.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 0x40105c else 0x400e89) at rip
  have r12 : v.regValue .r12 = s.regValue .r12 :=
    holds.agrees.agree (.reg 12) (by simp [jccEffect]) rfl
  refine ⟨?_, r12⟩
  cases hzf : (StatusFlags.ofRFLAGS s.RFLAGS).ZF
  · have taken : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
      simp [condHolds, hzf]
    rw [taken] at rip
    exact ((by decide : (0x40105c : BitVec 64) ≠ 0x400e89) (rip.symm.trans fall)).elim
  · rfl

private theorem step_400e97_edx {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400e97)
    (step : Engine.step P s (.run i) = .next u es) :
    (u.regValue .rdx).setWidth 32 = (s.regValue .r12).setWidth 32 := by
  obtain ⟨holds, _⟩ := F400980P1.row400e97.step m active atPC step
  have hw : u.regValue .rdx = ((s.regValue .r12).setWidth 32).setWidth 64 := holds.writes
  rw [hw, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

private theorem step_4011b4_rax_ne0 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x4011b4)
    (hdx : (s.regValue .rdx).setWidth 32 ≠ 1)
    (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rax ≠ 0 := by
  obtain ⟨_, hax, _, _⟩ := CallSetup.dispatcher_lea_effect m active atPC step
  rw [hax]
  intro h0
  apply hdx
  have hsub : ((s.regValue .rdx).setWidth 32 - 1) = 0 := by
    have ht := congrArg (BitVec.setWidth 32) h0
    have hle : (32 : Nat) ≤ 64 := by decide
    simpa [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ hle] using ht
  have hadd := congrArg (· + (1 : BitVec 32)) hsub
  rw [BitVec.sub_add_cancel] at hadd
  simpa using hadd

private theorem shared_keeps_rdx {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (hmem : s.RIP ∈ sharedEdxPCs) (hne : s.RIP ≠ 0x4011b4)
    (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx := by
  simp only [sharedEdxPCs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · exact row_keeps_rdx F400014.row400014 m active pc step
  · exact row_keeps_rdx F400014.row400016 m active pc step
  · exact row_keeps_rdx F400014.row400019 m active pc step
  · exact directCall_keeps_rdx (pc := 0x400020) m active pc step
  · exact row_keeps_rdx F4011a0P00.row4011a0 m active pc step
  · exact row_keeps_rdx F4011a0P00.row4011a1 m active pc step
  · exact row_keeps_rdx F4011a0P00.row4011a3 m active pc step
  · exact row_keeps_rdx F4011a0P00.row4011a5 m active pc step
  · exact row_keeps_rdx F4011a0P00.row4011a7 m active pc step
  · exact row_keeps_rdx F4011a0P00.row4011a9 m active pc step
  · exact row_keeps_rdx F4011a0P00.row4011aa m active pc step
  · exact row_keeps_rdx F4011a0P00.row4011b1 m active pc step
  · exact (hne pc).elim

/-! ## 4. Forward invariant `DrawSiteInv` -/

/-- Per-context predicate at a visible PID-1 context `ctx`. -/
def CtxOk (site : Site) (ctx : Machine.ThreadContext) : Prop :=
  ((inAttestLoop ctx.RIP = true ∨ inGetrandom ctx.RIP = true ∨ ctx.RIP ∈ attestCallerPCs) → site = .attest) ∧
  (ctx.RIP ∈ nonAttestEdxPCs → (ctx.get .rdx).setWidth 32 ≠ 1) ∧
  (ctx.RIP ∈ reqEndR12PCs → (ctx.get .r12).setWidth 32 ≠ 1) ∧
  (ctx.RIP = 0x400e7d → (ctx.get .rax).setWidth 32 = (ctx.get .r12).setWidth 32) ∧
  (ctx.RIP = 0x400e80 → (ctx.get .rax).setWidth 32 = ((ctx.get .r12).setWidth 32 ||| 4)) ∧
  (ctx.RIP = 0x400e83 → (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = true → (ctx.get .r12).setWidth 32 ≠ 1) ∧
  (ctx.RIP ∈ sharedEdxPCs → site ≠ .attest → (ctx.get .rdx).setWidth 32 ≠ 1) ∧
  (ctx.RIP ∈ sharedAxPCs → site ≠ .attest → ctx.get .rax ≠ 0)

private theorem ctxOk_of_not_tracked {site : Site} {ctx : Machine.ThreadContext}
    (h : trackedPC ctx.RIP = false) : CtxOk site ctx := by
  unfold trackedPC at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_,
    fun hm => ?_, fun hm => ?_⟩
  · rcases hm with m | m | m
    · rw [h1] at m; cases m
    · rw [h2] at m; cases m
    · rw [List.contains_iff_mem.mpr m] at h3; cases h3
  · rw [List.contains_iff_mem.mpr hm] at h4; cases h4
  · rw [List.contains_iff_mem.mpr hm] at h5; cases h5
  · exact (h6 hm).elim
  · exact (h7 hm).elim
  · exact (h8 hm).elim
  · rw [List.contains_iff_mem.mpr hm] at h9; cases h9
  · rw [List.contains_iff_mem.mpr hm] at h10; cases h10

private theorem ctxOk_of_inAttestLoop_only {site : Site} {ctx : Machine.ThreadContext}
    (hs : site = .attest) (hm : ctx.RIP ∈ attestDrawConts) : CtxOk site ctx := by
  obtain ⟨_, _, hna, hr12, h7d, h80, h83, _, _⟩ := attestDrawConts_not_other hm
  exact ⟨fun _ => hs, fun h => (hna h).elim, fun h => (hr12 h).elim,
    fun h => (h7d h).elim, fun h => (h80 h).elim, fun h => (h83 h).elim,
    fun _ hne => (hne hs).elim, fun _ hne => (hne hs).elim⟩

private theorem ctxOk_of_getrandom_ret {site : Site} {ctx : Machine.ThreadContext}
    (hs : site = .attest) (hip : ctx.RIP = 0x400157) : CtxOk site ctx :=
  ⟨fun _ => hs,
   fun h => absurd (hip ▸ h) (by decide),
   fun h => absurd (hip ▸ h) (by decide),
   fun h => absurd (hip.symm.trans h) (by decide),
   fun h => absurd (hip.symm.trans h) (by decide),
   fun h => absurd (hip.symm.trans h) (by decide),
   fun _ hne => (hne hs).elim,
   fun _ hne => (hne hs).elim⟩

private theorem ctxOk_of_attest_entry {site : Site} {ctx : Machine.ThreadContext}
    (hs : site = .attest) (hip : ctx.RIP = 0x4013fd) : CtxOk site ctx :=
  ⟨fun _ => hs,
   fun h => absurd (hip ▸ h) (by decide),
   fun h => absurd (hip ▸ h) (by decide),
   fun h => absurd (hip.symm.trans h) (by decide),
   fun h => absurd (hip.symm.trans h) (by decide),
   fun h => absurd (hip.symm.trans h) (by decide),
   fun _ hne => (hne hs).elim,
   fun _ hne => (hne hs).elim⟩

/-- Forward invariant tying `inAttestLoop`, `inGetrandom`, saved `0x400157` entries,
and `attestDrawConts` call frames to `siteAt h s = .attest`. -/
structure DrawSiteInv (h : List Edge) (s : KernelState) : Prop where
  ctxOk : ∀ ctx, Control.scrubContext s = some ctx → CtxOk (siteAt h s) ctx
  savedOk : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    entry.returnPoint.rip = 0x400157 → siteAt h s = .attest
  stackTail : ∀ f ∈ (callStack h).tail, f.continuation ∉ attestDrawConts
  stackHead : ∀ f tail, callStack h = f :: tail → f.continuation ∈ attestDrawConts →
    siteAt h s = .attest ∧
    (∀ ctx, Control.scrubContext s = some ctx → inDrawCallee ctx.RIP = true) ∧
    (∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
      entry.returnPoint.rip = 0x400157)

private theorem phase_eq_user_of_isUser {ph : Task.Phase} (h : ph.isUser = true) : ph = .user := by
  cases ph <;> first | rfl | cases h

private theorem no_carries_of_selected {s : KernelState} (sel : Control.selected s) :
    ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry → False := by
  intro task entry found hc
  have hu : task.phase.isUser = true := by simpa [found] using sel.2
  have huser := phase_eq_user_of_isUser hu
  rcases hc with h | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [huser] at h; cases h)

private theorem no_scrub_of_syscall {s : KernelState} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some task) (ph : task.phase = .syscall entry) :
    Control.scrubContext s = none := by
  simp [Control.scrubContext, found, ph, bind, Option.bind]

/-! ### Base case (boot) -/

private theorem drawSiteInv_boot {s w} (inv : Invariant installed [] s w) :
    DrawSiteInv [] s := by
  have hreach := inv.reached
  generalize hnil : ([] : List Edge) = h0 at hreach
  cases hreach with
  | boot _ loaded =>
    have bm := boot_machine (img := Img.image) rfl loaded
    obtain ⟨ref, _, _⟩ := bm.user
    have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
    have huser : ref.task.phase = .user := phase_eq_user_of_isUser ref.user
    have hsel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
    refine ⟨?_, ?_, by simp [callStack], fun f tail hcs => by simp [callStack] at hcs⟩
    · intro ctx hsc
      have heq : Machine.ThreadContext.capture s = ctx :=
        Option.some.inj ((Control.activeContext hsel.1 hsel.2).symm.trans hsc)
      rw [← heq]
      apply ctxOk_of_not_tracked
      change trackedPC s.RIP = false
      rw [bm.entry]; decide
    · intro task entry found hc
      exact (no_carries_of_selected hsel task entry found hc).elim
  | snoc _ _ =>
    have := congrArg List.length hnil
    simp at this

/-! ### Non-PID-1 step preservation -/

private theorem enterSite_none_of_not_site_ctx {u : KernelState} {ctx : Machine.ThreadContext}
    (hsc : Control.scrubContext u = some ctx) (hns : isSitePC ctx.RIP.toNat = false) :
    enterSite u = none := by
  by_cases sel : Control.selected u
  · have heq : Machine.ThreadContext.capture u = ctx :=
      Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans hsc)
    rw [← heq] at hns
    exact enterSite_none_of_not_sitePC hns
  · exact enterSite_none_of_not_selected sel

private theorem enterSite_none_of_carries {u : KernelState} {task : Task} {entry : SyscallEntry}
    (found : u.external.task? pid1 = some task) (hc : Coverage.Carries task.phase entry) :
    enterSite u = none := by
  apply enterSite_none_of_not_selected
  intro sel
  exact no_carries_of_selected sel task entry found hc

private theorem drawSiteInv_of_nonPid1 (handlers : Pid1HandlerPremises)
    {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (ih : DrawSiteInv h s) :
    DrawSiteInv (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨hf, hkeep⟩ := nonPid1Frame_step handlers inv mi step notOwn
  have hcs : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, hkeep]; rfl
  refine ⟨?_, ?_, hcs ▸ ih.stackTail, ?_⟩
  · -- ctxOk
    intro ctx hsc
    rcases hf.visible ctx hsc with hold | ⟨old, entry, v, was, hc, rfl⟩
    · have prev := ih.ctxOk ctx hold
      refine ⟨fun hm => ?_, prev.2.1, prev.2.2.1, prev.2.2.2.1, prev.2.2.2.2.1, prev.2.2.2.2.2.1,
        fun hm hne => ?_, fun hm hne => ?_⟩
      · have hns : isSitePC ctx.RIP.toNat = false := by
          rcases hm with m | m | m
          · exact not_sitePC_of_inAttestLoop m
          · exact not_sitePC_of_inGetrandom m
          · exact not_sitePC_of_attestCaller m
        rw [siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_site_ctx hsc hns)]
        exact prev.1 hm
      · have hns := not_sitePC_of_sharedEdx hm
        rw [siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_site_ctx hsc hns)] at hne
        exact prev.2.2.2.2.2.2.1 hm hne
      · have hns := not_sitePC_of_sharedAx hm
        rw [siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_site_ctx hsc hns)] at hne
        exact prev.2.2.2.2.2.2.2 hm hne
    · have hmeas := Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 old was) hc
      obtain ⟨pc, hret, hregs, _, _⟩ := hmeas
      have hchk := List.all_eq_true.mp syscallPCs_ret_ok pc hregs.site
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      have hrip : (entry.complete v).RIP = BitVec.add pc 2 := hret
      rcases hchk with h157 | ⟨hnt, _⟩
      · have hret157 : entry.returnPoint.rip = 0x400157 := hret.trans h157
        have hsAtt : siteAt h s = .attest := ih.savedOk old entry was hc hret157
        have hns : isSitePC (entry.complete v).RIP.toNat = false := by
          rw [hrip, h157]; decide
        have huAtt : siteAt (h ++ [⟨s, d, u, es⟩]) u = .attest :=
          (siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_site_ctx hsc hns)).trans hsAtt
        exact ctxOk_of_getrandom_ret huAtt (hrip.trans h157)
      · exact ctxOk_of_not_tracked (hrip ▸ hnt)
  · -- savedOk
    intro task entry found hc hret
    obtain ⟨old, was, hcOld⟩ := hf.carries task entry found hc
    rw [siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_carries found hc)]
    exact ih.savedOk old entry was hcOld hret
  · -- stackHead
    rw [hcs]
    intro f tail hcsEq hcont
    obtain ⟨hsAtt, hcal, hcar⟩ := ih.stackHead f tail hcsEq hcont
    have hvisCal : ∀ ctx, Control.scrubContext u = some ctx → inDrawCallee ctx.RIP = true := by
      intro ctx hsc
      rcases hf.visible ctx hsc with hold | ⟨old, entry, v, was, hc, rfl⟩
      · exact hcal ctx hold
      · have h157 := hcar old entry was hc
        show inDrawCallee entry.returnPoint.rip = true
        rw [h157]; decide
    have hcarU : ∀ task entry, u.external.task? pid1 = some task →
        Coverage.Carries task.phase entry → entry.returnPoint.rip = 0x400157 := by
      intro task entry found hc
      obtain ⟨old, was, hcOld⟩ := hf.carries task entry found hc
      exact hcar old entry was hcOld
    have huNone : enterSite u = none := by
      by_cases sel : Control.selected u
      · have hsc := Control.activeContext sel.1 sel.2
        have hcalU := hvisCal _ hsc
        exact enterSite_none_of_not_sitePC (not_sitePC_of_inDrawCallee hcalU)
      · exact enterSite_none_of_not_selected sel
    exact ⟨(siteAt_snoc_of_none _ _ _ _ _ huNone).trans hsAtt, hvisCal, hcarU⟩

/-! ### Helper for non-switch, non-ret gate step `CtxOk` -/

private theorem capture_rip (s : KernelState) : (Machine.ThreadContext.capture s).RIP = s.RIP := rfl
private theorem capture_get (s : KernelState) (r : X86.Syntax.Reg) :
    (Machine.ThreadContext.capture s).get r = s.regValue r := rfl
private theorem capture_rflags (s : KernelState) :
    (Machine.ThreadContext.capture s).RFLAGS = s.RFLAGS := rfl

private theorem ctxOk_of_nonSwitchStep
    {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (hok : nonSwitchStepOk s.RIP u.RIP = true)
    (prev : CtxOk (siteAt h s) (Machine.ThreadContext.capture s)) :
    CtxOk (siteAt (h ++ [⟨s, .run i, u, es⟩]) u) (Machine.ThreadContext.capture u) := by
  have m := inv.endpoint.refined.machine
  unfold CtxOk at prev ⊢
  simp only [capture_rip, capture_get, capture_rflags] at prev ⊢
  unfold nonSwitchStepOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLoop, hGetr⟩, hAttC⟩, hNonAtt⟩, hReqR12⟩, h7d⟩, h80⟩, h83⟩, hShEdx⟩, hShAx⟩, _⟩, _⟩ := hok
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. inAttestLoop ∨ inGetrandom ∨ attestCallerPCs → siteAt = .attest
    intro hm
    have hns : isSitePC u.RIP.toNat = false := by
      rcases hm with h1 | h2 | h3
      · exact not_sitePC_of_inAttestLoop h1
      · exact not_sitePC_of_inGetrandom h2
      · exact not_sitePC_of_attestCaller h3
    rw [siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_sitePC hns)]
    rcases hm with h1 | h2 | h3
    · have hsLoop : inAttestLoop s.RIP = true := by
        rcases hLoop with hb | hs
        · rw [h1] at hb; cases hb
        · exact hs
      exact prev.1 (.inl hsLoop)
    · rcases hGetr with (hb | hs) | ⟨h453, _⟩
      · rw [h2] at hb; cases hb
      · exact prev.1 (.inr (.inl hs))
      · have hsLoop : inAttestLoop s.RIP = true := by rw [h453]; decide
        exact prev.1 (.inl hsLoop)
    · rcases hAttC with (hb | h32) | hsC
      · rw [List.contains_iff_mem.mpr h3] at hb; cases hb
      · rw [siteAt, enterSite_at_0x400d32 active h32]; rfl
      · exact prev.1 (.inr (.inr (List.contains_iff_mem.mp hsC)))
  · -- 2. nonAttestEdxPCs → edx ≠ 1
    intro hm
    have hmemC := List.contains_iff_mem.mpr hm
    rcases hNonAtt with
      ((((((((((hb | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩)
    · rw [hmemC] at hb; cases hb
    · exact step_400db6_edx m active h1 step
    · rw [row_keeps_rdx F400980P1.row400dbb m active h1 step]
      exact prev.2.1 (by rw [h1]; decide)
    · exact step_400e3e_edx m active h1 step
    · rw [row_keeps_rdx F400980P1.row400e43 m active h1 step]
      exact prev.2.1 (by rw [h1]; decide)
    · rw [step_400e97_edx m active h1 step]
      exact prev.2.2.1 (by rw [h1]; decide)
    · rw [row_keeps_rdx F400980P1.row400e9a m active h1 step]
      exact prev.2.1 (by rw [h1]; decide)
    · exact step_400ec3_edx m active h1 step
    · rw [row_keeps_rdx F400980P1.row400ec8 m active h1 step]
      exact prev.2.1 (by rw [h1]; decide)
    · exact step_400fc6_edx m active h1 step
    · rw [row_keeps_rdx F400980P2.row400fcb m active h1 step]
      exact prev.2.1 (by rw [h1]; decide)
  · -- 3. reqEndR12PCs → r12d ≠ 1
    intro hm
    have hmemC := List.contains_iff_mem.mpr hm
    rcases hReqR12 with (((hb | ⟨h1, h2⟩) | ⟨h1, _⟩) | ⟨h1, _⟩)
    · rw [hmemC] at hb; cases hb
    · obtain ⟨hzf, hr12⟩ := step_400e83_fall m active h1 step h2
      rw [hr12]
      exact prev.2.2.2.2.2.1 h1 hzf
    · rw [row_keeps_r12 F400980P1.row400e89 m active h1 step]
      exact prev.2.2.1 (by rw [h1]; decide)
    · rw [row_keeps_r12 F400980P1.row400e90 m active h1 step]
      exact prev.2.2.1 (by rw [h1]; decide)
  · -- 4. 0x400e7d → eax = r12d
    intro hm
    rcases h7d with hb | h1
    · simp [hm] at hb
    · exact step_400e7a_ax m active h1 step
  · -- 5. 0x400e80 → eax = r12d ||| 4
    intro hm
    rcases h80 with hb | h1
    · simp [hm] at hb
    · exact step_400e7d_ax m active h1 (prev.2.2.2.1 h1) step
  · -- 6. 0x400e83 → ZF = true → r12d ≠ 1
    intro hm
    rcases h83 with hb | h1
    · simp [hm] at hb
    · exact step_400e80_zf m active h1 (prev.2.2.2.2.1 h1) step
  · -- 7. sharedEdxPCs → site ≠ .attest → edx ≠ 1
    intro hm hne
    have hns := not_sitePC_of_sharedEdx hm
    rw [siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_sitePC hns)] at hne
    have hmemC := List.contains_iff_mem.mpr hm
    rcases hShEdx with (hb | ⟨_, hcallers⟩) | ⟨⟨_, hsMem⟩, hsNe⟩
    · rw [hmemC] at hb; cases hb
    · rcases hcallers with ((((h1 | h1) | h1) | h1) | h1) | h1
      · exact (hne (prev.1 (.inr (.inr (by rw [h1]; decide))))).elim
      · rw [directCall_keeps_rdx (pc := 0x400dbe) m active h1 step]
        exact prev.2.1 (by rw [h1]; decide)
      · rw [directCall_keeps_rdx (pc := 0x400e45) m active h1 step]
        exact prev.2.1 (by rw [h1]; decide)
      · rw [directCall_keeps_rdx (pc := 0x400e9d) m active h1 step]
        exact prev.2.1 (by rw [h1]; decide)
      · rw [directCall_keeps_rdx (pc := 0x400eca) m active h1 step]
        exact prev.2.1 (by rw [h1]; decide)
      · rw [directCall_keeps_rdx (pc := 0x400fce) m active h1 step]
        exact prev.2.1 (by rw [h1]; decide)
    · rw [shared_keeps_rdx m active (List.contains_iff_mem.mp hsMem) hsNe step]
      exact prev.2.2.2.2.2.2.1 (List.contains_iff_mem.mp hsMem) hne
  · -- 8. sharedAxPCs → site ≠ .attest → rax ≠ 0
    intro hm hne
    have hns := not_sitePC_of_sharedAx hm
    rw [siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_sitePC hns)] at hne
    have hmemC := List.contains_iff_mem.mpr hm
    rcases hShAx with (((hb | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩)
    · rw [hmemC] at hb; cases hb
    · exact step_4011b4_rax_ne0 m active h1 (prev.2.2.2.2.2.2.1 (by rw [h1]; decide) hne) step
    · obtain ⟨_, hregs, _⟩ := CallSetup.dispatcher_cmp_effect m active h1 step
      rw [hregs .rax]
      exact prev.2.2.2.2.2.2.2 (by rw [h1]; decide) hne
    · obtain ⟨_, hregs, _⟩ := CallSetup.dispatcher_ja_effect m active h1 step
      rw [hregs .rax]
      exact prev.2.2.2.2.2.2.2 (by rw [h1]; decide) hne

/-! ### Selected PID-1 instruction step (gate text + `LiveCrypto`) -/

private theorem selected_of_runRow {s u : KernelState} (sel : Control.selected s)
    (row : Pid1Phase.RunRow s u) : Control.selected u :=
  ⟨row.current.trans sel.1, row.task.symm ▸ sel.2⟩

private theorem stack_clean_of_not_callee {h : List Edge} {s : KernelState}
    (ih : DrawSiteInv h s) (active : Control.selected s) (hnot : inDrawCallee s.RIP = false) :
    ∀ g ∈ callStack h, g.continuation ∉ attestDrawConts := by
  intro g hg
  cases hcs : callStack h with
  | nil => rw [hcs] at hg; cases hg
  | cons f tail =>
    rw [hcs] at hg
    rcases List.mem_cons.mp hg with rfl | hmem
    · intro hcont
      have hcal := (ih.stackHead g tail hcs hcont).2.1 _ (Control.activeContext active.1 active.2)
      change inDrawCallee s.RIP = true at hcal
      rw [hnot] at hcal; cases hcal
    · exact ih.stackTail g (by rw [hcs]; exact hmem)

private theorem drawSiteInv_of_pid1Run {h s}
    (swBounds : Census.SwitchAt h s) (liveFrames : Receive.LiveFramesAt h s)
    (retAligned : Receive.Pid1RetAlignedAt h s)
    {w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (ih : DrawSiteInv h s) :
    DrawSiteInv (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have hPrevCtx := ih.ctxOk _ (Control.activeContext active.1 active.2)
  rcases m.control active with gate | live
  · -- Gate text instruction via `Census.All.stepSpec_of_reached`
    have hreached := gate_reached_of_gateInstruction gate
    obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached hreached
    have hspec := hspecFn inv active rfl step
    have hok := List.all_eq_true.mp allEntries_draw_ok (s.RIP, kind) hmem
    have hgateBounds : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by
      have := gate.location
      obtain ⟨loc, hloc, _⟩ := this
      unfold Control.locate at hloc
      cases hr : ReleasePC.reached s.RIP.toNat with
      | false => simp [hr, guard, Option.bind, bind] at hloc
      | true =>
        unfold ReleasePC.reached ReleasePC.entry at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        have hsz : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords).size ≤ 448 := by
          decide +kernel
        refine ⟨hr.1, Classical.byContradiction fun hge => ?_⟩
        have hnone : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords)[(s.RIP.toNat - 0x400000) / 64]? = none :=
          Array.getElem?_eq_none (by omega)
        have hbit := hr.2; rw [hnone] at hbit; simp at hbit
    have hnotCryptoS : inCrypto s.RIP = false := decide_eq_false (by omega)
    cases kind with
    | sys =>
      -- SYSCALL instruction
      obtain ⟨task, entry, hfound, hph, hiss, _, _⟩ := hspec
      dsimp only [entryDrawOk] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨hnotMem, hgetrSys⟩ := hok
      have hscU : Control.scrubContext u = none := no_scrub_of_syscall hfound hph
      have huNone : enterSite u = none := enterSite_none_of_carries hfound (.inl hph)
      have hnotOrd : ¬ Ordinary pid1 s i u := by
        intro ord
        obtain ⟨ref, _, hrun⟩ := ord
        have hkept := Coverage.Kept.attempt ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i ref (.inl hrun)
        obtain ⟨old, was, hpk⟩ := hkept.saved task hfound
        rw [hph] at hpk
        have hu : old.phase.isUser = true := by simpa [was] using active.2
        have huser : old.phase = .user := phase_eq_user_of_isUser hu
        rcases hpk with h | ⟨_, h⟩ <;> (rw [huser] at h; cases h)
      have hkeep : stackChange ⟨s, .run i, u, es⟩ = .keep := by
        unfold stackChange
        dsimp only
        split
        · rename_i hc; exact (hnotOrd hc.2).elim
        · rfl
      have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
        rw [callStack_snoc, hkeep]; rfl
      refine ⟨fun ctx hsc => (by rw [hscU] at hsc; cases hsc), ?_, hcs ▸ ih.stackTail, ?_⟩
      · intro t' e' ht' hc' hret157
        cases Option.some.inj (hfound.symm.trans ht')
        have heqE : e' = entry := by
          rcases hc' with h1 | ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [hph] at h1
          · exact Task.Phase.syscall.inj h1.symm
          · cases h1
          · cases h1
        subst heqE
        have hs155 : s.RIP = 0x400155 := by
          have hadd := congrArg (fun x : BitVec 64 => x - 2) (hiss.ret.symm.trans hret157)
          change (s.RIP + 2) - 2 = 0x400157 - 2 at hadd
          rw [BitVec.add_sub_cancel] at hadd
          exact hadd
        have hsGetr : inGetrandom s.RIP = true := by rw [hs155]; decide
        rw [siteAt_snoc_of_none _ _ _ _ _ huNone]
        exact hPrevCtx.1 (.inr (.inl hsGetr))
      · rw [hcs]
        intro f tail hcsEq hcont
        obtain ⟨hsAtt, hcal, _⟩ := ih.stackHead f tail hcsEq hcont
        have hcalS : inDrawCallee s.RIP = true := hcal _ (Control.activeContext active.1 active.2)
        unfold inDrawCallee at hcalS
        simp only [hnotCryptoS, hnotMem, Bool.or_false] at hcalS
        rw [hcalS] at hgetrSys
        have hs155 : s.RIP = 0x400155 := beq_iff_eq.mp (by simpa using hgetrSys)
        refine ⟨(siteAt_snoc_of_none _ _ _ _ _ huNone).trans hsAtt,
          fun ctx hsc => (by rw [hscU] at hsc; cases hsc), ?_⟩
        intro t' e' ht' hc'
        cases Option.some.inj (hfound.symm.trans ht')
        have heqE : e' = entry := by
          rcases hc' with h1 | ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [hph] at h1
          · exact Task.Phase.syscall.inj h1.symm
          · cases h1
          · cases h1
        subst heqE
        rw [hiss.ret, hs155]; rfl
    | ord se np =>
      obtain ⟨hrow, hse, hnp⟩ := hspec
      have selU := selected_of_runRow active hrow
      have hscU := Control.activeContext selU.1 selU.2
      dsimp only [entryDrawOk] at hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hseOk, hnpOk⟩ := hok
      -- Helper to build `DrawSiteInv` once we have `CtxOk`, `stackTail`, `stackHead`
      have mkOrd :
          CtxOk (siteAt (h ++ [⟨s, .run i, u, es⟩]) u) (Machine.ThreadContext.capture u) →
          (∀ f ∈ (callStack (h ++ [⟨s, .run i, u, es⟩])).tail, f.continuation ∉ attestDrawConts) →
          (∀ f tail, callStack (h ++ [⟨s, .run i, u, es⟩]) = f :: tail → f.continuation ∈ attestDrawConts →
            siteAt (h ++ [⟨s, .run i, u, es⟩]) u = .attest ∧ inDrawCallee u.RIP = true) →
          DrawSiteInv (h ++ [⟨s, .run i, u, es⟩]) u := by
        intro hctxU htailU hheadU
        refine ⟨fun ctx hsc => ?_, fun t e ht hc => (no_carries_of_selected selU t e ht hc).elim,
          htailU, fun f tail hcsEq hcont => ?_⟩
        · cases Option.some.inj (hscU.symm.trans hsc)
          exact hctxU
        · obtain ⟨hsiteU, hcalU⟩ := hheadU f tail hcsEq hcont
          exact ⟨hsiteU, fun ctx hsc => by cases Option.some.inj (hscU.symm.trans hsc); exact hcalU,
            fun t e ht hc => (no_carries_of_selected selU t e ht hc).elim⟩
      -- Helper for stack preservation when `nonSwitchStepOk s.RIP u.RIP = true` and `se ≠ .retPop`
      have stackOfNonSwitch :
          (se != .retPop) = true → nonSwitchStepOk s.RIP u.RIP = true →
          (∀ f ∈ (callStack (h ++ [⟨s, .run i, u, es⟩])).tail, f.continuation ∉ attestDrawConts) ∧
          (∀ f tail, callStack (h ++ [⟨s, .run i, u, es⟩]) = f :: tail → f.continuation ∈ attestDrawConts →
            siteAt (h ++ [⟨s, .run i, u, es⟩]) u = .attest ∧ inDrawCallee u.RIP = true) := by
        intro hnotPop hnsStep
        have hgm : (!inGetrandom s.RIP || inGetrandom u.RIP) = true ∧
            (!inMemcpy s.RIP || inMemcpy u.RIP) = true := by
          unfold nonSwitchStepOk at hnsStep
          simp only [Bool.and_eq_true] at hnsStep
          exact ⟨hnsStep.1.2, hnsStep.2⟩
        cases se with
        | retPop => simp at hnotPop
        | keep | add _ | setConst _ | fromR12 =>
          have hkeep : stackChange ⟨s, .run i, u, es⟩ = .keep := hse.2
          have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
            rw [callStack_snoc, hkeep]; rfl
          refine ⟨hcs ▸ ih.stackTail, ?_⟩
          rw [hcs]
          intro f tail hcsEq hcont
          obtain ⟨hsAtt, hcal, _⟩ := ih.stackHead f tail hcsEq hcont
          have hcalS : inDrawCallee s.RIP = true := hcal _ (Control.activeContext active.1 active.2)
          unfold inDrawCallee at hcalS
          simp only [hnotCryptoS, Bool.or_false, Bool.or_eq_true] at hcalS
          have hcalU : inDrawCallee u.RIP = true := by
            unfold inDrawCallee
            rcases hcalS with hg | hm
            · have := hgm.1; rw [hg] at this; simp at this; simp [this]
            · have := hgm.2; rw [hm] at this; simp at this; simp [this]
          exact ⟨(siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_sitePC (not_sitePC_of_inDrawCallee hcalU))).trans hsAtt, hcalU⟩
        | retireConst _ =>
          have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = [] := by
            rw [callStack_snoc, hse.2]; rfl
          exact ⟨by simp [hcs], fun _ _ hEq => by rw [hcs] at hEq; cases hEq⟩
        | callPush len =>
          dsimp only at hseOk
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hseOk
          obtain ⟨⟨hng, hnm⟩, hpushOk⟩ := hseOk
          have hnotCalS : inDrawCallee s.RIP = false := by
            simp [inDrawCallee, hng, hnm, hnotCryptoS]
          have hclean := stack_clean_of_not_callee ih active hnotCalS
          have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, es⟩, len⟩ :: callStack h := by
            rw [callStack_snoc, hse.2]; rfl
          refine ⟨fun g hg => hclean g (by rw [hcs] at hg; exact hg), ?_⟩
          rw [hcs]
          intro f tail hEq hcont
          obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
          change BitVec.add s.RIP (BitVec.ofNat 64 len) ∈ attestDrawConts at hcont
          have hcontC : attestDrawConts.contains (BitVec.add s.RIP (BitVec.ofNat 64 len)) = true :=
            List.contains_iff_mem.mpr hcont
          simp only [hcontC, ↓reduceIte, Bool.and_eq_true] at hpushOk
          obtain ⟨hsLoop, htgtCal⟩ := hpushOk
          have hcalU : inDrawCallee u.RIP = true := by
            cases np with
            | callDirect t => exact hnp.1 ▸ htgtCal
            | callIndirect t => exact hnp.1 ▸ htgtCal
            | _ => cases htgtCal
          have hsAtt : siteAt h s = .attest := hPrevCtx.1 (.inl hsLoop)
          exact ⟨(siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_sitePC (not_sitePC_of_inDrawCallee hcalU))).trans hsAtt, hcalU⟩
      -- Case split on `np`
      cases np with
      | fall nxt =>
        simp only [Bool.and_eq_true] at hnpOk
        have hns := hnp.1 ▸ hnpOk.2
        have ⟨htailU, hheadU⟩ := stackOfNonSwitch hnpOk.1 hns
        exact mkOrd (ctxOk_of_nonSwitchStep inv active step hns hPrevCtx) htailU hheadU
      | branch tgt fallOpt =>
        cases fallOpt with
        | none =>
          simp only [Bool.and_eq_true] at hnpOk
          rcases hnp.2.2.2.2 with hrip | ⟨_, hbad, _, _⟩
          · have hns := hrip ▸ hnpOk.2
            have ⟨htailU, hheadU⟩ := stackOfNonSwitch hnpOk.1 hns
            exact mkOrd (ctxOk_of_nonSwitchStep inv active step hns hPrevCtx) htailU hheadU
          · cases hbad
        | some fl =>
          simp only [Bool.and_eq_true] at hnpOk
          rcases hnp.2.2.2.2 with hrip | ⟨f, hf, hrip, _⟩
          · have hns := hrip ▸ hnpOk.1.2
            have ⟨htailU, hheadU⟩ := stackOfNonSwitch hnpOk.1.1 hns
            exact mkOrd (ctxOk_of_nonSwitchStep inv active step hns hPrevCtx) htailU hheadU
          · cases Option.some.inj hf
            have hns := hrip ▸ hnpOk.2
            have ⟨htailU, hheadU⟩ := stackOfNonSwitch hnpOk.1.1 hns
            exact mkOrd (ctxOk_of_nonSwitchStep inv active step hns hPrevCtx) htailU hheadU
      | callDirect tgt =>
        simp only [Bool.and_eq_true] at hnpOk
        have hns := hnp.1 ▸ hnpOk.2
        have ⟨htailU, hheadU⟩ := stackOfNonSwitch hnpOk.1 hns
        exact mkOrd (ctxOk_of_nonSwitchStep inv active step hns hPrevCtx) htailU hheadU
      | callIndirect tgt =>
        simp only [Bool.and_eq_true] at hnpOk
        have hns := hnp.1 ▸ hnpOk.2
        have ⟨htailU, hheadU⟩ := stackOfNonSwitch hnpOk.1 hns
        exact mkOrd (ctxOk_of_nonSwitchStep inv active step hns hPrevCtx) htailU hheadU
      | rep fl =>
        simp only [Bool.and_eq_true] at hnpOk
        rcases hnp.2.2.2 with hrip | hrip
        · have hns : nonSwitchStepOk s.RIP u.RIP = true := by rw [hrip]; exact hnpOk.1.2
          have ⟨htailU, hheadU⟩ := stackOfNonSwitch hnpOk.1.1 hns
          exact mkOrd (ctxOk_of_nonSwitchStep inv active step hns hPrevCtx) htailU hheadU
        · have hns := hrip ▸ hnpOk.2
          have ⟨htailU, hheadU⟩ := stackOfNonSwitch hnpOk.1.1 hns
          exact mkOrd (ctxOk_of_nonSwitchStep inv active step hns hPrevCtx) htailU hheadU
      | switch j =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnpOk
        obtain ⟨⟨hseEq, hng⟩, hnm⟩ := hnpOk
        subst hseEq
        have hnotCalS : inDrawCallee s.RIP = false := by
          simp [inDrawCallee, hng, hnm, hnotCryptoS]
        have hclean := stack_clean_of_not_callee ih active hnotCalS
        have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
          rw [callStack_snoc, hse.2]; rfl
        obtain ⟨hripJ, hbound⟩ := hnp
        have hlt : (j.index s).toNat < j.count := swBounds inv active j hripJ
        have htgt : u.RIP = rodataTarget (j.offset + 8 * (j.index s).toNat) := (hbound hlt).1
        have hjMem : j ∈ ([GateJumpTable.mainOp, .mainTag, .mainPhase, .phase, .panicFormat] : List GateJumpTable) := by
          cases j <;> simp
        have htbl := List.all_eq_true.mp (List.all_eq_true.mp switchTables_ok j hjMem)
          (j.index s).toNat (List.mem_range.mpr hlt)
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at htbl
        apply mkOrd
        · rcases htbl with hph0 | hnt
          · cases j with
            | phase =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hph0
              obtain ⟨hk0, hu3fd⟩ := hph0
              have hrax0 : s.regValue .rax = 0 := BitVec.toNat_inj.mp hk0
              have hsAtt : siteAt h s = .attest := by
                apply Classical.byContradiction
                intro hne
                exact hPrevCtx.2.2.2.2.2.2.2 (by rw [capture_rip, hripJ]; decide) hne hrax0
              have huEq : u.RIP = 0x4013fd := htgt.trans hu3fd
              have hns : isSitePC u.RIP.toNat = false := by rw [huEq]; decide
              have huAtt : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = .attest :=
                (siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_sitePC hns)).trans hsAtt
              exact ctxOk_of_attest_entry huAtt (by rw [capture_rip]; exact huEq)
            | _ => cases hph0
          · exact ctxOk_of_not_tracked (by rw [capture_rip, htgt]; exact hnt)
        · exact hcs ▸ ih.stackTail
        · rw [hcs]
          intro f tail hcsEq hcont
          exact (hclean f (hcsEq ▸ List.mem_cons_self) hcont).elim
      | ret =>
        have hseEq : se = .retPop := beq_iff_eq.mp hnpOk
        subst hseEq
        obtain ⟨hretSucc, htopRip⟩ := hnp
        obtain ⟨f, tail, hcsS, hrsp⟩ := retAligned inv active hretSucc.1 hretSucc.2.1 hretSucc.2.2
        have hmemF : f ∈ callStack h := hcsS ▸ List.mem_cons_self
        have htop : stackTop s = f.continuation := (liveFrames inv f hmemF).stackTop_eq active hrsp
        have huRip : u.RIP = f.continuation := htopRip.trans htop
        have hcsU : callStack (h ++ [⟨s, .run i, u, es⟩]) = tail := by
          rw [callStack_snoc, hse.2, hcsS]; rfl
        have htailClean : ∀ g ∈ tail, g.continuation ∉ attestDrawConts := fun g hg =>
          ih.stackTail g (by rw [hcsS]; exact hg)
        obtain ⟨_, _, _, _, _, hlen⟩ := callStack_origin hmemF
        obtain ⟨row, listed, atRow, size⟩ := CallSetup.gateCallSite_of_length hlen
        have hchk := List.all_eq_true.mp gateCallSites_cont_ok row listed
        have hcontEq : f.continuation = BitVec.add row.pc (BitVec.ofNat 64 row.form.length) := by
          unfold CallFrame.continuation; rw [atRow, ← size]
        rw [← hcontEq] at hchk
        apply mkOrd
        · by_cases hcont : f.continuation ∈ attestDrawConts
          · have hsAtt : siteAt h s = .attest := (ih.stackHead f tail hcsS hcont).1
            have hloop : inAttestLoop u.RIP = true := huRip ▸ attestDrawConts_in_attestLoop hcont
            have huAtt : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = .attest :=
              (siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_sitePC (not_sitePC_of_inAttestLoop hloop))).trans hsAtt
            exact ctxOk_of_inAttestLoop_only huAtt (by rw [capture_rip, huRip]; exact hcont)
          · have hfc : attestDrawConts.contains f.continuation = false := by
              cases hc : attestDrawConts.contains f.continuation with
              | false => rfl
              | true => exact (hcont (List.contains_iff_mem.mp hc)).elim
            simp only [hfc, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hchk
            exact ctxOk_of_not_tracked (by rw [capture_rip, huRip]; exact hchk)
        · rw [hcsU]
          intro g hg
          cases tail with
          | nil => cases hg
          | cons _ _ => exact htailClean g (List.mem_cons_of_mem _ hg)
        · rw [hcsU]
          intro g t' hEq hcont
          exact (htailClean g (hEq ▸ List.mem_cons_self) hcont).elim
  · -- Inside `Control.LiveCrypto h s`
    obtain ⟨_, rfl, selU, hstk⟩ := LiveCryptoDF.liveCrypto_step_stack inv live active step
    have hscU := Control.activeContext selU.1 selU.2
    rcases hstk with ⟨_, houtU, hkeep⟩ |
        ⟨pre, ce, suffix, im, ret, hsplit, call, hcsH, hcontEq, _, huRip, _, _, _, hretHi, hpop⟩
    · -- Stays in `LiveCrypto` (`inCrypto u.RIP = true`)
      have hcs : callStack (h ++ [⟨s, .run i, u, []⟩]) = callStack h := by
        rw [callStack_snoc, hkeep]; rfl
      have hcryU : inCrypto u.RIP = true := decide_eq_true houtU
      have hcalU : inDrawCallee u.RIP = true := by simp [inDrawCallee, hcryU]
      have huNone : enterSite u = none := enterSite_none_of_not_sitePC (not_sitePC_of_inCrypto hcryU)
      refine ⟨fun ctx hsc => ?_, fun t e ht hc => (no_carries_of_selected selU t e ht hc).elim,
        hcs ▸ ih.stackTail, ?_⟩
      · cases Option.some.inj (hscU.symm.trans hsc)
        exact ctxOk_of_not_tracked (not_tracked_of_inCrypto hcryU)
      · rw [hcs]
        intro f tail hcsEq hcont
        obtain ⟨hsAtt, _, _⟩ := ih.stackHead f tail hcsEq hcont
        exact ⟨(siteAt_snoc_of_none _ _ _ _ _ huNone).trans hsAtt,
          fun ctx hsc => by cases Option.some.inj (hscU.symm.trans hsc); exact hcalU,
          fun t e ht hc => (no_carries_of_selected selU t e ht hc).elim⟩
    · -- Returns from `LiveCrypto` to gate continuation `ret = (⟨ce, 5⟩).continuation`
      have hcsU : callStack (h ++ [⟨s, .run i, u, []⟩]) = callStack pre := by
        rw [callStack_snoc, hpop, hcsH]; rfl
      have htailClean : ∀ g ∈ callStack pre, g.continuation ∉ attestDrawConts := fun g hg =>
        ih.stackTail g (by rw [hcsH]; exact hg)
      have hchk := List.all_eq_true.mp cryptoCalls_cont_ok _ call.call
      dsimp only at hchk
      have huEqCont : u.RIP = (⟨ce, 5⟩ : CallFrame).continuation := huRip.trans hcontEq.symm
      refine ⟨fun ctx hsc => ?_, fun t e ht hc => (no_carries_of_selected selU t e ht hc).elim, ?_, ?_⟩
      · cases Option.some.inj (hscU.symm.trans hsc)
        by_cases hcont : (⟨ce, 5⟩ : CallFrame).continuation ∈ attestDrawConts
        · have hsAtt : siteAt h s = .attest := (ih.stackHead ⟨ce, 5⟩ (callStack pre) hcsH hcont).1
          have hloop : inAttestLoop u.RIP = true := huEqCont ▸ attestDrawConts_in_attestLoop hcont
          have huAtt : siteAt (h ++ [⟨s, .run i, u, []⟩]) u = .attest :=
            (siteAt_snoc_of_none _ _ _ _ _ (enterSite_none_of_not_sitePC (not_sitePC_of_inAttestLoop hloop))).trans hsAtt
          exact ctxOk_of_inAttestLoop_only huAtt (by rw [capture_rip, huEqCont]; exact hcont)
        · have hfc : attestDrawConts.contains (BitVec.ofNat 64 ret) = false := by
            cases hc : attestDrawConts.contains (BitVec.ofNat 64 ret) with
            | false => rfl
            | true =>
              exact (hcont (hcontEq ▸ List.contains_iff_mem.mp hc)).elim
          simp only [hfc, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hchk
          exact ctxOk_of_not_tracked (by rw [capture_rip, huRip]; exact hchk)
      · rw [hcsU]
        intro g hg
        cases hpre : callStack pre with
        | nil => rw [hpre] at hg; cases hg
        | cons _ _ =>
          rw [hpre] at hg
          exact htailClean g (by rw [hpre]; exact List.mem_cons_of_mem _ hg)
      · rw [hcsU]
        intro g t' hEq hcont
        exact (htailClean g (hEq ▸ List.mem_cons_self) hcont).elim

/-! ### Full forward induction -/

theorem drawSiteInv_of_inv
    (handlers : Pid1HandlerPremises) (machine : ReachedMachineInv)
    (cov : CallSetup.GateTransferCoverage) (visibleKept : Pid1VisibleKept)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {h s w} (inv : Invariant installed h s w) :
    DrawSiteInv h s := by
  have swBounds : SwitchBounds := switchBounds_of_coverage cov visibleKept machine
  have go : ∀ n {h s w}, h.length = n → Invariant installed h s w → DrawSiteInv h s := by
    intro n
    induction n with
    | zero =>
      intro h s w hlen inv'
      have hnil : h = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact drawSiteInv_boot inv'
    | succ m ih =>
      intro h s w hlen inv'
      cases hreach : inv'.reached with
      | boot _ _ => simp at hlen
      | @snoc h' s0 d _ es _ step =>
        obtain ⟨w0, snap⟩ := inv'.prefix h'.length ⟨s0, d, s, es⟩ (by simp)
        have invPrev : Invariant installed h' s0 w0 := by simpa using snap
        have ihPrev : DrawSiteInv h' s0 := ih (by simpa using hlen) invPrev
        by_cases hown : ∃ i, d = .run i ∧ Control.selected s0
        · obtain ⟨i, rfl, sel⟩ := hown
          exact drawSiteInv_of_pid1Run (by intro _ inv; exact swBounds inv)
            (by intro _ inv; exact liveFrames inv) (by intro _ inv; exact retAligned inv)
            invPrev sel step ihPrev
        · exact drawSiteInv_of_nonPid1 handlers invPrev (machine invPrev) step
            (fun i eq sel => hown ⟨i, eq, sel⟩) ihPrev
  exact go h.length rfl inv

/-- `drawSiteInv_of_inv` on a prefix-closed family `Q` of states that supplies, at each of its
states, the machine invariant and the three stack facts of that state (the jump-table bounds,
the live frames and the RET alignment). With `Q := SourceFacts` it needs no reached-state
premise. -/
theorem drawSiteInv_when (handlers : Pid1HandlerPremises) {Q : List Edge → KernelState → Prop}
    (cut : ∀ {h s pre x tail}, Q h s → h = pre ++ x :: tail → Q pre x.before)
    (machine : ∀ {h s}, Q h s → MachineInv s)
    (switch : ∀ {h s}, Q h s → Census.SwitchAt h s)
    (liveFrames : ∀ {h s}, Q h s → Receive.LiveFramesAt h s)
    (retAligned : ∀ {h s}, Q h s → Receive.Pid1RetAlignedAt h s)
    {h s w} (q : Q h s) (inv : Invariant installed h s w) : DrawSiteInv h s := by
  have go : ∀ n {h s w}, h.length = n → Q h s → Invariant installed h s w → DrawSiteInv h s := by
    intro n
    induction n with
    | zero =>
      intro h s w hlen _ inv'
      have hnil : h = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact drawSiteInv_boot inv'
    | succ m ih =>
      intro h s w hlen q' inv'
      cases hreach : inv'.reached with
      | boot _ _ => simp at hlen
      | @snoc h' s0 d _ es _ step =>
        obtain ⟨w0, snap⟩ := inv'.prefix h'.length ⟨s0, d, s, es⟩ (by simp)
        have invPrev : Invariant installed h' s0 w0 := by simpa using snap
        have qPrev : Q h' s0 := cut (x := ⟨s0, d, s, es⟩) (tail := []) q' rfl
        have ihPrev : DrawSiteInv h' s0 := ih (by simpa using hlen) qPrev invPrev
        by_cases hown : ∃ i, d = .run i ∧ Control.selected s0
        · obtain ⟨i, rfl, sel⟩ := hown
          exact drawSiteInv_of_pid1Run (switch qPrev) (liveFrames qPrev) (retAligned qPrev)
            invPrev sel step ihPrev
        · exact drawSiteInv_of_nonPid1 handlers invPrev (machine qPrev) step
            (fun i eq sel => hown ⟨i, eq, sel⟩) ihPrev
  exact go h.length rfl q inv

/-! ## 5. Sub-goal B: `attest_getrandom_site` and `attest_no_early_draw` -/

/-- Every accepted PID-1 `getrandom` (`nr = 318`) completion occurs while `siteAt h s = .attest`. -/
theorem attest_getrandom_site
    (handlers : Pid1HandlerPremises) (machine : ReachedMachineInv)
    (cov : CallSetup.GateTransferCoverage) (visibleKept : Pid1VisibleKept)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {h s w d u es c} (inv : Invariant installed h s w)
    (call : (Edge.mk s d u es).call = some c) (parent : c.tid = pid1) (draw : c.nr = 318) :
    siteAt h s = .attest := by
  have dsi := drawSiteInv_of_inv handlers machine cov visibleKept liveFrames retAligned inv
  have mi := machine inv
  cases hd : d with
  | reply answers =>
    rw [hd] at call
    obtain ⟨ref, _, num, _, _⟩ := Contracts.Attempt.call_reply rfl call
    obtain ⟨lookup, phase, _⟩ := Contracts.Attempt.ref_task ref
    have found : s.external.task? pid1 = some ref.task := parent ▸ lookup
    have meas : Coverage.MeasuredEntry ref.entry := by
      have h := mi.pid1Ctx.2 ref.task found
      rw [phase] at h
      exact h
    have hret := Contracts.Wire.attest_return_pc meas (num.symm.trans draw) (.inr rfl)
    exact dsi.savedOk ref.task ref.entry found (.inl phase) hret
  | resume tid answers =>
    rw [hd] at call
    obtain ⟨htid, task, entry, wait, lookup, blocked, num, _, _⟩ :=
      Contracts.Attempt.call_resume rfl call
    have htp : tid = pid1 := htid.symm.trans parent
    subst htp
    have meas : Coverage.MeasuredEntry entry := by
      have h := mi.pid1Ctx.2 task lookup
      rw [blocked] at h
      exact h.1
    have hret := Contracts.Wire.attest_return_pc meas (num.symm.trans draw) (.inr rfl)
    exact dsi.savedOk task entry lookup (.inr (.inl ⟨wait, blocked⟩)) hret
  | _ =>
    rw [hd] at call
    cases call

private theorem call_actor_eq {s d u es c} (call : (Edge.mk s d u es).call = some c) :
    actor s d = some c.tid := by
  cases hd : d with
  | reply answers =>
    rw [hd] at call
    obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply rfl call
    exact ref.selected
  | resume tid answers =>
    rw [hd] at call
    obtain ⟨htid, _⟩ := Contracts.Attempt.call_resume rfl call
    simp [actor, htid]
  | _ =>
    rw [hd] at call
    cases call

private theorem call_network_false {s d u es c} (call : (Edge.mk s d u es).call = some c) :
    NetworkDecision d = false := by
  cases d <;> first | rfl | cases call

/-- Sub-goal B: if every strict prefix of `pre` has monitor class `.attest`, then
`pre` contains zero observed `getrandom` draws (`(rxAt installed pre).draws = []`). -/
theorem attest_no_early_draw
    (census : AttestSiteSteps MachineInv) (phase : AttestReturnPhase MachineInv)
    (handlers : Pid1HandlerPremises) (machine : ReachedMachineInv)
    (cov : CallSetup.GateTransferCoverage) (visibleKept : Pid1VisibleKept)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {h pre later s w} (inv : Invariant installed h s w) (split : h = pre ++ later)
    (allAttest : ∀ j, j < pre.length →
      Contracts.Reply.cls (monAt installed (pre.take j)).session.phase = .attest) :
    (rxAt installed pre).draws = [] := by
  rw [rxAt_draws_eq]
  cases hfm : pre.filterMap rxDraw with
  | nil => rfl
  | cons b bs =>
    exfalso
    have hmemB : b ∈ pre.filterMap rxDraw := by rw [hfm]; exact List.mem_cons_self
    obtain ⟨e, hePre, hrx⟩ := List.mem_filterMap.mp hmemB
    obtain ⟨pre1, pre2, hpreSplit⟩ := List.append_of_mem hePre
    have hsplitFull : h = pre1 ++ e :: (pre2 ++ later) := by
      rw [split, hpreSplit, List.append_assoc, List.cons_append]
    obtain ⟨w1, snap1⟩ := inv.prefix pre1.length e (by rw [hsplitFull]; simp)
    have inv1 : Invariant installed pre1 e.before w1 := by
      simpa [hsplitFull] using snap1
    have step1 : Engine.step P e.before e.decision = .next e.after e.events :=
      (last_segment (pre := pre1) (e := e) (hsplitFull ▸ inv.reached)).1
    -- Extract the PID-1 `nr = 318` call from `rxDraw e = some b`
    obtain ⟨c, hcall, htid, hnr, hretBytes⟩ :
        ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 318 ∧
          returnedBytes e c c.args.arg1 = some b := by
      unfold rxDraw at hrx
      cases hc : e.call with
      | none => simp [hc] at hrx
      | some c =>
        rw [hc] at hrx
        simp only [Option.bind_eq_bind, Option.bind_some] at hrx
        by_cases g : (c.tid == pid1 && c.nr == 318) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at g
          simp only [g, beq_self_eq_true, Bool.and_self, guard, ite_true, Option.pure_def,
            Option.bind_some] at hrx
          exact ⟨c, rfl, g.1, g.2, hrx⟩
        · simp [g, guard, failure, Alternative.failure] at hrx
    rcases e with ⟨s0, d0, u0, es0⟩
    change Engine.step P s0 d0 = .next u0 es0 at step1
    have hsite0 : siteAt pre1 s0 = .attest :=
      attest_getrandom_site handlers machine cov visibleKept liveFrames retAligned inv1 hcall htid hnr
    have hact0 : actor s0 d0 = some pid1 := htid ▸ call_actor_eq hcall
    have hgate0 : gateSite pre1 s0 d0 = .attest := by
      simp [gateSite, hact0, hsite0]
    have hnet0 : NetworkDecision d0 = false := call_network_false hcall
    have hturn0 : engineTurn s0 d0 = false := by
      simp [engineTurn, hact0]
    have hempty0 : es0 = [] := (census inv1 (machine inv1) hnet0 hturn0 hgate0 step1).1
    have hemit0 : Emitting pre1 s0 d0 := by
      unfold Emitting
      rw [step1]
      intro hno
      have hrxEq := congrArg Received.draws hno.2.2.1
      rw [rxAt_draws_eq, rxAt_draws_eq, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, hrx] at hrxEq
      have hlen := congrArg List.length hrxEq
      simp at hlen
    have edge0 : AttestReturnEdge MachineInv pre1 s0 w1 d0 u0 es0 c :=
      ⟨inv1, machine inv1, hnet0, hturn0, hgate0, step1, hemit0, hcall, .inr hnr, hempty0⟩
    have hph0 := phase edge0
    have hlt1 : pre1.length < pre.length := by rw [hpreSplit]; simp
    have htake1 : pre.take pre1.length = pre1 := by rw [hpreSplit]; simp
    have hatt1 : Contracts.Reply.cls (monAt installed pre1).session.phase = .attest :=
      htake1 ▸ allAttest pre1.length hlt1
    rcases hph0 with ⟨k, hp⟩ | ⟨nonce, n, hp⟩ <;> (rw [hp] at hatt1; cases hatt1)

end AttestDrawSite

end ProvableZdr.Gate.Proof

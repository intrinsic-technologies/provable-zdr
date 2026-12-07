import ProvableZdr.Gate.Proof.Sub.CryptoLate.Registers
import ProvableZdr.Gate.Contracts.CallSetup.ExpandNoncePointers
import ProvableZdr.Gate.Contracts.CallSetup.AssignmentRule
import ProvableZdr.Gate.Census.Rows.F4011a0P08
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Census.Rows.F4011a0P12
import ProvableZdr.Gate.Census.Rows.F4011a0P13
import ProvableZdr.Gate.Census.Rows.F4011a0P14
import ProvableZdr.Gate.Census.Rows.F4011a0P15
import ProvableZdr.Gate.Census.Rows.F4011a0P16
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple

/-! # The saved expand pointers

Six of the seven saved pointer sources of `ExpandSavedPointers` hold a frame
address set by an earlier LEA, across one or more crypto CALLs. Each is a
register region (`region_register`). The R15 source at 0x403599 also crosses
three memcpy CALLs and is a separate premise here. -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CryptoBridge Census CallSetup
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem RegionHolds.selected {R : List Nat} {F : Nat → Machine.ThreadContext → Prop} {s : KernelState}
    (holds : RegionHolds R F s) (sel : Control.selected s) (mem : s.RIP.toNat ∈ R) :
    F s.RIP.toNat (Machine.ThreadContext.capture s) :=
  holds _ (Control.activeContext sel.1 sel.2) mem

/-- An entry LEA of a frame address in the dispatcher phase. -/
theorem lea_enter (row : AssignmentRule) (off : Nat) (source : row.source = .stack off)
    (phase : 0x4011b1 ≤ row.pc ∧ row.pc ≤ 0x4057e4) {h s w i u es} (inv : Invariant installed h s w)
    (act : Control.selected s) (pc : s.RIP.toNat = row.pc) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue row.dest = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 off := by
  obtain ⟨_,regs⟩ := row.run inv.endpoint.refined.machine act pc step
  have stack : s.regValue .rsp = (0x4479d0 : BitVec 64) := BitVec.toNat_inj.mp
    (inv.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext act.1 act.2) (.inl
      (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [pc]; exact phase)))
  simpa [source,RegisterSource.value,stack] using regs row.dest

private def lea140r14a : AssignmentRule :=
  gate_assignment 0x4034d9, 8, .r14, .stack 0x140,
    (lea_r64_effect_step _ 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide))

private def lea140r14b : AssignmentRule :=
  gate_assignment 0x4042c1, 8, .r14, .stack 0x140,
    (lea_r64_effect_step _ 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide))

private def lea140r15 : AssignmentRule :=
  gate_assignment 0x404769, 8, .r15, .stack 0x140,
    (lea_r64_effect_step _ 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide))

private def lea160r12 : AssignmentRule :=
  gate_assignment 0x40477b, 8, .r12, .stack 0x160,
    (lea_r64_effect_step _ 0x4c (by decide) 4 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x4c (by decide) 4 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide))

def lea20r14a : AssignmentRule :=
  gate_assignment 0x4043c0, 5, .r14, .stack 0x20,
    (lea_r64_effect_step _ 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide))

def lea20r14b : AssignmentRule :=
  gate_assignment 0x404b58, 5, .r14, .stack 0x20,
    (lea_r64_effect_step _ 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide))

private def movRaxR15 : AssignmentRule :=
  gate_assignment 0x4048a8, 3, .rax, .copy .r15,
    (mov_r64_r64_effect_step _ 0x4c 0xf8 (by decide) (by decide)),
    (mov_r64_r64_effect_exact _ 0x4c 0xf8 (by decide) (by decide))


/-! ### Region `r1` -/

def r1PCs : List Nat := [
  0x4034e1, 0x4034e6, 0x4034e8, 0x4034eb, 0x4034ee, 0x4034f3, 0x4034fb, 0x403503,
  0x40350b, 0x403513, 0x40351b, 0x403523, 0x40352b, 0x403533, 0x40353d]

private noncomputable def r1Keeps : List FastEffectSite := [
  F4011a0P08.row4034e1, F4011a0P08.row4034e6, F4011a0P08.row4034e8, F4011a0P08.row4034eb, F4011a0P08.row4034f3,
  F4011a0P08.row4034fb, F4011a0P09.row403503, F4011a0P09.row40350b, F4011a0P09.row403513, F4011a0P09.row40351b,
  F4011a0P09.row403523, F4011a0P09.row40352b, F4011a0P09.row403533, F4011a0P09.row40353d]

private def r1Jumps : List (BitVec 64 × JumpForm) := [
]

private def r1Segs : List (Nat × Nat) := [(0x4034e1, 0x40353d)]


private theorem r1Preserve : ∀ row ∈ r1Keeps, ∀ t,
    Component.reg (BitVec.ofNat 5 (Syntax.Reg.r14).fin.val) ∉ (row.effect t).components := by
  simp only [r1Keeps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> intro t <;> first
    | (change Component.reg _ ∉ [Component.mem _ _,.rip]; simp)
    | (change Component.reg _ ∉ [Component.reg _,.rip]; decide)
    | (change Component.reg _ ∉ [Component.reg _,.flags,.rip]; decide)
    | (change Component.reg _ ∉ [Component.flags,.rip]; decide)

private theorem r1Closed : RegionClosed r1Segs [] r1PCs (regionSources r1Keeps r1Jumps [0x4034d9]) = true := by
  decide +kernel

private theorem r1Calls : CallsClosed r1PCs = true := by decide +kernel

private theorem r1Inside : (r1Keeps.map (fun r => r.pc.toNat) ++ r1Jumps.map (fun j => j.1.toNat)).all
    r1PCs.contains = true := by decide +kernel

private theorem r1JumpsOK : r1Jumps.all (fun j => j.2.check j.1) = true := by decide +kernel

theorem r1Holds_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) :
    RegionHolds r1PCs (fun _ ctx => ctx.get .r14 = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 0x140) s :=
  region_register_on Q trunc rmi sb handlers frames r1Segs [] r1PCs .r14 _ r1Keeps r1Jumps [0x4034d9]
    r1Closed r1Calls r1Inside r1Preserve r1JumpsOK
    (fun q prior act entry step _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at entry
      exact lea_enter lea140r14a 0x140 rfl (by decide) prior act entry step)
    (.inl (by decide))
    (fun _ _ _ _ _ _ _ _ _ site => absurd site List.not_mem_nil) qh inv

/-! ### Region `r3` -/

def r3PCs : List Nat := [
  0x4042c9, 0x4042ce, 0x4042d4, 0x4042d7, 0x4042dc, 0x4042e4, 0x4042ec, 0x4042f4,
  0x4042fc, 0x404304, 0x40430c, 0x404314, 0x40431c, 0x404326]

private noncomputable def r3Keeps : List FastEffectSite := [
  F4011a0P12.row4042c9, F4011a0P12.row4042ce, F4011a0P12.row4042d4, F4011a0P12.row4042dc, F4011a0P12.row4042e4,
  F4011a0P12.row4042ec, F4011a0P12.row4042f4, F4011a0P12.row4042fc, F4011a0P12.row404304, F4011a0P12.row40430c,
  F4011a0P12.row404314, F4011a0P12.row40431c, F4011a0P13.row404326]

private def r3Jumps : List (BitVec 64 × JumpForm) := [
]

private def r3Segs : List (Nat × Nat) := [(0x4042c9, 0x404326)]


private theorem r3Preserve : ∀ row ∈ r3Keeps, ∀ t,
    Component.reg (BitVec.ofNat 5 (Syntax.Reg.r14).fin.val) ∉ (row.effect t).components := by
  simp only [r3Keeps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> intro t <;> first
    | (change Component.reg _ ∉ [Component.mem _ _,.rip]; simp)
    | (change Component.reg _ ∉ [Component.reg _,.rip]; decide)
    | (change Component.reg _ ∉ [Component.reg _,.flags,.rip]; decide)
    | (change Component.reg _ ∉ [Component.flags,.rip]; decide)

private theorem r3Closed : RegionClosed r3Segs [] r3PCs (regionSources r3Keeps r3Jumps [0x4042c1]) = true := by
  decide +kernel

private theorem r3Calls : CallsClosed r3PCs = true := by decide +kernel

private theorem r3Inside : (r3Keeps.map (fun r => r.pc.toNat) ++ r3Jumps.map (fun j => j.1.toNat)).all
    r3PCs.contains = true := by decide +kernel

private theorem r3JumpsOK : r3Jumps.all (fun j => j.2.check j.1) = true := by decide +kernel

theorem r3Holds_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) :
    RegionHolds r3PCs (fun _ ctx => ctx.get .r14 = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 0x140) s :=
  region_register_on Q trunc rmi sb handlers frames r3Segs [] r3PCs .r14 _ r3Keeps r3Jumps [0x4042c1]
    r3Closed r3Calls r3Inside r3Preserve r3JumpsOK
    (fun q prior act entry step _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at entry
      exact lea_enter lea140r14b 0x140 rfl (by decide) prior act entry step)
    (.inl (by decide))
    (fun _ _ _ _ _ _ _ _ _ site => absurd site List.not_mem_nil) qh inv

/-! ### Region `r4a` -/

def r4aPCs : List Nat := [
  0x404771, 0x404776, 0x40477b, 0x404783, 0x40478b, 0x40478f, 0x404797, 0x40479b,
  0x4047a5, 0x4047ad, 0x4047b9, 0x4047c5, 0x4047d1, 0x4047dd, 0x4047e9, 0x4047f5,
  0x404801, 0x404809, 0x404815, 0x40481d, 0x404826, 0x40482e, 0x404836, 0x40483b,
  0x404840, 0x404845, 0x40484b, 0x404850, 0x404852, 0x40489d, 0x4048a2, 0x4048a8]

private noncomputable def r4aKeeps : List FastEffectSite := [
  F4011a0P14.row404771, F4011a0P14.row404776, F4011a0P14.row40477b, F4011a0P14.row404783, F4011a0P14.row40478b,
  F4011a0P14.row40478f, F4011a0P14.row404797, F4011a0P14.row40479b, F4011a0P14.row4047a5, F4011a0P14.row4047ad,
  F4011a0P14.row4047b9, F4011a0P14.row4047c5, F4011a0P14.row4047d1, F4011a0P14.row4047dd, F4011a0P14.row4047e9,
  F4011a0P14.row4047f5, F4011a0P14.row404801, F4011a0P14.row404809, F4011a0P14.row404815, F4011a0P14.row40481d,
  F4011a0P14.row404826, F4011a0P14.row40482e, F4011a0P14.row404836, F4011a0P14.row40483b, F4011a0P14.row404840,
  F4011a0P14.row404845, F4011a0P14.row404850, F4011a0P14.row40489d, F4011a0P14.row4048a2, F4011a0P14.row4048a8]

private def r4aJumps : List (BitVec 64 × JumpForm) := [
  (0x404852, (.jcc8 4 0x49))]

private def r4aSegs : List (Nat × Nat) := [(0x404771, 0x404852), (0x40489d, 0x4048a8)]


private theorem r4aPreserve : ∀ row ∈ r4aKeeps, ∀ t,
    Component.reg (BitVec.ofNat 5 (Syntax.Reg.r15).fin.val) ∉ (row.effect t).components := by
  simp only [r4aKeeps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> intro t <;> first
    | (change Component.reg _ ∉ [Component.mem _ _,.rip]; simp)
    | (change Component.reg _ ∉ [Component.reg _,.rip]; decide)
    | (change Component.reg _ ∉ [Component.reg _,.flags,.rip]; decide)
    | (change Component.reg _ ∉ [Component.flags,.rip]; decide)

private theorem r4aClosed : RegionClosed r4aSegs [] r4aPCs (regionSources r4aKeeps r4aJumps [0x404769]) = true := by
  decide +kernel

private theorem r4aCalls : CallsClosed r4aPCs = true := by decide +kernel

private theorem r4aInside : (r4aKeeps.map (fun r => r.pc.toNat) ++ r4aJumps.map (fun j => j.1.toNat)).all
    r4aPCs.contains = true := by decide +kernel

private theorem r4aJumpsOK : r4aJumps.all (fun j => j.2.check j.1) = true := by decide +kernel

theorem r4aHolds_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) :
    RegionHolds r4aPCs (fun _ ctx => ctx.get .r15 = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 0x140) s :=
  region_register_on Q trunc rmi sb handlers frames r4aSegs [] r4aPCs .r15 _ r4aKeeps r4aJumps [0x404769]
    r4aClosed r4aCalls r4aInside r4aPreserve r4aJumpsOK
    (fun q prior act entry step _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at entry
      exact lea_enter lea140r15 0x140 rfl (by decide) prior act entry step)
    (.inl (by decide))
    (fun _ _ _ _ _ _ _ _ _ site => absurd site List.not_mem_nil) qh inv

/-! ### Region `r4b` -/

def r4bPCs : List Nat := [
  0x4048ab, 0x4048b1, 0x4048b7, 0x4048bc, 0x4048c1, 0x4048c6, 0x4048cb, 0x4048d1,
  0x4048d7, 0x4048dd, 0x4048e3, 0x4048e8, 0x4048ed, 0x4048f2, 0x4048f7, 0x4048fe,
  0x404902, 0x404909, 0x40490d, 0x404915, 0x40491a, 0x404922, 0x404927, 0x40492f,
  0x404934, 0x404939, 0x40493e, 0x404943, 0x404948, 0x40494d, 0x404952, 0x40495c]

private noncomputable def r4bKeeps : List FastEffectSite := [
  F4011a0P14.row4048ab, F4011a0P14.row4048b1, F4011a0P14.row4048b7, F4011a0P14.row4048bc, F4011a0P14.row4048c1,
  F4011a0P14.row4048c6, F4011a0P14.row4048cb, F4011a0P14.row4048d1, F4011a0P14.row4048d7, F4011a0P14.row4048dd,
  F4011a0P14.row4048e3, F4011a0P14.row4048e8, F4011a0P14.row4048ed, F4011a0P14.row4048f2, F4011a0P14.row4048f7,
  F4011a0P14.row4048fe, F4011a0P14.row404902, F4011a0P14.row404909, F4011a0P14.row40490d, F4011a0P14.row404915,
  F4011a0P14.row40491a, F4011a0P14.row404922, F4011a0P14.row404927, F4011a0P14.row40492f, F4011a0P14.row404934,
  F4011a0P14.row404939, F4011a0P14.row40493e, F4011a0P14.row404943, F4011a0P14.row404948, F4011a0P14.row40494d,
  F4011a0P14.row404952, F4011a0P14.row40495c]

private def r4bJumps : List (BitVec 64 × JumpForm) := [
]

private def r4bSegs : List (Nat × Nat) := [(0x4048ab, 0x40495c)]


private theorem r4bPreserve : ∀ row ∈ r4bKeeps, ∀ t,
    Component.reg (BitVec.ofNat 5 (Syntax.Reg.rax).fin.val) ∉ (row.effect t).components := by
  simp only [r4bKeeps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> intro t <;> first
    | (change Component.reg _ ∉ [Component.mem _ _,.rip]; simp)
    | (change Component.reg _ ∉ [Component.reg _,.rip]; decide)
    | (change Component.reg _ ∉ [Component.reg _,.flags,.rip]; decide)
    | (change Component.reg _ ∉ [Component.flags,.rip]; decide)

private theorem r4bClosed : RegionClosed r4bSegs [] r4bPCs (regionSources r4bKeeps r4bJumps [0x4048a8]) = true := by
  decide +kernel

private theorem r4bCalls : CallsClosed r4bPCs = true := by decide +kernel

private theorem r4bInside : (r4bKeeps.map (fun r => r.pc.toNat) ++ r4bJumps.map (fun j => j.1.toNat)).all
    r4bPCs.contains = true := by decide +kernel

private theorem r4bJumpsOK : r4bJumps.all (fun j => j.2.check j.1) = true := by decide +kernel

theorem r4bHolds_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) :
    RegionHolds r4bPCs (fun _ ctx => ctx.get .rax = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 0x140) s :=
  region_register_on Q trunc rmi sb handlers frames r4bSegs [] r4bPCs .rax _ r4bKeeps r4bJumps [0x4048a8]
    r4bClosed r4bCalls r4bInside r4bPreserve r4bJumpsOK
    (fun q prior act entry step _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at entry
      obtain ⟨_,regs⟩ := movRaxR15.run prior.endpoint.refined.machine act entry step
      have r15 := (r4aHolds_on Q trunc rmi sb handlers frames (trunc q) prior).selected act (by rw [entry]; decide)
      have moved := regs .rax
      simp only [movRaxR15, RegisterSource.value] at moved
      exact moved.trans r15)
    (.inr (by decide +kernel))
    (fun _ _ _ _ _ _ _ _ _ site => absurd site List.not_mem_nil) qh inv

/-! ### Region `r5` -/

def r5PCs : List Nat := [
  0x404783, 0x40478b, 0x40478f, 0x404797, 0x40479b, 0x4047a5, 0x4047ad, 0x4047b9,
  0x4047c5, 0x4047d1, 0x4047dd, 0x4047e9, 0x4047f5, 0x404801, 0x404809, 0x404815,
  0x40481d, 0x404826, 0x40482e, 0x404836, 0x40483b, 0x404840, 0x404845, 0x40484b,
  0x404850, 0x404852, 0x40489d, 0x4048a2, 0x4048a8, 0x4048ab, 0x4048b1, 0x4048b7,
  0x4048bc, 0x4048c1, 0x4048c6, 0x4048cb, 0x4048d1, 0x4048d7, 0x4048dd, 0x4048e3,
  0x4048e8, 0x4048ed, 0x4048f2, 0x4048f7, 0x4048fe, 0x404902, 0x404909, 0x40490d,
  0x404915, 0x40491a, 0x404922, 0x404927, 0x40492f, 0x404934, 0x404939, 0x40493e,
  0x404943, 0x404948, 0x40494d, 0x404952, 0x40495c, 0x404964, 0x404970, 0x40497c,
  0x404988, 0x404994, 0x4049a0, 0x4049ac, 0x4049b8]

private noncomputable def r5Keeps : List FastEffectSite := [
  F4011a0P14.row404783, F4011a0P14.row40478b, F4011a0P14.row40478f, F4011a0P14.row404797, F4011a0P14.row40479b,
  F4011a0P14.row4047a5, F4011a0P14.row4047ad, F4011a0P14.row4047b9, F4011a0P14.row4047c5, F4011a0P14.row4047d1,
  F4011a0P14.row4047dd, F4011a0P14.row4047e9, F4011a0P14.row4047f5, F4011a0P14.row404801, F4011a0P14.row404809,
  F4011a0P14.row404815, F4011a0P14.row40481d, F4011a0P14.row404826, F4011a0P14.row40482e, F4011a0P14.row404836,
  F4011a0P14.row40483b, F4011a0P14.row404840, F4011a0P14.row404845, F4011a0P14.row404850, F4011a0P14.row40489d,
  F4011a0P14.row4048a2, F4011a0P14.row4048a8, F4011a0P14.row4048ab, F4011a0P14.row4048b1, F4011a0P14.row4048b7,
  F4011a0P14.row4048bc, F4011a0P14.row4048c1, F4011a0P14.row4048c6, F4011a0P14.row4048cb, F4011a0P14.row4048d1,
  F4011a0P14.row4048d7, F4011a0P14.row4048dd, F4011a0P14.row4048e3, F4011a0P14.row4048e8, F4011a0P14.row4048ed,
  F4011a0P14.row4048f2, F4011a0P14.row4048f7, F4011a0P14.row4048fe, F4011a0P14.row404902, F4011a0P14.row404909,
  F4011a0P14.row40490d, F4011a0P14.row404915, F4011a0P14.row40491a, F4011a0P14.row404922, F4011a0P14.row404927,
  F4011a0P14.row40492f, F4011a0P14.row404934, F4011a0P14.row404939, F4011a0P14.row40493e, F4011a0P14.row404943,
  F4011a0P14.row404948, F4011a0P14.row40494d, F4011a0P14.row404952, F4011a0P14.row40495c, F4011a0P14.row404964,
  F4011a0P14.row404970, F4011a0P14.row40497c, F4011a0P14.row404988, F4011a0P14.row404994, F4011a0P14.row4049a0,
  F4011a0P14.row4049ac, F4011a0P14.row4049b8]

private def r5Jumps : List (BitVec 64 × JumpForm) := [
  (0x404852, (.jcc8 4 0x49))]

private def r5Segs : List (Nat × Nat) := [(0x404783, 0x404852), (0x40489d, 0x4049b8)]


private theorem r5Preserve : ∀ row ∈ r5Keeps, ∀ t,
    Component.reg (BitVec.ofNat 5 (Syntax.Reg.r12).fin.val) ∉ (row.effect t).components := by
  simp only [r5Keeps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> intro t <;> first
    | (change Component.reg _ ∉ [Component.mem _ _,.rip]; simp)
    | (change Component.reg _ ∉ [Component.reg _,.rip]; decide)
    | (change Component.reg _ ∉ [Component.reg _,.flags,.rip]; decide)
    | (change Component.reg _ ∉ [Component.flags,.rip]; decide)

private theorem r5Closed : RegionClosed r5Segs [] r5PCs (regionSources r5Keeps r5Jumps [0x40477b]) = true := by
  decide +kernel

private theorem r5Calls : CallsClosed r5PCs = true := by decide +kernel

private theorem r5Inside : (r5Keeps.map (fun r => r.pc.toNat) ++ r5Jumps.map (fun j => j.1.toNat)).all
    r5PCs.contains = true := by decide +kernel

private theorem r5JumpsOK : r5Jumps.all (fun j => j.2.check j.1) = true := by decide +kernel

theorem r5Holds_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) :
    RegionHolds r5PCs (fun _ ctx => ctx.get .r12 = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 0x160) s :=
  region_register_on Q trunc rmi sb handlers frames r5Segs [] r5PCs .r12 _ r5Keeps r5Jumps [0x40477b]
    r5Closed r5Calls r5Inside r5Preserve r5JumpsOK
    (fun q prior act entry step _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at entry
      exact lea_enter lea160r12 0x160 rfl (by decide) prior act entry step)
    (.inl (by decide))
    (fun _ _ _ _ _ _ _ _ _ site => absurd site List.not_mem_nil) qh inv

end ProvableZdr.Gate.Proof.Sub.CryptoLate

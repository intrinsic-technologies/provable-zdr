import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartFrontB
import ProvableZdr.Gate.Contracts.Receive.ReqEndControl
import ProvableZdr.Gate.Proof.WriteCensus.All

/-! # Control skeleton of the REQ/END walk

The PC tables and step helpers `Launch/StartWalk.lean` uses to follow PID 1 from the REQ/END entry
`0x400e89` to the `je` at `0x400eaf`. The control flow is `Receive.ReqEndControl`'s seven-region
closure; its tables and helpers are private there, so the ones needed are copied and split
into the sub-regions that carry the walk's data. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge Census WriteCensus
open Receive

/-! ### Sub-regions -/

/-- `gate_main` after `record_phase` returns: the status test and the kind test. -/
def tailPCs : List (BitVec 64) := [0x400ea2, 0x400ea5, 0x400eab, 0x400eaf]

/-- The rest of `gate_main`'s REQ/END region: the END return and the failure exit. -/
def otherPCs : List (BitVec 64) :=
  [0x4009a6, 0x4009aa, 0x4009ab, 0x4009ad, 0x4009af, 0x4009b1, 0x4009b3, 0x4009b4,
   0x401005, 0x40100a, 0x40100c, 0x40100f, 0x401016, 0x40101a, 0x40101c, 0x40101f, 0x401022,
   0x401025, 0x401027, 0x40102b, 0x40102d, 0x401034, 0x401037, 0x40103b, 0x40103f, 0x401043,
   0x401047, 0x40104b, 0x40104f, 0x401053, 0x401057, 0x40105a]

/-- `record_phase` after `gate_phase` returns. -/
def backPCs : List (BitVec 64) :=
  [0x400025, 0x400028, 0x40002a, 0x40002d, 0x400034, 0x400039, 0x40003b, 0x40003e, 0x400043,
   0x400046]

/-- `record_phase` between saving the status in `%r11` and restoring it. -/
def midPCs : List (BitVec 64) := [0x40002d, 0x400034, 0x400039, 0x40003b, 0x40003e, 0x400043]

/-- Copy of `ReqEndControl.wipePCs`. -/
def wipePCs : List (BitVec 64) :=
  [0x400047, 0x400049, 0x400050, 0x400057, 0x40005a, 0x40005c, 0x400063, 0x40006a,
   0x40006d, 0x40006f, 0x400076, 0x40007d, 0x400080, 0x400082]

/-- The failed-open path: the buffer wipe, then `mov $-1, %rax`. -/
def failPCs : List (BitVec 64) :=
  [0x401263, 0x401266, 0x40126a, 0x40126c, 0x40126f, 0x401270, 0x401273, 0x401276, 0x401279,
   0x40127b, 0x40127e, 0x401280, 0x401283, 0x401287, 0x40128b, 0x40128f, 0x401293, 0x401297,
   0x40129b, 0x40129f, 0x4012a3, 0x4012a6, 0x4012a8, 0x4057dd]

/-- The accepted-open arm: `xor %eax,%eax`, the kind test and END's plaintext check. -/
def okPCs : List (BitVec 64) :=
  [0x4030e0, 0x4030e2, 0x4030e6, 0x4030ec, 0x4030f0, 0x4030f5, 0x4030f8, 0x4030fa, 0x403100,
   0x403106, 0x40310c]

/-- The slice-length panic call. -/
def slicePCs : List (BitVec 64) := [0x405713, 0x405718, 0x40571d, 0x405720]

/-- `gate_phase`'s epilogue. -/
def epiPCs : List (BitVec 64) :=
  [0x4057e4, 0x4057eb, 0x4057ec, 0x4057ee, 0x4057f0, 0x4057f2, 0x4057f4, 0x4057f5]

/-- `gate_phase` after the AES call. -/
def phaseBackPCs : List (BitVec 64) := [0x40125b, 0x40125d] ++ failPCs ++ okPCs ++ slicePCs ++ epiPCs

/-- Copy of `ReqEndControl.panicPCs`. -/
def panicPCs : List (BitVec 64) :=
  [0x4003f0, 0x4003f1, 0x405e30, 0x405e31, 0x405e34, 0x405e40, 0x405e41, 0x405e44]

def stopPCs : List (BitVec 64) := [0x400083, 0x400eb5, 0x40105c]
def stopNats : List Nat := [0x400083, 0x400eb5, 0x40105c]

/-! ### Frame-keeping PCs (a copy of `ReqEndControl`) -/

set_option maxRecDepth 16384 in
theorem keeps_straight_chunk0 :
    ((ReqEndRows.reqEndStraight.take 35).map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem keeps_straight_chunk1 :
    (((ReqEndRows.reqEndStraight.drop 35).take 35).map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem keeps_straight_chunk2 :
    (((ReqEndRows.reqEndStraight.drop 70).take 35).map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem keeps_straight_chunk3 :
    ((ReqEndRows.reqEndStraight.drop 105).map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem keeps_jumps_all :
    (reqEndJumps.map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel

theorem keeps_of_straight {pc next} (mem : (pc, next) ∈ ReqEndRows.reqEndStraight) :
    gateKeepsFrames pc.toNat = true := by
  have split0 : ReqEndRows.reqEndStraight =
      ReqEndRows.reqEndStraight.take 35 ++
      (ReqEndRows.reqEndStraight.drop 35).take 35 ++
      (ReqEndRows.reqEndStraight.drop 70).take 35 ++
      ReqEndRows.reqEndStraight.drop 105 := by
    have step1 := (List.take_append_drop 35 ReqEndRows.reqEndStraight).symm
    have step2 := (List.take_append_drop 35 (ReqEndRows.reqEndStraight.drop 35)).symm
    have step3 := (List.take_append_drop 35 (ReqEndRows.reqEndStraight.drop 70)).symm
    simp only [List.drop_drop] at step2 step3
    calc ReqEndRows.reqEndStraight
        = ReqEndRows.reqEndStraight.take 35 ++ ReqEndRows.reqEndStraight.drop 35 := step1
      _ = ReqEndRows.reqEndStraight.take 35 ++
            ((ReqEndRows.reqEndStraight.drop 35).take 35 ++ ReqEndRows.reqEndStraight.drop 70) :=
          congrArg (ReqEndRows.reqEndStraight.take 35 ++ ·) step2
      _ = ReqEndRows.reqEndStraight.take 35 ++
            ((ReqEndRows.reqEndStraight.drop 35).take 35 ++
              ((ReqEndRows.reqEndStraight.drop 70).take 35 ++ ReqEndRows.reqEndStraight.drop 105)) :=
          congrArg (fun x => ReqEndRows.reqEndStraight.take 35 ++
            ((ReqEndRows.reqEndStraight.drop 35).take 35 ++ x)) step3
      _ = _ := by simp [List.append_assoc]
  rw [split0] at mem
  simp only [List.mem_append] at mem
  rcases mem with ((m0 | m1) | m2) | m3
  · exact List.all_eq_true.mp keeps_straight_chunk0 _ (List.mem_map_of_mem (f := fun p : BitVec 64 × BitVec 64 => p.1.toNat) m0)
  · exact List.all_eq_true.mp keeps_straight_chunk1 _ (List.mem_map_of_mem (f := fun p : BitVec 64 × BitVec 64 => p.1.toNat) m1)
  · exact List.all_eq_true.mp keeps_straight_chunk2 _ (List.mem_map_of_mem (f := fun p : BitVec 64 × BitVec 64 => p.1.toNat) m2)
  · exact List.all_eq_true.mp keeps_straight_chunk3 _ (List.mem_map_of_mem (f := fun p : BitVec 64 × BitVec 64 => p.1.toNat) m3)

theorem keeps_of_jump {pc f} (mem : (pc, f) ∈ reqEndJumps) :
    gateKeepsFrames pc.toNat = true :=
  List.all_eq_true.mp keeps_jumps_all _ (List.mem_map_of_mem (f := fun p : BitVec 64 × JumpForm => p.1.toNat) mem)

/-! ### Table-driven steps (after `ReqEndControl.RegionTableOk`) -/

/-- Every PC of `region` outside `special` is a straight row or a jump whose successors are in
`targets` or are stop PCs. -/
structure TableOk (region special targets : List (BitVec 64)) : Prop where
  covered : (region.map BitVec.toNat).all (fun n =>
    (special.map BitVec.toNat).contains n ||
    (ReqEndRows.reqEndStraight.map (·.1.toNat)).contains n ||
    (reqEndJumps.map (·.1.toNat)).contains n) = true
  straight : ReqEndRows.reqEndStraight.all (fun p =>
    !((region.map BitVec.toNat).contains p.1.toNat && !(special.map BitVec.toNat).contains p.1.toNat) ||
    (targets.map BitVec.toNat).contains p.2.toNat) = true
  jumps : reqEndJumps.all (fun p =>
    !((region.map BitVec.toNat).contains p.1.toNat && !(special.map BitVec.toNat).contains p.1.toNat) ||
    (((targets.map BitVec.toNat).contains (p.2.target p.1).toNat || stopNats.contains (p.2.target p.1).toNat) &&
      (!p.2.conditional ||
        ((targets.map BitVec.toNat).contains (BitVec.add p.1 (BitVec.ofNat 64 p.2.length)).toNat ||
          stopNats.contains (BitVec.add p.1 (BitVec.ofNat 64 p.2.length)).toNat)))) = true

theorem mem_of_nat_contains {l : List (BitVec 64)} {x : BitVec 64}
    (h : (l.map BitVec.toNat).contains x.toNat = true) : x ∈ l := by
  have hm := List.mem_of_elem_eq_true h
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp hm
  exact (BitVec.toNat_inj.mp eq) ▸ hy

theorem table_lookup {region special targets : List (BitVec 64)} (ok : TableOk region special targets)
    {pc : BitVec 64} (mem : pc ∈ region) (notSpec : pc ∉ special) :
    gateKeepsFrames pc.toNat = true ∧
    ((∃ next, (pc, next) ∈ ReqEndRows.reqEndStraight ∧ next ∈ targets) ∨
     (∃ f, (pc, f) ∈ reqEndJumps ∧ (f.target pc ∈ targets ∨ f.target pc ∈ stopPCs) ∧
        (f.conditional = true →
          BitVec.add pc (BitVec.ofNat 64 f.length) ∈ targets ∨
            BitVec.add pc (BitVec.ofNat 64 f.length) ∈ stopPCs))) := by
  have inR : (region.map BitVec.toNat).contains pc.toNat = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem (f := BitVec.toNat) mem)
  have notSp : (special.map BitVec.toNat).contains pc.toNat = false := by
    cases hc : (special.map BitVec.toNat).contains pc.toNat
    · rfl
    · exact (notSpec (mem_of_nat_contains hc)).elim
  have cov := List.all_eq_true.mp ok.covered pc.toNat (List.mem_map_of_mem (f := BitVec.toNat) mem)
  simp only [notSp, Bool.false_or, Bool.or_eq_true] at cov
  have stopMem : ∀ x : BitVec 64, stopNats.contains x.toNat = true → x ∈ stopPCs := fun x hx =>
    mem_of_nat_contains (l := stopPCs) hx
  rcases cov with inSt | inJm
  · obtain ⟨⟨a, b⟩, hmem, eqA⟩ := List.mem_map.mp (List.mem_of_elem_eq_true inSt)
    have eqPC : a = pc := BitVec.toNat_inj.mp eqA
    subst eqPC
    have chk := List.all_eq_true.mp ok.straight (a, b) hmem
    simp only [inR, notSp, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or] at chk
    exact ⟨keeps_of_straight hmem, .inl ⟨b, hmem, mem_of_nat_contains chk⟩⟩
  · obtain ⟨⟨a, f⟩, hmem, eqA⟩ := List.mem_map.mp (List.mem_of_elem_eq_true inJm)
    have eqPC : a = pc := BitVec.toNat_inj.mp eqA
    subst eqPC
    have chk := List.all_eq_true.mp ok.jumps (a, f) hmem
    simp only [inR, notSp, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at chk
    refine ⟨keeps_of_jump hmem, .inr ⟨f, hmem, chk.1.imp mem_of_nat_contains (stopMem _), fun hc => ?_⟩⟩
    have hf := chk.2
    simp only [hc, Bool.true_eq_false, false_or] at hf
    exact hf.imp mem_of_nat_contains (stopMem _)

/-- A step from a table PC lands in `targets`, keeps the call stack and stays selected. -/
theorem table_step {region special targets : List (BitVec 64)} (ok : TableOk region special targets)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (mem : s.RIP ∈ region) (notSpec : s.RIP ∉ special)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none) :
    Control.selected u ∧ u.RIP ∈ targets ∧ stackChange ⟨s, .run i, u, es⟩ = .keep := by
  obtain ⟨keeps, ⟨next, hst, hin⟩ | ⟨f, hj, ht, hfall⟩⟩ := table_lookup ok mem notSpec
  · obtain ⟨selU, ripU⟩ := ReqEndRows.reqEnd_straight_step hst m active rfl step
    exact ⟨selU, ripU ▸ hin, stackChange_of_keepPC keeps⟩
  · obtain ⟨selU, _, _, dest⟩ := reqEnd_jump_step hj m active rfl step
    have stopAbsurd : u.RIP ∈ stopPCs → False := by
      intro hs
      have stopDisj : u.RIP = 0x400083 ∨ u.RIP = 0x400eb5 ∨ u.RIP = 0x40105c := by
        simpa [stopPCs] using hs
      exact enterSite_some_at_stop selU stopDisj notStop
    rcases dest with eqT | ⟨hc, eqF⟩
    · rcases ht with inR | inS
      · exact ⟨selU, eqT ▸ inR, stackChange_of_keepPC keeps⟩
      · exact (stopAbsurd (eqT ▸ inS)).elim
    · rcases hfall hc with inR | inS
      · exact ⟨selU, eqF ▸ inR, stackChange_of_keepPC keeps⟩
      · exact (stopAbsurd (eqF ▸ inS)).elim

/-! ### Table checks -/

set_option maxRecDepth 16384 in
theorem other_table : TableOk otherPCs [0x4009b4] otherPCs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem mid_table : TableOk midPCs [0x40003b, 0x40003e, 0x400043] midPCs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem wipe_table : TableOk wipePCs [0x40005a, 0x40006d, 0x400080, 0x400082] wipePCs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem fail_table : TableOk failPCs [0x4057dd] failPCs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem ok_table : TableOk okPCs [] (okPCs ++ [0x4057e4] ++ failPCs) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem slice_table : TableOk slicePCs [0x405720] slicePCs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem epi_table : TableOk epiPCs [0x4057f5] epiPCs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem panic_table : TableOk panicPCs [0x405e44, 0x405e34, 0x4003f1] panicPCs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Registers and memory a table region keeps -/

/-- No PC of `pcs` assigns a register of `regs`. -/
def RegsKept (regs : List Syntax.Reg) (pcs : List (BitVec 64)) : Bool :=
  pcs.all fun pc => match Sub.Kept.regsAt pc.toNat with
    | some a => regs.all fun r => !a.contains r
    | none => false

theorem regs_kept {regs : List Syntax.Reg} {pcs : List (BitVec 64)} (ok : RegsKept regs pcs = true)
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (mem : s.RIP ∈ pcs)
    (run : Engine.step P s (.run i) = .next u es) {r : Syntax.Reg} (hr : r ∈ regs) :
    u.regValue r = s.regValue r := by
  have row := List.all_eq_true.mp ok _ mem
  cases hrow : Sub.Kept.regsAt s.RIP.toNat with
  | none => rw [hrow] at row; cases row
  | some a =>
    rw [hrow] at row
    have notIn : r ∉ a := by
      intro hin
      have := List.all_eq_true.mp row r hr
      simp at this
      exact this hin
    exact Sub.Kept.regSpec_of_regsAt hrow inv sel rfl run r notIn

/-- Every PC of `pcs` writes no memory. -/
def NoWrites (pcs : List (BitVec 64)) : Bool :=
  pcs.all fun pc => WriteCensus.All.allEntries.contains (pc, .none)

theorem no_writes {pcs : List (BitVec 64)} (ok : NoWrites pcs = true)
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (mem : s.RIP ∈ pcs)
    (run : Engine.step P s (.run i) = .next u es) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  have row := List.contains_iff_mem.mp (List.all_eq_true.mp ok _ mem)
  exact unwritten (WriteCensus.All.allEntries_spec _ row) inv sel rfl run a

set_option maxRecDepth 16384 in
theorem ok_noWrites : NoWrites (okPCs ++ epiPCs ++ [0x40125b, 0x40125d, 0x400025]) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem epi_rax : RegsKept [.rax] epiPCs = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem mid_r11 : RegsKept [.r11, .r12] (midPCs ++ wipePCs) = true := by decide +kernel

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start

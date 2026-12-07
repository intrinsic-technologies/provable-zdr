import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.ImageWipe
import ProvableZdr.Gate.Proof.ReceiveRunSilent

/-! # Forward control-flow closure for the REQ and END sites

Proves `SiteNoCompletedCall .request`, `SiteNoCompletedCall .finish`, and the full
`SiteEmission MachineInv .request` and `SiteEmission MachineInv .finish` obligations,
building on the prelude lemmas in `ReqEndPrelude`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge

/-! ### 7-region forward invariant with `Solo pid1` -/

private def mainPCs : List (BitVec 64) :=
  [0x4009a6, 0x4009aa, 0x4009ab, 0x4009ad, 0x4009af, 0x4009b1, 0x4009b3, 0x4009b4,
   0x400e89, 0x400e90, 0x400e97, 0x400e9a, 0x400e9d, 0x400ea2, 0x400ea5, 0x400eab, 0x400eaf,
   0x401005, 0x40100a, 0x40100c, 0x40100f, 0x401016, 0x40101a, 0x40101c, 0x40101f, 0x401022,
   0x401025, 0x401027, 0x40102b, 0x40102d, 0x401034, 0x401037, 0x40103b, 0x40103f, 0x401043,
   0x401047, 0x40104b, 0x40104f, 0x401053, 0x401057, 0x40105a]

private def recordPCs : List (BitVec 64) :=
  [0x400014, 0x400016, 0x400019, 0x400020, 0x400025, 0x400028, 0x40002a, 0x40002d,
   0x400034, 0x400039, 0x40003b, 0x40003e, 0x400043, 0x400046]

private def wipePCs : List (BitVec 64) :=
  [0x400047, 0x400049, 0x400050, 0x400057, 0x40005a, 0x40005c, 0x400063, 0x40006a,
   0x40006d, 0x40006f, 0x400076, 0x40007d, 0x400080, 0x400082]

private def phasePCs : List (BitVec 64) :=
  [0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa, 0x4011b1,
   0x4011b4, 0x4011b7, 0x4011ba, 0x4011c0, 0x4011c7, 0x4011ca, 0x4011d1, 0x4011d8,
   0x4011dc, 0x4011e3, 0x4011e6, 0x4011ed, 0x4011f3, 0x4011f5, 0x4011f8, 0x4011fc,
   0x4011ff, 0x401206, 0x40120e, 0x401212, 0x401219, 0x40121f, 0x401223, 0x401229,
   0x40122c, 0x40122f, 0x401236, 0x40123d, 0x401245, 0x40124a, 0x40124d, 0x401250,
   0x401253, 0x401256, 0x40125b, 0x40125d, 0x401263, 0x401266, 0x40126a, 0x40126c,
   0x40126f, 0x401270, 0x401273, 0x401276, 0x401279, 0x40127b, 0x40127e, 0x401280,
   0x401283, 0x401287, 0x40128b, 0x40128f, 0x401293, 0x401297, 0x40129b, 0x40129f,
   0x4012a3, 0x4012a6, 0x4012a8, 0x4030e0, 0x4030e2, 0x4030e6, 0x4030ec, 0x4030f0,
   0x4030f5, 0x4030f8, 0x4030fa, 0x403100, 0x403106, 0x40310c, 0x405713, 0x405718,
   0x40571d, 0x405720, 0x4057dd, 0x4057e4, 0x4057eb, 0x4057ec, 0x4057ee, 0x4057f0,
   0x4057f2, 0x4057f4, 0x4057f5]

private def panicPCs : List (BitVec 64) :=
  [0x4003f0, 0x4003f1, 0x405e30, 0x405e31, 0x405e34, 0x405e40, 0x405e41, 0x405e44]

private def PrologueReg (s : KernelState) : Prop :=
  (s.RIP ∈ ([0x400e89, 0x400e90, 0x400e97] : List (BitVec 64)) →
    (s.regValue .r12).setWidth 32 = 2 ∨ (s.regValue .r12).setWidth 32 = 6) ∧
  (s.RIP ∈ ([0x400e9a, 0x400e9d, 0x400014, 0x400016, 0x400019, 0x400020,
      0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa,
      0x4011b1, 0x4011b4] : List (BitVec 64)) →
    (s.regValue .rdx).setWidth 32 = 2 ∨ (s.regValue .rdx).setWidth 32 = 6) ∧
  (s.RIP ∈ ([0x4011b7, 0x4011ba, 0x4011c0] : List (BitVec 64)) →
    s.regValue .rax = 1 ∨ s.regValue .rax = 5) ∧
  (s.RIP = 0x4011ba → condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false)

private theorem prologueReg_of_sameView {s u} (view : SameProcessView s u) (h : PrologueReg s) :
    PrologueReg u := by
  have rip : u.RIP = s.RIP := (congrArg (·.RIP) view.cpu).trans rfl
  have r12 : u.regValue .r12 = s.regValue .r12 := (congrArg (fun c : KernelState => c.regValue .r12) view.cpu).trans rfl
  have rdx : u.regValue .rdx = s.regValue .rdx := (congrArg (fun c : KernelState => c.regValue .rdx) view.cpu).trans rfl
  have rax : u.regValue .rax = s.regValue .rax := (congrArg (fun c : KernelState => c.regValue .rax) view.cpu).trans rfl
  have flg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) view.cpu).trans rfl
  simpa only [PrologueReg, rip, r12, rdx, rax, flg] using h

private def prologueAllPCs : List (BitVec 64) :=
  [0x400e89, 0x400e90, 0x400e97, 0x400e9a, 0x400e9d, 0x400014, 0x400016, 0x400019, 0x400020,
   0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4,
   0x4011b7, 0x4011ba, 0x4011c0]

private theorem prologueReg_of_not_in {s} (h : s.RIP ∉ prologueAllPCs) : PrologueReg s := by
  simp only [prologueAllPCs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
  refine ⟨?_, ?_, ?_, fun eq => (h20 eq).elim⟩
  · intro m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m <;> first | exact (h1 m).elim | exact (h2 m).elim | exact (h3 m).elim
  · intro m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m | m | m | m | m | m | m | m | m | m | m | m | m <;>
      first | exact (h4 m).elim | exact (h5 m).elim | exact (h6 m).elim | exact (h7 m).elim | exact (h8 m).elim |
              exact (h9 m).elim | exact (h10 m).elim | exact (h11 m).elim | exact (h12 m).elim | exact (h13 m).elim |
              exact (h14 m).elim | exact (h15 m).elim | exact (h16 m).elim | exact (h17 m).elim | exact (h18 m).elim
  · intro m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m <;> first | exact (h19 m).elim | exact (h20 m).elim | exact (h21 m).elim

section CryptoRegion
private local instance instReqEndControlBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

private inductive SoloReqRegion (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop where
  | main (pc : s.RIP ∈ mainPCs) (stk : callStack h = base) (reg : PrologueReg s)
  | startExit (pc : s.RIP = 0x40000f)
  | record (pc : s.RIP ∈ recordPCs) (f_rec : CallFrame)
      (stk : callStack h = f_rec :: base) (recCont : f_rec.continuation = 0x400ea2) (reg : PrologueReg s)
  | wipe (pc : s.RIP ∈ wipePCs) (f_wipe f_rec : CallFrame)
      (stk : callStack h = f_wipe :: f_rec :: base) (wipeCont : f_wipe.continuation = 0x400043)
      (recCont : f_rec.continuation = 0x400ea2)
  | phase (pc : s.RIP ∈ phasePCs) (f_phase f_rec : CallFrame)
      (stk : callStack h = f_phase :: f_rec :: base) (phCont : f_phase.continuation = 0x400025)
      (recCont : f_rec.continuation = 0x400ea2) (reg : PrologueReg s)
  | crypto (im : CryptoImage) (callE : Edge)
      (c : CertifiedInvocation im callE 0x40125b)
      (r : RamState) (n : Nat)
      (path : LinuxUserProofs.Bridge.Path c.boundary n r c.final)
      (live : c.live r s)
      (f_crypto f_phase f_rec : CallFrame)
      (stk : callStack h = f_crypto :: f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400ea2)
  | panic (pc : s.RIP ∈ panicPCs)

private def SoloReqInv (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop :=
  Solo pid1 s ∧ outstandingChild h = none ∧ SoloReqRegion base h s

/-! ### Region classification tables (fast O(N) pure-Nat + chunked `gateKeepsFrames`) -/

private def stopPCs : List (BitVec 64) := [0x400083, 0x400eb5, 0x40105c]
private def stopNats : List Nat := [0x400083, 0x400eb5, 0x40105c]
private def prologueAllNats : List Nat := prologueAllPCs.map BitVec.toNat

set_option maxRecDepth 16384 in
private theorem keeps_straight_chunk0 :
    ((ReqEndRows.reqEndStraight.take 35).map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem keeps_straight_chunk1 :
    (((ReqEndRows.reqEndStraight.drop 35).take 35).map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem keeps_straight_chunk2 :
    (((ReqEndRows.reqEndStraight.drop 70).take 35).map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem keeps_straight_chunk3 :
    ((ReqEndRows.reqEndStraight.drop 105).map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem keeps_jumps_all :
    (reqEndJumps.map (·.1.toNat)).all gateKeepsFrames = true := by decide +kernel

private theorem keeps_of_straight {pc next} (mem : (pc, next) ∈ ReqEndRows.reqEndStraight) :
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

private theorem keeps_of_jump {pc f} (mem : (pc, f) ∈ reqEndJumps) :
    gateKeepsFrames pc.toNat = true :=
  List.all_eq_true.mp keeps_jumps_all _ (List.mem_map_of_mem (f := fun p : BitVec 64 × JumpForm => p.1.toNat) mem)

private structure RegionTableOk (region special : List (BitVec 64)) : Prop where
  covered : (region.map BitVec.toNat).all (fun n =>
    (special.map BitVec.toNat).contains n ||
    (ReqEndRows.reqEndStraight.map (·.1.toNat)).contains n ||
    (reqEndJumps.map (·.1.toNat)).contains n) = true
  straight : ReqEndRows.reqEndStraight.all (fun p =>
    !((region.map BitVec.toNat).contains p.1.toNat && !(special.map BitVec.toNat).contains p.1.toNat) ||
    ((region.map BitVec.toNat).contains p.2.toNat && !prologueAllNats.contains p.2.toNat)) = true
  jumps : reqEndJumps.all (fun p =>
    !((region.map BitVec.toNat).contains p.1.toNat && !(special.map BitVec.toNat).contains p.1.toNat) ||
    (((region.map BitVec.toNat).contains (p.2.target p.1).toNat || stopNats.contains (p.2.target p.1).toNat) &&
      !prologueAllNats.contains (p.2.target p.1).toNat &&
      (!p.2.conditional ||
        (((region.map BitVec.toNat).contains (BitVec.add p.1 (BitVec.ofNat 64 p.2.length)).toNat ||
          stopNats.contains (BitVec.add p.1 (BitVec.ofNat 64 p.2.length)).toNat) &&
         !prologueAllNats.contains (BitVec.add p.1 (BitVec.ofNat 64 p.2.length)).toNat)))) = true

private theorem mem_of_nat_contains {l : List (BitVec 64)} {x : BitVec 64}
    (h : (l.map BitVec.toNat).contains x.toNat = true) : x ∈ l := by
  have hm := List.mem_of_elem_eq_true h
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp hm
  exact (BitVec.toNat_inj.mp eq) ▸ hy

private theorem not_mem_of_nat_not_contains {l : List (BitVec 64)} {x : BitVec 64}
    (h : (l.map BitVec.toNat).contains x.toNat = false) : x ∉ l := by
  intro mem
  have h1 : x.toNat ∈ l.map BitVec.toNat := List.mem_map_of_mem (f := BitVec.toNat) mem
  have h2 : (l.map BitVec.toNat).contains x.toNat = true := List.contains_iff_mem.mpr h1
  rw [h] at h2; cases h2

private theorem straight_lookup_check {region special : List (BitVec 64)}
    (ok : RegionTableOk region special)
    {pc : BitVec 64} (mem : pc ∈ region) (notSpec : pc ∉ special) :
    gateKeepsFrames pc.toNat = true ∧
    ((∃ next, (pc, next) ∈ ReqEndRows.reqEndStraight ∧ next ∈ region ∧ next ∉ prologueAllPCs) ∨
     (∃ f, (pc, f) ∈ reqEndJumps ∧
        (f.target pc ∈ region ∨ f.target pc ∈ stopPCs) ∧ f.target pc ∉ prologueAllPCs ∧
        (f.conditional = true →
          (BitVec.add pc (BitVec.ofNat 64 f.length) ∈ region ∨
            BitVec.add pc (BitVec.ofNat 64 f.length) ∈ stopPCs) ∧
          BitVec.add pc (BitVec.ofNat 64 f.length) ∉ prologueAllPCs))) := by
  have inR : (region.map BitVec.toNat).contains pc.toNat = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem (f := BitVec.toNat) mem)
  have notSp : (special.map BitVec.toNat).contains pc.toNat = false := by
    cases hc : (special.map BitVec.toNat).contains pc.toNat
    · rfl
    · exact (notSpec (mem_of_nat_contains hc)).elim
  have cov := List.all_eq_true.mp ok.covered pc.toNat (List.mem_map_of_mem (f := BitVec.toNat) mem)
  simp only [notSp, Bool.false_or, Bool.or_eq_true] at cov
  rcases cov with inSt | inJm
  · obtain ⟨⟨a, b⟩, hmem, eqA⟩ := List.mem_map.mp (List.mem_of_elem_eq_true inSt)
    have eqPC : a = pc := BitVec.toNat_inj.mp eqA
    subst eqPC
    have chk := List.all_eq_true.mp ok.straight (a, b) hmem
    simp only [inR, notSp, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, Bool.not_eq_true'] at chk
    exact ⟨keeps_of_straight hmem, .inl ⟨b, hmem, mem_of_nat_contains chk.1,
      not_mem_of_nat_not_contains chk.2⟩⟩
  · obtain ⟨⟨a, f⟩, hmem, eqA⟩ := List.mem_map.mp (List.mem_of_elem_eq_true inJm)
    have eqPC : a = pc := BitVec.toNat_inj.mp eqA
    subst eqPC
    have chk := List.all_eq_true.mp ok.jumps (a, f) hmem
    simp only [inR, notSp, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at chk
    have stopMem : ∀ x : BitVec 64, stopNats.contains x.toNat = true → x ∈ stopPCs := fun x hx =>
      mem_of_nat_contains (l := stopPCs) hx
    refine ⟨keeps_of_jump hmem, .inr ⟨f, hmem,
      chk.1.1.imp mem_of_nat_contains (stopMem _),
      not_mem_of_nat_not_contains chk.1.2, fun hc => ?_⟩⟩
    have hf := chk.2
    simp only [hc, Bool.true_eq_false, false_or] at hf
    exact ⟨hf.1.imp mem_of_nat_contains (stopMem _), not_mem_of_nat_not_contains hf.2⟩

set_option maxRecDepth 16384 in
private theorem main_table_ok :
    RegionTableOk mainPCs [0x400e89, 0x400e90, 0x400e97, 0x400e9a, 0x400e9d, 0x4009b4] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
private theorem record_table_ok :
    RegionTableOk recordPCs [0x400014, 0x400016, 0x400019, 0x400020, 0x40003b, 0x40003e, 0x400046] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
private theorem wipe_table_ok :
    RegionTableOk wipePCs [0x40005a, 0x40006d, 0x400080, 0x400082] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
private theorem phase_table_ok :
    RegionTableOk phasePCs [0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa,
      0x4011b1, 0x4011b4, 0x4011b7, 0x4011ba, 0x4011c0, 0x401256, 0x405720, 0x4057f5] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
private theorem panic_table_ok :
    RegionTableOk panicPCs [0x405e44, 0x405e34, 0x4003f1] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Generic straight/jump region step helper -/

private theorem region_straight_or_jump_step {region special : List (BitVec 64)}
    (okTable : RegionTableOk region special)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (mem : s.RIP ∈ region) (notSpec : s.RIP ∉ special)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none) :
    Control.selected u ∧ u.RIP ∈ region ∧ PrologueReg u ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep := by
  obtain ⟨keeps, ⟨next, hst, hin, hnp⟩ | ⟨f, hj, ht, htnp, hfall⟩⟩ :=
    straight_lookup_check okTable mem notSpec
  · obtain ⟨selU, ripU⟩ := ReqEndRows.reqEnd_straight_step hst m active rfl step
    exact ⟨selU, ripU ▸ hin, prologueReg_of_not_in (ripU ▸ hnp), stackChange_of_keepPC keeps⟩
  · obtain ⟨selU, _, _, dest⟩ := reqEnd_jump_step hj m active rfl step
    have stopAbsurd : u.RIP ∈ stopPCs → False := by
      intro hs
      have stopDisj : u.RIP = 0x400083 ∨ u.RIP = 0x400eb5 ∨ u.RIP = 0x40105c := by
        simpa [stopPCs] using hs
      exact enterSite_some_at_stop selU stopDisj notStop
    rcases dest with eqT | ⟨hc, eqF⟩
    · rcases ht with inR | inS
      · exact ⟨selU, eqT ▸ inR, prologueReg_of_not_in (eqT ▸ htnp), stackChange_of_keepPC keeps⟩
      · exact (stopAbsurd (eqT ▸ inS)).elim
    · obtain ⟨inRS, hnpF⟩ := hfall hc
      rcases inRS with inR | inS
      · exact ⟨selU, eqF ▸ inR, prologueReg_of_not_in (eqF ▸ hnpF), stackChange_of_keepPC keeps⟩
      · exact (stopAbsurd (eqF ▸ inS)).elim

/-! ### Stepping the crypto call at `0x401256` and inside `LiveCrypto` -/

expose_eqn ProvableZdr.Gate.Contracts.CallSetup.CallStack ProvableZdr.Gate.Proof.CallSetup.returnsToCaller as returnsToCaller_eq

private theorem crypto_call_401256_enters {h s w i u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (active : Control.selected s) (atPC : s.RIP = 0x401256)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ es = [] ∧
      callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 5⟩ :: callStack h ∧
      ∃ (im : CryptoImage) (callE : Edge)
        (c : CertifiedInvocation im callE 0x40125b)
        (r : RamState) (n : Nat),
        LinuxUserProofs.Bridge.Path c.boundary n r c.final ∧ c.live r u := by
  obtain ⟨ord, esEq, selU, ripU, _, _, stkEq⟩ :=
    direct_call_exec (dest := 0x30001240) inv.endpoint.refined.machine active
      (by rw [atPC]; decide +kernel) (by rw [atPC]; decide +kernel) step
  subst esEq
  have notGate : ¬ Control.GateInstruction u := by
    intro gate
    obtain ⟨loc, located, _⟩ := gate.location
    rw [ripU] at located
    have no : ReleasePC.reached 0x30001240 = false := by decide +kernel
    simp [Control.locate, no, guard, bind, Option.bind, failure, Alternative.failure] at located
  have liveU : Control.LiveCrypto (h ++ [⟨s, .run i, u, []⟩]) u :=
    (invU.endpoint.refined.machine.control selU).resolve_left notGate
  obtain ⟨preC, callC, suffixC, imC, retC, histC, issuedC, cCert, edgesC, noRetC, rC, nC, pathC, liveC⟩ := liveU
  have sufEmpty : suffixC = [] := Classical.byContradiction fun nonEmpty => by
    letI : X86.Machine.Bindings := Platform.Profile.bindings 0
    have lastEdge : ⟨s, .run i, u, []⟩ ∈ suffixC := by
      cases hs : suffixC.reverse with
      | nil => exact (nonEmpty (List.reverse_eq_nil_iff.mp hs)).elim
      | cons last rest =>
        have eqSuf : suffixC = rest.reverse ++ [last] := by
          simpa using congrArg List.reverse hs
        rw [eqSuf] at histC
        have eqLast : last = ⟨s, .run i, u, []⟩ := by
          have h1 : h ++ [⟨s, .run i, u, []⟩] = (preC ++ callC :: rest.reverse) ++ [last] := by
            simpa [List.append_assoc] using histC
          exact (List.append_singleton_inj.mp h1).2.symm
        rw [eqSuf, eqLast]
        simp
    have res := CryptoBridge.interval cCert.cert
      (I := fun k => (∃ r', cCert.live r' k) ∨ (k.external.current = some pid1 ∧ k.RIP = cCert.boundary.rip ∧ k.regValue .rsp = cCert.boundary.rsp))
      (fun l => .inl ⟨_, l⟩) (fun d => .inr ⟨let ⟨ref, _⟩ := d.user; ref.selected, d.pc, d.sp⟩)
      cCert.path cCert.entry edgesC
    rcases res with ⟨allAt, _⟩ | ⟨preI, postI, wI, eqI, trI, doneI, _⟩
    · have atE := allAt ⟨s, .run i, u, []⟩ lastEdge
      rcases atE.1 with ⟨rBefore, liveBefore⟩ | ⟨_, ripB, _⟩
      · obtain ⟨bytes, site, _⟩ := cCert.formBytes (cCert.cert.covered liveBefore active.1)
        have ipEq : rBefore.RIP = s.RIP := (cCert.active liveBefore active.1).1.rip
        rw [ipEq, atPC] at site
        obtain ⟨idx, bnd, eqn, _, _⟩ := site
        have hpc : (0x401256 : BitVec 64).toNat = 0x401256 := rfl
        cases imC with
        | p256 =>
          change (0x401256 : BitVec 64).toNat = 0x100000 + idx at eqn
          rw [hpc] at eqn
          have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
          change idx < CryptoBridge.p256Text.lengths.size at bnd
          omega
        | aesGcm =>
          change (0x401256 : BitVec 64).toNat = 0x30000000 + idx at eqn
          rw [hpc] at eqn; omega
        | hkdf =>
          change (0x401256 : BitVec 64).toNat = 0x20000000 + idx at eqn
          rw [hpc] at eqn; omega
      · have prevOrStart : s = callC.after ∨ ∃ prev ∈ suffixC, prev.after = s := by
          have go {a xs b} (tr : CryptoBridge.Edges pid1 (fun _ _ _ => True) a xs b)
              {x} (mem : x ∈ xs) : x.before = a ∨ ∃ prev ∈ xs, prev.after = x.before := by
            induction tr with
            | nil => cases mem
            | @cons k d v e' tail b' st al rest ih =>
              rcases List.mem_cons.mp mem with rfl | later
              · exact .inl rfl
              · rcases ih later with eqV | ⟨pr, hp, eqP⟩
                · exact .inr ⟨⟨k, d, v, e'⟩, List.mem_cons_self, eqV.symm⟩
                · exact .inr ⟨pr, List.mem_cons_of_mem _ hp, eqP⟩
          exact go edgesC lastEdge
        rcases prevOrStart with eqStart | ⟨prev, memPrev, eqPrev⟩
        · exact cCert.inside cCert.entry (eqStart ▸ active.1) ⟨eqStart ▸ ripB, eqStart ▸ ‹_›⟩
        · exact noRetC prev memPrev (eqPrev ▸ active.1) ⟨eqPrev ▸ ripB, eqPrev ▸ ‹_›⟩
    · have doneSel : wI.external.current = some pid1 := let ⟨ref, _⟩ := doneI.user; ref.selected
      have preNonEmpty : preI ≠ [] := by
        intro empty
        subst empty
        cases trI
        exact cCert.inside cCert.entry doneSel ⟨doneI.pc, doneI.sp⟩
      cases hr : preI.reverse with
      | nil => exact (preNonEmpty (List.reverse_eq_nil_iff.mp hr)).elim
      | cons lastP initP =>
        have eqPre : preI = initP.reverse ++ [lastP] := by simpa using congrArg List.reverse hr
        have memLast : lastP ∈ suffixC := by rw [eqI, eqPre]; simp
        have afterW : lastP.after = wI := by
          have go {a xs} {z : Edge} {b} (tr : CryptoBridge.Edges pid1 (fun _ _ _ => True) a (xs ++ [z]) b) : z.after = b := by
            induction xs generalizing a with
            | nil => cases tr with | cons _ _ rest => cases rest; rfl
            | cons _ _ ih => cases tr with | cons _ _ rest => exact ih rest
          exact go (eqPre ▸ trI)
        exact noRetC lastP memLast (afterW ▸ doneSel) ⟨afterW ▸ doneI.pc, afterW ▸ doneI.sp⟩
  subst sufEmpty
  have eqCall : callC = ⟨s, .run i, u, []⟩ := by
    have h1 : h ++ [⟨s, .run i, u, []⟩] = preC ++ [callC] := by simpa using histC
    exact (List.append_singleton_inj.mp h1).2.symm
  have retEq : retC = 0x40125b := by
    have mem := issuedC.call
    rw [eqCall] at mem
    simp only at mem
    rw [atPC, ripU] at mem
    have check : ReleasePC.cryptoCalls.all (fun row =>
        !(row.1 == (0x401256 : BitVec 64).toNat && row.2.1 == (0x30001240 : BitVec 64).toNat) ||
        row.2.2 == 0x40125b) = true := by decide +kernel
    have hrow := List.all_eq_true.mp check _ mem
    simpa using hrow
  subst retEq
  exact ⟨selU, rfl, stkEq, imC, callC, cCert, rC, nC, pathC, liveC⟩

private theorem crypto_site_not_reached {im : CryptoImage} {pc : Nat} {bytes : List UInt8}
    (site : im.text.Site pc bytes) : ReleasePC.reached pc = false := by
  cases h : ReleasePC.reached pc with
  | false => rfl
  | true =>
    exfalso
    have bnds := reached_bounds h
    obtain ⟨i, bound, eqn, _, _⟩ := site
    cases im with
    | p256 =>
      change pc = 0x100000 + i at eqn
      change i < CryptoBridge.p256Text.lengths.size at bound
      have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
      omega
    | aesGcm =>
      change pc = 0x30000000 + i at eqn
      omega
    | hkdf =>
      change pc = 0x20000000 + i at eqn
      omega

/-! ### Main forward step preservation for `SoloReqInv` (split per region) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 32768 in
private theorem soloReqInv_step_main
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv)
    {base h s w i u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (pc : s.RIP ∈ mainPCs) (stk : callStack h = base) (reg : PrologueReg s) :
    SoloReqInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have finish {regU : SoloReqRegion base (h ++ [e]) u} (selU : Control.selected u) :
      SoloReqInv base (h ++ [e]) u :=
    ⟨solo_of_selected invU selU noChildU, noChildU, regU⟩
  have m := inv.endpoint.refined.machine
  by_cases h89 : s.RIP = 0x400e89
  · obtain ⟨holds, _⟩ := ReqEndRows.row400e89.step m sel h89 step
    have selU := selected_of_tables sel (CryptoBridge.kernelTables_of_effect holds)
    have ripU : u.RIP = 0x400e90 := holds.rip
    have r12U : u.regValue .r12 = s.regValue .r12 :=
      holds.agrees.agree (.reg 12) (reg_not_in_movR64Imm32 (t := s) (by decide)) rfl
    have stkU : callStack (h ++ [e]) = base := by
      rw [callStack_snoc, stackChange_of_keepPC (by rw [h89]; decide +kernel)]; exact stk
    exact finish selU (regU := .main (by rw [ripU]; decide) stkU
      ⟨fun _ => r12U ▸ reg.1 (by simp [h89]), fun h => by rw [ripU] at h; exact ((by decide : (0x400e90 : BitVec 64) ∉ _) h).elim,
       fun h => by rw [ripU] at h; exact ((by decide : (0x400e90 : BitVec 64) ∉ _) h).elim,
       fun h => by rw [ripU] at h; exact ((by decide : (0x400e90 : BitVec 64) ≠ 0x4011ba) h).elim⟩)
  · by_cases h90 : s.RIP = 0x400e90
    · obtain ⟨holds, _⟩ := ReqEndRows.row400e90.step m sel h90 step
      have selU := selected_of_tables sel (CryptoBridge.kernelTables_of_effect holds)
      have ripU : u.RIP = 0x400e97 := holds.rip
      have r12U : u.regValue .r12 = s.regValue .r12 :=
        holds.agrees.agree (.reg 12) (reg_not_in_movR64Imm32 (t := s) (by decide)) rfl
      have stkU : callStack (h ++ [e]) = base := by
        rw [callStack_snoc, stackChange_of_keepPC (by rw [h90]; decide +kernel)]; exact stk
      exact finish selU (regU := .main (by rw [ripU]; decide) stkU
        ⟨fun _ => r12U ▸ reg.1 (by simp [h90]), fun h => by rw [ripU] at h; exact ((by decide : (0x400e97 : BitVec 64) ∉ _) h).elim,
         fun h => by rw [ripU] at h; exact ((by decide : (0x400e97 : BitVec 64) ∉ _) h).elim,
         fun h => by rw [ripU] at h; exact ((by decide : (0x400e97 : BitVec 64) ≠ 0x4011ba) h).elim⟩)
    · by_cases h97 : s.RIP = 0x400e97
      · obtain ⟨holds, _⟩ := ReqEndRows.row400e97.step m sel h97 step
        have selU := selected_of_tables sel (CryptoBridge.kernelTables_of_effect holds)
        have ripU : u.RIP = 0x400e9a := holds.rip
        have rdxU : (u.regValue .rdx).setWidth 32 = (s.regValue .r12).setWidth 32 := by
          have w := holds.writes
          change u.regValue .rdx = ((s.regValue .r12).setWidth 32).setWidth 64 at w
          rw [w]
          apply BitVec.toNat_inj.mp
          have hlt : ((s.regValue .r12).setWidth 32).toNat < 2 ^ 32 := BitVec.isLt _
          simp only [BitVec.toNat_setWidth]
          omega
        have stkU : callStack (h ++ [e]) = base := by
          rw [callStack_snoc, stackChange_of_keepPC (by rw [h97]; decide +kernel)]; exact stk
        exact finish selU (regU := .main (by rw [ripU]; decide) stkU
          ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x400e9a : BitVec 64) ∉ _) h).elim,
           fun _ => rdxU ▸ reg.1 (by simp [h97]),
           fun h => by rw [ripU] at h; exact ((by decide : (0x400e9a : BitVec 64) ∉ _) h).elim,
           fun h => by rw [ripU] at h; exact ((by decide : (0x400e9a : BitVec 64) ≠ 0x4011ba) h).elim⟩)
      · by_cases h9a : s.RIP = 0x400e9a
        · obtain ⟨holds, _⟩ := ReqEndRows.row400e9a.step m sel h9a step
          have selU := selected_of_tables sel (CryptoBridge.kernelTables_of_effect holds)
          have ripU : u.RIP = 0x400e9d := holds.rip
          have rdxU : u.regValue .rdx = s.regValue .rdx :=
            holds.agrees.agree (.reg 2) (reg_not_in_movR64R64 (by decide)) rfl
          have stkU : callStack (h ++ [e]) = base := by
            rw [callStack_snoc, stackChange_of_keepPC (by rw [h9a]; decide +kernel)]; exact stk
          exact finish selU (regU := .main (by rw [ripU]; decide) stkU
            ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x400e9d : BitVec 64) ∉ _) h).elim,
             fun _ => rdxU ▸ reg.2.1 (by simp [h9a]),
             fun h => by rw [ripU] at h; exact ((by decide : (0x400e9d : BitVec 64) ∉ _) h).elim,
             fun h => by rw [ripU] at h; exact ((by decide : (0x400e9d : BitVec 64) ≠ 0x4011ba) h).elim⟩)
        · by_cases h9d : s.RIP = 0x400e9d
          · obtain ⟨_, esEq, selU, ripU, _, regs, stkU⟩ :=
              direct_call_exec (dest := 0x400014) m sel (by rw [h9d]; decide +kernel) (by rw [h9d]; decide +kernel) step
            have rdxU : u.regValue .rdx = s.regValue .rdx := regs 2 (by decide)
            have contEq : (⟨⟨s, .run i, u, []⟩, 5⟩ : CallFrame).continuation = 0x400ea2 := by
              unfold CallFrame.continuation; dsimp only; rw [h9d]; decide
            exact finish selU (regU := .record (by rw [ripU]; decide) _ (stk ▸ stkU) contEq
              ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x400014 : BitVec 64) ∉ _) h).elim,
               fun _ => rdxU ▸ reg.2.1 (by simp [h9d]),
               fun h => by rw [ripU] at h; exact ((by decide : (0x400014 : BitVec 64) ∉ _) h).elim,
               fun h => by rw [ripU] at h; exact ((by decide : (0x400014 : BitVec 64) ≠ 0x4011ba) h).elim⟩)
          · by_cases h9b4 : s.RIP = 0x4009b4
            · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
                rw [h9b4]; decide +kernel
              obtain ⟨fM, older, headM, topM⟩ := retAligned inv sel (by rw [h9b4]; decide) (by rw [h9b4]; decide) opC3
              have contM := gate_main_ret_frame onlyStart replyFrame resumeFrame liveFrames retAligned machine
                inv sel h9b4 headM
              have savedM := liveFrames inv fM (headM ▸ List.mem_cons_self)
              obtain ⟨ripU, _, ext⟩ := gate_ret_step m sel (by rw [h9b4]; decide) (by rw [h9b4]; decide) opC3 step
              have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
              exact finish selU (regU := .startExit (ripU.trans ((savedM.stackTop_eq sel topM).trans contM)))
            · have notSpec : s.RIP ∉ ([0x400e89, 0x400e90, 0x400e97, 0x400e9a, 0x400e9d, 0x4009b4] : List (BitVec 64)) := by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨h89, h90, h97, h9a, h9d, h9b4⟩
              obtain ⟨selU, inR, regU, keep⟩ :=
                region_straight_or_jump_step main_table_ok m sel pc notSpec step notStop
              have stkU : callStack (h ++ [e]) = base := by rw [callStack_snoc, keep]; exact stk
              exact finish selU (regU := .main inR stkU regU)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 32768 in
private theorem soloReqInv_step_record
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    {base h s w i u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (pc : s.RIP ∈ recordPCs) (f_rec : CallFrame) (stk : callStack h = f_rec :: base)
    (recCont : f_rec.continuation = 0x400ea2) (reg : PrologueReg s) :
    SoloReqInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have finish {regU : SoloReqRegion base (h ++ [e]) u} (selU : Control.selected u) :
      SoloReqInv base (h ++ [e]) u :=
    ⟨solo_of_selected invU selU noChildU, noChildU, regU⟩
  have m := inv.endpoint.refined.machine
  by_cases h14 : s.RIP = 0x400014
  · obtain ⟨holds, _⟩ := ReqEndRows.row400014.step m sel h14 step
    have selU := selected_of_tables sel (CryptoBridge.kernelTables_of_effect holds)
    have ripU : u.RIP = 0x400016 := holds.rip
    have rdxU : u.regValue .rdx = s.regValue .rdx :=
      holds.agrees.agree (.reg 2) (reg_not_in_pushR64 (by decide)) rfl
    have stkU : callStack (h ++ [e]) = f_rec :: base := by
      rw [callStack_snoc, stackChange_of_keepPC (by rw [h14]; decide +kernel)]; exact stk
    exact finish selU (regU := .record (by rw [ripU]; decide) f_rec stkU recCont
      ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x400016 : BitVec 64) ∉ _) h).elim,
       fun _ => rdxU ▸ reg.2.1 (by simp [h14]),
       fun h => by rw [ripU] at h; exact ((by decide : (0x400016 : BitVec 64) ∉ _) h).elim,
       fun h => by rw [ripU] at h; exact ((by decide : (0x400016 : BitVec 64) ≠ 0x4011ba) h).elim⟩)
  · by_cases h16 : s.RIP = 0x400016
    · obtain ⟨holds, _⟩ := ReqEndRows.row400016.step m sel h16 step
      have selU := selected_of_tables sel (CryptoBridge.kernelTables_of_effect holds)
      have ripU : u.RIP = 0x400019 := holds.rip
      have rdxU : u.regValue .rdx = s.regValue .rdx :=
        holds.agrees.agree (.reg 2) (reg_not_in_movR64R64 (by decide)) rfl
      have stkU : callStack (h ++ [e]) = f_rec :: base := by
        rw [callStack_snoc, stackChange_of_keepPC (by rw [h16]; decide +kernel)]; exact stk
      exact finish selU (regU := .record (by rw [ripU]; decide) f_rec stkU recCont
        ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x400019 : BitVec 64) ∉ _) h).elim,
         fun _ => rdxU ▸ reg.2.1 (by simp [h16]),
         fun h => by rw [ripU] at h; exact ((by decide : (0x400019 : BitVec 64) ∉ _) h).elim,
         fun h => by rw [ripU] at h; exact ((by decide : (0x400019 : BitVec 64) ≠ 0x4011ba) h).elim⟩)
    · by_cases h19 : s.RIP = 0x400019
      · obtain ⟨holds, _⟩ := ReqEndRows.row400019.step m sel h19 step
        have selU := selected_of_tables sel (CryptoBridge.kernelTables_of_effect holds)
        have ripU : u.RIP = 0x400020 := holds.rip
        have rdxU : u.regValue .rdx = s.regValue .rdx :=
          holds.agrees.agree (.reg 2) (reg_not_in_leaR64 (by decide)) rfl
        have stkU : callStack (h ++ [e]) = f_rec :: base := by
          rw [callStack_snoc, stackChange_of_keepPC (by rw [h19]; decide +kernel)]; exact stk
        exact finish selU (regU := .record (by rw [ripU]; decide) f_rec stkU recCont
          ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x400020 : BitVec 64) ∉ _) h).elim,
           fun _ => rdxU ▸ reg.2.1 (by simp [h19]),
           fun h => by rw [ripU] at h; exact ((by decide : (0x400020 : BitVec 64) ∉ _) h).elim,
           fun h => by rw [ripU] at h; exact ((by decide : (0x400020 : BitVec 64) ≠ 0x4011ba) h).elim⟩)
      · by_cases h20 : s.RIP = 0x400020
        · obtain ⟨_, _, selU, ripU, _, regs, stkU⟩ :=
            direct_call_exec (dest := 0x4011a0) m sel (by rw [h20]; decide +kernel) (by rw [h20]; decide +kernel) step
          have rdxU : u.regValue .rdx = s.regValue .rdx := regs 2 (by decide)
          have contEq : (⟨⟨s, .run i, u, []⟩, 5⟩ : CallFrame).continuation = 0x400025 := by
            unfold CallFrame.continuation; dsimp only; rw [h20]; decide
          exact finish selU (regU := .phase (by rw [ripU]; decide) _ f_rec (stk ▸ stkU) contEq recCont
            ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x4011a0 : BitVec 64) ∉ _) h).elim,
             fun _ => rdxU ▸ reg.2.1 (by simp [h20]),
             fun h => by rw [ripU] at h; exact ((by decide : (0x4011a0 : BitVec 64) ∉ _) h).elim,
             fun h => by rw [ripU] at h; exact ((by decide : (0x4011a0 : BitVec 64) ≠ 0x4011ba) h).elim⟩)
        · by_cases h3b : s.RIP = 0x40003b
          · obtain ⟨selU, ripU⟩ := record_stosq_step m sel h3b step
            have stkU : callStack (h ++ [e]) = f_rec :: base := by
              rw [callStack_snoc, stackChange_of_keepPC (by rw [h3b]; decide +kernel)]; exact stk
            rcases ripU with eq3b | eq3e
            · exact finish selU (regU := .record (by rw [eq3b]; decide) f_rec stkU recCont
                (prologueReg_of_not_in (by rw [eq3b]; decide)))
            · exact finish selU (regU := .record (by rw [eq3e]; decide) f_rec stkU recCont
                (prologueReg_of_not_in (by rw [eq3e]; decide)))
          · by_cases h3e : s.RIP = 0x40003e
            · obtain ⟨_, _, selU, ripU, _, _, stkU⟩ :=
                direct_call_exec (dest := 0x400047) m sel (by rw [h3e]; decide +kernel) (by rw [h3e]; decide +kernel) step
              have contEq : (⟨⟨s, .run i, u, []⟩, 5⟩ : CallFrame).continuation = 0x400043 := by
                unfold CallFrame.continuation; dsimp only; rw [h3e]; decide
              exact finish selU (regU := .wipe (by rw [ripU]; decide) _ f_rec (stk ▸ stkU) contEq recCont)
            · by_cases h46 : s.RIP = 0x400046
              · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
                  rw [h46]; decide +kernel
                obtain ⟨f', tail', head', top'⟩ := retAligned inv sel (by rw [h46]; decide) (by rw [h46]; decide) opC3
                obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
                have saved := liveFrames inv f_rec (stk ▸ List.mem_cons_self)
                obtain ⟨_, pop, ripU, _, ext⟩ := gate_ret_execution m sel (by rw [h46]; decide) (by rw [h46]; decide) opC3 step
                have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
                have eqEa2 : u.RIP = 0x400ea2 := ripU.trans ((saved.stackTop_eq sel top').trans recCont)
                have stkU : callStack (h ++ [e]) = base := by
                  rw [callStack_snoc, pop]; simp [adjustStack, stk]
                exact finish selU (regU := .main (by rw [eqEa2]; decide) stkU
                  (prologueReg_of_not_in (by rw [eqEa2]; decide)))
              · have notSpec : s.RIP ∉ ([0x400014, 0x400016, 0x400019, 0x400020, 0x40003b, 0x40003e, 0x400046] : List (BitVec 64)) := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨h14, h16, h19, h20, h3b, h3e, h46⟩
                obtain ⟨selU, inR, regU, keep⟩ :=
                  region_straight_or_jump_step record_table_ok m sel pc notSpec step notStop
                have stkU : callStack (h ++ [e]) = f_rec :: base := by rw [callStack_snoc, keep]; exact stk
                exact finish selU (regU := .record inR f_rec stkU recCont regU)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 32768 in
private theorem soloReqInv_step_wipe
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    {base h s w i u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (pc : s.RIP ∈ wipePCs) (f_wipe f_rec : CallFrame) (stk : callStack h = f_wipe :: f_rec :: base)
    (wipeCont : f_wipe.continuation = 0x400043) (recCont : f_rec.continuation = 0x400ea2) :
    SoloReqInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have finish {regU : SoloReqRegion base (h ++ [e]) u} (selU : Control.selected u) :
      SoloReqInv base (h ++ [e]) u :=
    ⟨solo_of_selected invU selU noChildU, noChildU, regU⟩
  have m := inv.endpoint.refined.machine
  by_cases h5a : s.RIP = 0x40005a
  · obtain ⟨ripU, _, ext, _, _⟩ := image_wipe_run m sel .p256 (by decide) h5a step
    have selU := selected_of_tables sel (by unfold KernelTables; rw [ext])
    have stkU : callStack (h ++ [e]) = f_wipe :: f_rec :: base := by
      rw [callStack_snoc, stackChange_of_keepPC (by rw [h5a]; decide +kernel)]; exact stk
    rcases ripU with eqSame | eqNext
    · exact finish selU (regU := .wipe (by rw [eqSame, h5a]; decide) f_wipe f_rec stkU wipeCont recCont)
    · exact finish selU (regU := .wipe (by rw [eqNext, h5a]; decide) f_wipe f_rec stkU wipeCont recCont)
  · by_cases h6d : s.RIP = 0x40006d
    · obtain ⟨ripU, _, ext, _, _⟩ := image_wipe_run m sel .hkdf (by decide) h6d step
      have selU := selected_of_tables sel (by unfold KernelTables; rw [ext])
      have stkU : callStack (h ++ [e]) = f_wipe :: f_rec :: base := by
        rw [callStack_snoc, stackChange_of_keepPC (by rw [h6d]; decide +kernel)]; exact stk
      rcases ripU with eqSame | eqNext
      · exact finish selU (regU := .wipe (by rw [eqSame, h6d]; decide) f_wipe f_rec stkU wipeCont recCont)
      · exact finish selU (regU := .wipe (by rw [eqNext, h6d]; decide) f_wipe f_rec stkU wipeCont recCont)
    · by_cases h80 : s.RIP = 0x400080
      · obtain ⟨ripU, _, ext, _, _⟩ := image_wipe_run m sel .aes (by decide) h80 step
        have selU := selected_of_tables sel (by unfold KernelTables; rw [ext])
        have stkU : callStack (h ++ [e]) = f_wipe :: f_rec :: base := by
          rw [callStack_snoc, stackChange_of_keepPC (by rw [h80]; decide +kernel)]; exact stk
        rcases ripU with eqSame | eqNext
        · exact finish selU (regU := .wipe (by rw [eqSame, h80]; decide) f_wipe f_rec stkU wipeCont recCont)
        · exact finish selU (regU := .wipe (by rw [eqNext, h80]; decide) f_wipe f_rec stkU wipeCont recCont)
      · by_cases h82 : s.RIP = 0x400082
        · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
            rw [h82]; decide +kernel
          obtain ⟨f', tail', head', top'⟩ := retAligned inv sel (by rw [h82]; decide) (by rw [h82]; decide) opC3
          obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
          have saved := liveFrames inv f_wipe (stk ▸ List.mem_cons_self)
          obtain ⟨_, pop, ripU, _, ext⟩ := gate_ret_execution m sel (by rw [h82]; decide) (by rw [h82]; decide) opC3 step
          have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
          have eq43 : u.RIP = 0x400043 := ripU.trans ((saved.stackTop_eq sel top').trans wipeCont)
          have stkU : callStack (h ++ [e]) = f_rec :: base := by
            rw [callStack_snoc, pop]; simp [adjustStack, stk]
          exact finish selU (regU := .record (by rw [eq43]; decide) f_rec stkU recCont
            (prologueReg_of_not_in (by rw [eq43]; decide)))
        · have notSpec : s.RIP ∉ ([0x40005a, 0x40006d, 0x400080, 0x400082] : List (BitVec 64)) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨h5a, h6d, h80, h82⟩
          obtain ⟨selU, inR, _, keep⟩ :=
            region_straight_or_jump_step wipe_table_ok m sel pc notSpec step notStop
          have stkU : callStack (h ++ [e]) = f_wipe :: f_rec :: base := by rw [callStack_snoc, keep]; exact stk
          exact finish selU (regU := .wipe inR f_wipe f_rec stkU wipeCont recCont)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 32768 in
private theorem soloReqInv_step_phase
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    {base h s w i u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (pc : s.RIP ∈ phasePCs) (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400ea2) (reg : PrologueReg s) :
    SoloReqInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have finish {regU : SoloReqRegion base (h ++ [e]) u} (selU : Control.selected u) :
      SoloReqInv base (h ++ [e]) u :=
    ⟨solo_of_selected invU selU noChildU, noChildU, regU⟩
  have m := inv.endpoint.refined.machine
  have keepRdxStep {row : GateEffectSite} {nxt : BitVec 64}
      (atRow : s.RIP = row.pc) (hrip : ∀ t, (row.effect t).rip = nxt)
      (hkeep : ∀ t, Component.reg 2 ∉ (row.effect t).components)
      (inRdx : s.RIP ∈ ([0x400e9a, 0x400e9d, 0x400014, 0x400016, 0x400019, 0x400020,
        0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4] : List (BitVec 64)))
      (nxtInPhase : nxt ∈ phasePCs)
      (nxtNotR12 : nxt ∉ ([0x400e89, 0x400e90, 0x400e97] : List (BitVec 64)))
      (nxtNotAx : nxt ∉ ([0x4011b7, 0x4011ba, 0x4011c0] : List (BitVec 64)))
      (kpc : gateKeepsFrames s.RIP.toNat = true) :
      SoloReqInv base (h ++ [e]) u := by
    obtain ⟨holds, _⟩ := row.step m sel atRow step
    have selU := selected_of_tables sel (CryptoBridge.kernelTables_of_effect holds)
    have ripU : u.RIP = nxt := holds.rip.trans (hrip _)
    have rdxU : u.regValue .rdx = s.regValue .rdx := holds.agrees.agree (.reg 2) (hkeep _) rfl
    have stkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
      rw [callStack_snoc, stackChange_of_keepPC (e := e) kpc]; exact stk
    exact finish selU (regU := .phase (ripU ▸ nxtInPhase) f_phase f_rec stkU phCont recCont
      ⟨fun h => (nxtNotR12 (ripU ▸ h)).elim, fun _ => rdxU ▸ reg.2.1 inRdx,
       fun h => (nxtNotAx (ripU ▸ h)).elim, fun h => (nxtNotAx (by simp [ripU ▸ h])).elim⟩)
  by_cases ha0 : s.RIP = 0x4011a0
  · exact keepRdxStep (row := ReqEndRows.row4011a0) (nxt := 0x4011a1) ha0 (fun _ => rfl)
      (fun _ => reg_not_in_pushR64 (by decide))
      (by rw [ha0]; decide) (by decide) (by decide) (by decide) (by rw [ha0]; decide +kernel)
  · by_cases ha1 : s.RIP = 0x4011a1
    · exact keepRdxStep (row := ReqEndRows.row4011a1) (nxt := 0x4011a3) ha1 (fun _ => rfl)
        (fun _ => reg_not_in_pushR64 (by decide))
        (by rw [ha1]; decide) (by decide) (by decide) (by decide) (by rw [ha1]; decide +kernel)
    · by_cases ha3 : s.RIP = 0x4011a3
      · exact keepRdxStep (row := ReqEndRows.row4011a3) (nxt := 0x4011a5) ha3 (fun _ => rfl)
          (fun _ => reg_not_in_pushR64 (by decide))
          (by rw [ha3]; decide) (by decide) (by decide) (by decide) (by rw [ha3]; decide +kernel)
      · by_cases ha5 : s.RIP = 0x4011a5
        · exact keepRdxStep (row := ReqEndRows.row4011a5) (nxt := 0x4011a7) ha5 (fun _ => rfl)
            (fun _ => reg_not_in_pushR64 (by decide))
            (by rw [ha5]; decide) (by decide) (by decide) (by decide) (by rw [ha5]; decide +kernel)
        · by_cases ha7 : s.RIP = 0x4011a7
          · exact keepRdxStep (row := ReqEndRows.row4011a7) (nxt := 0x4011a9) ha7 (fun _ => rfl)
              (fun _ => reg_not_in_pushR64 (by decide))
              (by rw [ha7]; decide) (by decide) (by decide) (by decide) (by rw [ha7]; decide +kernel)
          · by_cases ha9 : s.RIP = 0x4011a9
            · exact keepRdxStep (row := ReqEndRows.row4011a9) (nxt := 0x4011aa) ha9 (fun _ => rfl)
                (fun _ => reg_not_in_pushR64 (by decide))
                (by rw [ha9]; decide) (by decide) (by decide) (by decide) (by rw [ha9]; decide +kernel)
            · by_cases haa : s.RIP = 0x4011aa
              · exact keepRdxStep (row := ReqEndRows.row4011aa) (nxt := 0x4011b1) haa (fun _ => rfl)
                  (fun _ => reg_not_in_subR64Imm32 (by decide))
                  (by rw [haa]; decide) (by decide) (by decide) (by decide) (by rw [haa]; decide +kernel)
              · by_cases hb1 : s.RIP = 0x4011b1
                · exact keepRdxStep (row := ReqEndRows.row4011b1) (nxt := 0x4011b4) hb1 (fun _ => rfl)
                    (fun _ => reg_not_in_movR64R64 (by decide))
                    (by rw [hb1]; decide) (by decide) (by decide) (by decide) (by rw [hb1]; decide +kernel)
                · by_cases hb4 : s.RIP = 0x4011b4
                  · obtain ⟨tables, axEq, _, _, _⟩ := dispatcher_lea_registers m sel hb4 step
                    obtain ⟨_, ripU⟩ := ReqEndRows.step4011b4 m sel hb4 step
                    have selU := selected_of_tables sel tables
                    have axU : u.regValue .rax = 1 ∨ u.regValue .rax = 5 := by
                      rcases reg.2.1 (by rw [hb4]; decide) with h2 | h6
                      · left; rw [axEq, h2]; decide
                      · right; rw [axEq, h6]; decide
                    have stkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
                      rw [callStack_snoc, stackChange_of_keepPC (by rw [hb4]; decide +kernel)]; exact stk
                    exact finish selU (regU := .phase (by rw [ripU]; decide) f_phase f_rec stkU phCont recCont
                      ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x4011b7 : BitVec 64) ∉ _) h).elim,
                       fun h => by rw [ripU] at h; exact ((by decide : (0x4011b7 : BitVec 64) ∉ _) h).elim,
                       fun _ => axU,
                       fun h => by rw [ripU] at h; exact ((by decide : (0x4011b7 : BitVec 64) ≠ 0x4011ba) h).elim⟩)
                  · by_cases hb7 : s.RIP = 0x4011b7
                    · obtain ⟨selU, ripU, axU, cfU⟩ := reqEnd_cmp_step m sel hb7 (reg.2.2.1 (by simp [hb7])) step
                      have stkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
                        rw [callStack_snoc, stackChange_of_keepPC (by rw [hb7]; decide +kernel)]; exact stk
                      exact finish selU (regU := .phase (by rw [ripU]; decide) f_phase f_rec stkU phCont recCont
                        ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x4011ba : BitVec 64) ∉ _) h).elim,
                         fun h => by rw [ripU] at h; exact ((by decide : (0x4011ba : BitVec 64) ∉ _) h).elim,
                         fun _ => axU, fun _ => cfU⟩)
                    · by_cases hba : s.RIP = 0x4011ba
                      · obtain ⟨selU, ripU, axU⟩ := reqEnd_ja_step m sel hba (reg.2.2.2 hba) step
                        have stkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
                          rw [callStack_snoc, stackChange_of_keepPC (by rw [hba]; decide +kernel)]; exact stk
                        exact finish selU (regU := .phase (by rw [ripU]; decide) f_phase f_rec stkU phCont recCont
                          ⟨fun h => by rw [ripU] at h; exact ((by decide : (0x4011c0 : BitVec 64) ∉ _) h).elim,
                           fun h => by rw [ripU] at h; exact ((by decide : (0x4011c0 : BitVec 64) ∉ _) h).elim,
                           fun _ => axU ▸ reg.2.2.1 (by simp [hba]),
                           fun h => by rw [ripU] at h; exact ((by decide : (0x4011c0 : BitVec 64) ≠ 0x4011ba) h).elim⟩)
                      · by_cases hc0 : s.RIP = 0x4011c0
                        · obtain ⟨selU, ripU⟩ := reqEnd_indirect_step inv sel hc0 (reg.2.2.1 (by simp [hc0])) step
                          have stkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
                            rw [callStack_snoc, stackChange_of_keepPC (by rw [hc0]; decide +kernel)]; exact stk
                          exact finish selU (regU := .phase (by rw [ripU]; decide) f_phase f_rec stkU phCont recCont
                            (prologueReg_of_not_in (by rw [ripU]; decide)))
                        · by_cases h256 : s.RIP = 0x401256
                          · obtain ⟨selU, esEq, stkU, imC, callC, cCert, rC, nC, pathC, liveC⟩ :=
                              crypto_call_401256_enters inv invU sel h256 step
                            exact finish selU (regU := .crypto imC callC cCert rC nC pathC liveC _ f_phase f_rec
                              (stk ▸ stkU) phCont recCont)
                          · by_cases h720 : s.RIP = 0x405720
                            · obtain ⟨_, _, selU, ripU, _, _, _⟩ :=
                                direct_call_exec (dest := 0x405e40) m sel (by rw [h720]; decide +kernel) (by rw [h720]; decide +kernel) step
                              exact finish selU (regU := .panic (by rw [ripU]; decide))
                            · by_cases h7f5 : s.RIP = 0x4057f5
                              · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
                                  rw [h7f5]; decide +kernel
                                obtain ⟨f', tail', head', top'⟩ :=
                                  retAligned inv sel (by rw [h7f5]; decide) (by rw [h7f5]; decide) opC3
                                obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
                                have saved := liveFrames inv f_phase (stk ▸ List.mem_cons_self)
                                obtain ⟨_, pop, ripU, _, ext⟩ :=
                                  gate_ret_execution m sel (by rw [h7f5]; decide) (by rw [h7f5]; decide) opC3 step
                                have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
                                have eq25 : u.RIP = 0x400025 := ripU.trans ((saved.stackTop_eq sel top').trans phCont)
                                have stkU : callStack (h ++ [e]) = f_rec :: base := by
                                  rw [callStack_snoc, pop]; simp [adjustStack, stk]
                                exact finish selU (regU := .record (by rw [eq25]; decide) f_rec stkU recCont
                                  (prologueReg_of_not_in (by rw [eq25]; decide)))
                              · have notSpec : s.RIP ∉ ([0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7,
                                    0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4, 0x4011b7, 0x4011ba, 0x4011c0,
                                    0x401256, 0x405720, 0x4057f5] : List (BitVec 64)) := by
                                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                                  exact ⟨ha0, ha1, ha3, ha5, ha7, ha9, haa, hb1, hb4, hb7, hba, hc0, h256, h720, h7f5⟩
                                obtain ⟨selU, inR, regU, keep⟩ :=
                                  region_straight_or_jump_step phase_table_ok m sel pc notSpec step notStop
                                have stkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
                                  rw [callStack_snoc, keep]; exact stk
                                exact finish selU (regU := .phase inR f_phase f_rec stkU phCont recCont regU)

set_option maxHeartbeats 400000 in
private theorem soloReqInv_step_crypto
    {base h s i u es}
    (step : Engine.step P s (.run i) = .next u es)
    (solo : Solo pid1 s) (sel : Control.selected s)
    (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (imC : CryptoImage) (callC : Edge)
    (cCert : CertifiedInvocation imC callC 0x40125b) (rC : RamState) (nC : Nat)
    (pathC : LinuxUserProofs.Bridge.Path cCert.boundary nC rC cCert.final)
    (liveC : cCert.live rC s)
    (f_crypto f_phase f_rec : CallFrame) (stk : callStack h = f_crypto :: f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400ea2) :
    SoloReqInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have form := cCert.cert.covered liveC solo.current
  have sNotReached : ReleasePC.reached s.RIP.toNat = false := by
    obtain ⟨bytes, site, _⟩ := cCert.formBytes form
    have ipEq : rC.RIP = s.RIP := (cCert.active liveC solo.current).1.rip
    exact crypto_site_not_reached (ipEq ▸ site)
  have sNotStop : (s.RIP.toNat == 0x400083) = false := by
    cases hst : (s.RIP.toNat == 0x400083)
    · rfl
    · have eq : s.RIP.toNat = 0x400083 := beq_iff_eq.mp hst
      rw [eq] at sNotReached
      have bad : (true : Bool) = false := (by decide +kernel : ReleasePC.reached 0x400083 = true).symm.trans sNotReached
      cases bad
  have sNotCall : gateCallLength s.RIP.toNat = none := by
    simp [gateCallLength, sNotReached, guard, failure, Alternative.failure]
  cases pathC with
  | next first rest =>
    obtain ⟨v, ord, nextLive⟩ := cCert.cert.advance liveC solo.current form first i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have soloU := solo.of_tables (cCert.ownFrame liveC ord).tables
    have selU := selected_of_solo soloU
    have uNotReached : ReleasePC.reached u.RIP.toNat = false := by
      obtain ⟨bytes, site, _⟩ := cCert.formBytes (cCert.cert.covered nextLive soloU.current)
      have ipEq := (cCert.active nextLive soloU.current).1.rip
      exact crypto_site_not_reached (ipEq ▸ site)
    have keep : stackChange e = .keep := by
      classical
      unfold stackChange
      dsimp only [e]
      rw [if_pos ⟨sel, ord⟩, sNotStop, if_neg Bool.false_ne_true, sNotCall]
      dsimp only
      rw [returnsToCaller_eq, sNotReached, if_neg Bool.false_ne_true, uNotReached]
      rfl
    have stkU : callStack (h ++ [e]) = f_crypto :: f_phase :: f_rec :: base := by
      rw [callStack_snoc, keep]; exact stk
    exact ⟨soloU, noChildU, .crypto imC callC cCert _ _ rest nextLive f_crypto f_phase f_rec stkU phCont recCont⟩
  | last lastStep =>
    obtain ⟨v, ord, done⟩ := cCert.cert.finish liveC solo.current form lastStep i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have soloU := solo.of_tables (cCert.ownFrame liveC ord).tables
    have selU := selected_of_solo soloU
    have ripU : u.RIP = 0x40125b :=
      BitVec.toNat_inj.mp ((congrArg BitVec.toNat done.pc).trans cCert.returnPC)
    have uReached : ReleasePC.reached u.RIP.toNat = true := by rw [ripU]; decide +kernel
    have pop : stackChange e = .pop := by
      classical
      unfold stackChange
      dsimp only [e]
      rw [if_pos ⟨sel, ord⟩, sNotStop, if_neg Bool.false_ne_true, sNotCall]
      dsimp only
      rw [returnsToCaller_eq, sNotReached, if_neg Bool.false_ne_true, uReached]
      rfl
    have stkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
      rw [callStack_snoc, pop]; simp [adjustStack, stk]
    exact ⟨soloU, noChildU, .phase (by rw [ripU]; decide) f_phase f_rec stkU phCont recCont
      (prologueReg_of_not_in (by rw [ripU]; decide))⟩

set_option maxHeartbeats 400000 in
private theorem soloReqInv_step_panic
    {base h s w i u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (pc : s.RIP ∈ panicPCs) :
    SoloReqInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have finish {regU : SoloReqRegion base (h ++ [e]) u} (selU : Control.selected u) :
      SoloReqInv base (h ++ [e]) u :=
    ⟨solo_of_selected invU selU noChildU, noChildU, regU⟩
  have m := inv.endpoint.refined.machine
  by_cases he44 : s.RIP = 0x405e44
  · obtain ⟨_, _, selU, ripU, _, _, _⟩ :=
      direct_call_exec (dest := 0x405e30) m sel (by rw [he44]; decide +kernel) (by rw [he44]; decide +kernel) step
    exact finish selU (regU := .panic (by rw [ripU]; decide))
  · by_cases he34 : s.RIP = 0x405e34
    · obtain ⟨_, _, selU, ripU, _, _, _⟩ :=
        direct_call_exec (dest := 0x4003f0) m sel (by rw [he34]; decide +kernel) (by rw [he34]; decide +kernel) step
      exact finish selU (regU := .panic (by rw [ripU]; decide))
    · by_cases h3f1 : s.RIP = 0x4003f1
      · obtain ⟨_, _, selU, ripU, _, _, _⟩ :=
          direct_call_exec (dest := 0x400083) m sel (by rw [h3f1]; decide +kernel) (by rw [h3f1]; decide +kernel) step
        exact (enterSite_some_at_stop selU (.inl ripU) notStop).elim
      · have notSpec : s.RIP ∉ ([0x405e44, 0x405e34, 0x4003f1] : List (BitVec 64)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨he44, he34, h3f1⟩
        obtain ⟨selU, inR, _, _⟩ :=
          region_straight_or_jump_step panic_table_ok m sel pc notSpec step notStop
        exact finish selU (regU := .panic inR)

private theorem soloReqInv_step
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv)
    {base h s w d u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (notStop : enterSite u = none)
    (cur : SoloReqInv base h s) :
    SoloReqInv base (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨solo, noChild, region⟩ := cur
  let e : Edge := ⟨s, d, u, es⟩
  by_cases isRun : ∃ i, d = .run i
  · obtain ⟨i, rfl⟩ := isRun
    have sel := selected_of_solo solo
    have noChildU : outstandingChild (h ++ [e]) = none :=
      (outstanding_snoc_noCall h e rfl).trans noChild
    cases region with
    | main pc stk reg =>
      exact soloReqInv_step_main onlyStart replyFrame resumeFrame liveFrames retAligned machine
        inv invU step notStop sel noChildU pc stk reg
    | startExit pc =>
      obtain ⟨selU, _, _, dest⟩ :=
        reqEnd_jump_step (pc := 0x40000f) (f := .jmp32 0x0000006f) (by simp [reqEndJumps])
          inv.endpoint.refined.machine sel pc step
      rcases dest with eqT | ⟨hc, _⟩
      · exact (enterSite_some_at_stop selU (.inl eqT) notStop).elim
      · cases hc
    | record pc f_rec stk recCont reg =>
      exact soloReqInv_step_record liveFrames retAligned inv invU step notStop sel noChildU
        pc f_rec stk recCont reg
    | wipe pc f_wipe f_rec stk wipeCont recCont =>
      exact soloReqInv_step_wipe liveFrames retAligned inv invU step notStop sel noChildU
        pc f_wipe f_rec stk wipeCont recCont
    | phase pc f_phase f_rec stk phCont recCont reg =>
      exact soloReqInv_step_phase liveFrames retAligned inv invU step notStop sel noChildU
        pc f_phase f_rec stk phCont recCont reg
    | crypto imC callC cCert rC nC pathC liveC f_crypto f_phase f_rec stk phCont recCont =>
      exact soloReqInv_step_crypto step solo sel noChildU imC callC cCert rC nC pathC liveC
        f_crypto f_phase f_rec stk phCont recCont
    | panic pc =>
      exact soloReqInv_step_panic inv invU step notStop sel noChildU pc
  · -- Non-`.run` step under `Solo pid1 s`: `SameProcessView`!
    have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
    obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
    · have ripEq : u.RIP = s.RIP := (congrArg (·.RIP) view.cpu).trans rfl
      have stkEq : callStack (h ++ [e]) = callStack h := by
        rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      have noCall : e.call = none := by
        -- Under `Solo pid1 s`, `e` can only be `.schedule pid1`, `.network`, or `.trigger` — none has a call!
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
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      refine ⟨view.solo solo, noChildU, ?_⟩
      cases region with
      | main pc stk reg =>
        exact .main (ripEq ▸ pc) (stkEq.trans stk) (prologueReg_of_sameView view reg)
      | startExit pc => exact .startExit (ripEq.trans pc)
      | record pc f_rec stk recCont reg =>
        exact .record (ripEq ▸ pc) f_rec (stkEq.trans stk) recCont (prologueReg_of_sameView view reg)
      | wipe pc f_wipe f_rec stk wipeCont recCont =>
        exact .wipe (ripEq ▸ pc) f_wipe f_rec (stkEq.trans stk) wipeCont recCont
      | phase pc f_phase f_rec stk phCont recCont reg =>
        exact .phase (ripEq ▸ pc) f_phase f_rec (stkEq.trans stk) phCont recCont (prologueReg_of_sameView view reg)
      | crypto imC callC cCert rC nC pathC liveC f_crypto f_phase f_rec stk phCont recCont =>
        letI : X86.Machine.Bindings := Platform.Profile.bindings 0
        have other : CryptoBridge.Other pid1 s d := fun i eq _ => (notRun i eq).elim
        have nextLive := cCert.cert.frame liveC other step trivial
        exact .crypto imC callC cCert rC nC pathC nextLive f_crypto f_phase f_rec (stkEq.trans stk) phCont recCont
      | panic pc => exact .panic (ripEq ▸ pc)
    · exact dead.elim

private theorem soloReqInv_path
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv)
    {base front steps s w}
    (inv : Invariant installed (front ++ steps) s w)
    (clear : ∀ e ∈ steps, enterSite e.before = none) (endClear : enterSite s = none)
    (a : KernelState) (path : DispatcherPath a steps s)
    (startInv : SoloReqInv base front a) :
    SoloReqInv base (front ++ steps) s := by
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
      | cons => exact clearTail _ List.mem_cons_self
    have nextInv := soloReqInv_step onlyStart replyFrame resumeFrame liveFrames retAligned machine
      invA invU step uClear startInv
    simpa [e, List.append_assoc] using ih (front := front ++ [e]) (by simpa [e, List.append_assoc] using inv) clearTail endClear nextInv

end CryptoRegion

/-! ### Closing `SiteNoCompletedCall .request` and `SiteNoCompletedCall .finish` -/

/-- No accepted decision at `.request` or `.finish` completes a system call. -/
theorem siteNoCompletedCall_record (finish : Bool)
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv) :
    SiteNoCompletedCall (if finish then .finish else .request) := by
  intro h s u w d es inv mi _ turn atSite step
  cases hCall : (Edge.mk s d u es).call with
  | none => rfl
  | some c =>
    exfalso
    have parentNe : (if finish then Site.finish else .request) ≠ .launch := by
      cases finish <;> decide
    have pid : c.tid = pid1 := by
      have acting : actor s d = some c.tid := Files.actor_of_call hCall
      unfold gateSite at atSite
      rw [acting] at atSite
      exact Classical.byContradiction fun other => by
        have ne : (c.tid != pid1) = true := by simpa using other
        simp only [ne, ↓reduceIte] at atSite
        exact parentNe atSite.symm
    have scrubNone : Control.scrubContext s = none := scrub_none_of_call hCall pid
    have actPid : actor s d = some pid1 := (Files.actor_of_call hCall).trans (congrArg some pid)
    have siteEq : siteAt h s = if finish then .finish else .request := by
      simpa [gateSite, actPid] using atSite
    rcases record_site_origin finish inv siteEq with marker | ⟨pre, start, tail, prior, hEq, invPre, marker, endClear, tailClear⟩
    · have someCtx := Control.activeContext marker.1.1 marker.1.2
      rw [scrubNone] at someCtx
      cases someCtx
    · subst hEq
      obtain ⟨stepStart, pathTail⟩ := last_segment (e := start) inv.reached
      cases hChild : outstandingChild pre with
      | some tid =>
        exact no_child_at_record_origin visibleKept machine inv hChild (fun s0 p => by
          have eqS0 : s0 = start.before := by cases p; rfl
          rw [eqS0]
          exact ⟨_, Control.activeContext marker.1.1 marker.1.2,
            show start.before.RIP ∈ prologuePCs by rw [marker.2.1]; decide⟩) scrubNone
      | none =>
        have r12Ok : (start.before.regValue .r12).setWidth 32 = 2 ∨
            (start.before.regValue .r12).setWidth 32 = 6 := by
          cases finish with
          | true =>
            right
            rw [marker.2.2.mpr rfl]
            decide
          | false =>
            exact r12_at_request_solo coverage invPre marker.1 marker.2.1 hChild
        have initReg : PrologueReg start.before :=
          ⟨fun _ => r12Ok,
           fun h => by rw [marker.2.1] at h; exact ((by decide : (0x400e89 : BitVec 64) ∉ _) h).elim,
           fun h => by rw [marker.2.1] at h; exact ((by decide : (0x400e89 : BitVec 64) ∉ _) h).elim,
           fun h => by rw [marker.2.1] at h; exact ((by decide : (0x400e89 : BitVec 64) ≠ 0x4011ba) h).elim⟩
        have startInv : SoloReqInv (callStack pre) pre start.before :=
          ⟨solo_of_selected invPre marker.1 hChild, hChild,
            .main (by rw [marker.2.1]; decide) rfl initReg⟩
        obtain ⟨_, invStartU⟩ := archive_step inv (show pre ++ start :: tail = pre ++ start :: tail from rfl)
        have startAfterClear : enterSite start.after = none := by
          cases pathTail with
          | nil => exact endClear
          | cons => exact tailClear _ List.mem_cons_self
        have afterStart := soloReqInv_step onlyStart replyFrame resumeFrame liveFrames retAligned machine
          invPre invStartU stepStart startAfterClear startInv
        have atEnd := soloReqInv_path onlyStart replyFrame resumeFrame liveFrames retAligned machine
          (by simpa [List.append_assoc] using inv) tailClear endClear start.after pathTail afterStart
        have selEnd := selected_of_solo atEnd.1
        have someCtx := Control.activeContext selEnd.1 selEnd.2
        rw [scrubNone] at someCtx
        cases someCtx

/-! ### Assembled `SiteEmission` theorems for `.request` and `.finish` -/

/-- The full `SiteEmission MachineInv .request` obligation. -/
theorem siteRequestEmission
    (notExec : Pid1NotExec)
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv) :
    SiteEmission MachineInv .request :=
  receiveRequestEmission (site_census_of_not_exec (by decide) notExec)
    (siteNoCompletedCall_record false coverage onlyStart replyFrame resumeFrame liveFrames retAligned
      visibleKept machine)
    notifyPost_machineInv

/-- The full `SiteEmission MachineInv .finish` obligation. -/
theorem siteFinishEmission
    (notExec : Pid1NotExec)
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv) :
    SiteEmission MachineInv .finish :=
  receiveFinishEmission (site_census_of_not_exec (by decide) notExec)
    (siteNoCompletedCall_record true coverage onlyStart replyFrame resumeFrame liveFrames retAligned
      visibleKept machine)
    notifyPost_machineInv

end ProvableZdr.Gate.Proof.Receive

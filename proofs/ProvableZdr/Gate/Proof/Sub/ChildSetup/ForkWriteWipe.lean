import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWriteStatus

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.WriteStatus
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census Census.Prov Pid1Prov CryptoBridge
open X86 X86Proofs X86.UserProcess X86.Helpers Kept Kept.RegRows.R4011a0P08 Pid1OpenSites.NoChild

/-- After the status test and through the final loop iteration, these instructions
retain the low byte of RCX. -/
private def wipeSites : List Nat := [0x403394, 0x403397, 0x40339a, 0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0, 0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7]

set_option maxRecDepth 20000 in
private theorem keepsCl {p : BitVec 64} (mem : p.toNat ∈ 0x403392 :: wipeSites) :
    KeepsReg p .rcx := by
  intro h s w i u es inv sel here ran
  simp only [wipeSites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · have ip : p = 0x403392 := BitVec.eq_of_toNat_eq pc
    exact keeps_jump (n := 0x403392) .rcx (by decide +kernel) (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x403394 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row403394 reg403394 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x403397 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row403397 reg403397 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x40339a := BitVec.eq_of_toNat_eq pc
    exact keeps_jump (n := 0x40339a) .rcx (by decide +kernel) (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x40339c := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row40339c reg40339c .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x40339e := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row40339e reg40339e .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033a0 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033a0 reg4033a0 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033a8 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033a8 reg4033a8 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033b0 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033b0 reg4033b0 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033b8 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033b8 reg4033b8 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033c0 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033c0 reg4033c0 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033c8 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033c8 reg4033c8 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033d0 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033d0 reg4033d0 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033d8 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033d8 reg4033d8 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033dc := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033dc reg4033dc .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033e2 := BitVec.eq_of_toNat_eq pc
    exact keeps_jump (n := 0x4033e2) .rcx (by decide +kernel) (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033e4 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033e4 reg4033e4 .rcx (by decide) (by decide) inv sel (here.trans ip) ran
  · have ip : p = 0x4033e7 := BitVec.eq_of_toNat_eq pc
    exact keeps_fast F4011a0P08.row4033e7 reg4033e7 .rcx (by decide) (by decide) inv sel (here.trans ip) ran

set_option maxRecDepth 20000 in
/-- The predecessor table covers every arrival, including both wipe loop
entries. Each step goes back to a shorter history. -/
theorem afterWipe {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (atSite : s.RIP.toNat ∈ wipeSites) (zero : LowZero (s.regValue .rcx)) :
    InputWriteOrigin h s := by
  generalize len : h.length = n
  induction n using Nat.strongRecOn generalizing h s w with
  | _ n ih =>
    have valid := (by decide +kernel : ∀ k ∈ wipeSites, BackOK k ∧ ∀ p ∈ preds k, p ∈ 0x403392 :: wipeSites) _ atSite
    apply predecessor inv src on rfl valid.1 (fun t => LowZero (t.regValue .rcx)) (regView .rcx LowZero) _ zero
    intro pre t v i u es less before earlier sel _ pred ran
    have atPred := valid.2 _ pred
    obtain ⟨tab,kept⟩ := keepsCl atPred before sel rfl ran
    refine ⟨tab,fun _ good => ?_⟩
    rw [kept] at good
    rcases List.mem_cons.mp atPred with start | inside
    · exact cl392 before earlier sel (BitVec.eq_of_toNat_eq start) good
    · exact ih pre.length (len ▸ less) before earlier sel inside good rfl

/-- The successful zero test at the end of the wipe certifies the full write. -/
theorem beforeCloseBranch {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4033e9) (good : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true) :
    InputWriteOrigin h s := by
  apply predecessor inv src on pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).ZF = true)
    (flagView (·.ZF = true)) _ good
  intro pre t v i u es _ before earlier sel solo mem ran
  have ip : t.RIP = 0x4033e7 := pred1 mem (by decide +kernel)
  obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow4033e7 before.endpoint.refined.machine solo ip
    rfl (by decide +kernel) ran
  have flag := Launch.testFlags8_self_z holds.flags
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((t.regValue .rcx).extractLsb' 0 8 == 0) at flag
  refine ⟨by unfold KernelTables; rw [ext],fun _ z => afterWipe before earlier sel (by rw [ip]; decide) ?_⟩
  exact eq_of_beq (flag.symm.trans z)

end ProvableZdr.Gate.Proof.Sub.ChildSetup.WriteStatus

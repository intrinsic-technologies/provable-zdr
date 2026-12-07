import ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.CompletedWire

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Sub.EmitCuts

private def returnPC (row : Nat × Nat) := (BitVec.add (BitVec.ofNat 64 row.1) 2).toNat

private def returnPCs (n : Nat) :=
  (Coverage.syscallRows.filter (fun r => r.2 == n)).map returnPC

private structure ReturnFacts (n rip : Nat) : Prop where
  quietPC : Pid1Entries.quietPC rip = true
  outsideHeader : rip ∉ [ReleasePC.headerLoop,ReleasePC.headerRead]
  outsideBody : rip ∉ [ReleasePC.bodyLoop,ReleasePC.bodyRead]
  outsideWrite : rip ∉ ReleasePC.frameWrites
  outsideReadWrapper : rip ∉ ReleasePC.readWrapper
  outsideWriteWrapper : rip ∉ ReleasePC.writeWrapper
  readNumber : rip ∈ ReleasePC.readRet :: ReleasePC.readChecks → n = 0
  writeNumber : rip ∈ ReleasePC.writeRet :: ReleasePC.writeChecks → n = 1
  below : rip < ReleasePC.recordScrub

private theorem return_facts {pc n} (mem : pc ∈ returnPCs n) : ReturnFacts n pc := by
  obtain ⟨r,member,rfl⟩ := List.mem_map.mp mem
  obtain ⟨row,num⟩ := List.mem_filter.mp member
  cases beq_iff_eq.mp num
  simp only [Coverage.syscallRows,List.mem_cons,List.not_mem_nil,or_false] at row
  repeat' first | obtain rfl | row := row | cases row
  all_goals constructor <;> decide +kernel

/-- A selected PID-1 return can only show the measured successor for the actual
call number. If still blocked, a subsequent call observes exactly that same number. -/
theorem wire_call_of_attested {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (kpc : CurrentKernelPc s) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (notRead : ¬ (siteAt h s = .readFrame ∧ c.nr = 0))
    (notWrite : ¬ ((siteAt h s).writes ∧ c.nr = 1))
    (attested : ∀ key, siteAt h s ∈ Successor.keySites →
      ((monAt installed h).session.phase = .load key ∨ ∃ f, (monAt installed h).session.phase = .sending f (.load key)) →
      AttestedKey installed (h ++ [⟨s,d,u,es⟩]) u key) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  let e : Edge := ⟨s,d,u,es⟩
  have after := CleanupReturn.callAfter (rets := returnPCs c.nr) (fun {entry} ⟨pc,ret,regs,_⟩ num => by
    apply List.mem_map.mpr
    refine ⟨(pc.toNat,(Engine.syscallNumber entry.context).toNat),
      List.mem_filter.mpr ⟨regs.row,beq_iff_eq.mpr num⟩,?_⟩
    simp [returnPC,ret]) kpc inv mi step call pid
  have facts (on : gateUser u) := return_facts (after.live on)
  have none : enterSite u = none := by
    by_cases on : gateUser u
    · exact Pid1Entries.enterSite_none_of_quiet (facts on).quietPC
    · exact BootReturn.enterSite_none (.inl on)
  have owner : siteAt (h ++ [e]) u = siteAt h s := by
    simp [siteAt,List.foldl_append,e,none]
  have nextNumber {next v events z} (rec : (Edge.mk u next v events).call = some z) (one : z.tid = pid1) :
      z.nr = c.nr := by
    obtain ⟨task,entry,found,phase,num⟩ := BootReturn.call_entry rec one
    exact num.trans (after.saved task entry found phase)
  constructor
  · intro hdr on cut
    cases hdr
    · exact ((facts on).outsideBody cut).elim
    · exact ((facts on).outsideHeader cut).elim
  · intro _ _ _ _ _ atRead rec one nr
    exact (notRead ⟨owner ▸ atRead,(nextNumber rec one).symm.trans nr⟩).elim
  · intro on cut; exact ((facts on).outsideWrite cut).elim
  · intro _ _ _ _ _ atWrite rec one nr
    exact (notWrite ⟨owner ▸ atWrite,(nextNumber rec one).symm.trans nr⟩).elim
  · intro on _ cut; exact ((facts on).outsideReadWrapper cut).elim
  · intro on _ cut; exact ((facts on).outsideWriteWrapper cut).elim
  · intro on read cut; exact (notRead ⟨owner ▸ read,(facts on).readNumber cut⟩).elim
  · intro on write cut; exact (notWrite ⟨owner ▸ write,(facts on).writeNumber cut⟩).elim
  · intro on lo _; exact (Nat.not_le_of_lt (facts on).below lo).elim
  · intro key keySite phase
    rw [quiet.2.2.2.2] at phase
    exact attested key (owner ▸ keySite) phase

end ProvableZdr.Gate.Proof.QuietRest

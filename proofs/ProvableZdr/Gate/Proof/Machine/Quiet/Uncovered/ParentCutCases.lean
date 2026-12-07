import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentScrubArrival

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries CallSetup

/-- After the key entries, read return and both syscall stubs, every remaining
wire arrival is a read loop, frame CALL, write return, or record scrub. -/
theorem remaining_cut {pc : BitVec 64} (inside : ¬ outsideWire pc.toNat)
    (record : pc ≠ 0x400b5d) (attest : pc ≠ 0x400d32) (doc : pc ≠ 0x400d56)
    (fail : pc.toNat ∉ ReleasePC.failHeaders)
    (checks : pc.toNat ∉ ReleasePC.readRet :: ReleasePC.readChecks)
    (read : pc ≠ 0x4000c0) (write : pc ≠ 0x400160)
    (interior : pc.toNat ∉ ReleasePC.readWrapper.tail ++ ReleasePC.writeWrapper.tail)
    (scrub : ¬ ((ReleasePC.recordScrub ≤ pc.toNat ∧ pc.toNat ≤ ReleasePC.recordBack) ∧ pc ≠ 0x40108a)) :
    pc.toNat ∈ [0x400b70,0x400b79,0x400ce2,0x400ceb] ∨
      pc.toNat ∈ ReleasePC.frameWrites ∨ pc.toNat ∈ ReleasePC.writeRet :: ReleasePC.writeChecks ∨
      pc = 0x40108a := by
  apply Classical.byContradiction
  intro bad
  apply inside
  simp only [not_or] at bad
  have keys : pc.toNat ∉ ReleasePC.failHeaders ++ [ReleasePC.attest, ReleasePC.document, ReleasePC.readFrame] := by
    simpa only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,not_or] using
      And.intro fail ⟨fun eq => attest (BitVec.eq_of_toNat_eq eq),
        fun eq => doc (BitVec.eq_of_toNat_eq eq),fun eq => record (BitVec.eq_of_toNat_eq eq)⟩
  have wr : pc.toNat ∉ ReleasePC.readWrapper ++ ReleasePC.writeWrapper := by
    intro mem
    have alts : ∀ n ∈ ReleasePC.readWrapper ++ ReleasePC.writeWrapper,
        n = 0x4000c0 ∨ n = 0x400160 ∨ n ∈ ReleasePC.readWrapper.tail ++ ReleasePC.writeWrapper.tail := by decide
    rcases alts _ mem with eq | eq | tail
    · exact read (BitVec.eq_of_toNat_eq eq)
    · exact write (BitVec.eq_of_toNat_eq eq)
    · exact interior tail
  have wire : pc.toNat ∉ Successor.wirePCs := by
    have both : pc.toNat ∉ ReleasePC.readWrapper ∧ pc.toNat ∉ ReleasePC.writeWrapper := by
      simpa only [List.mem_append,not_or] using wr
    simpa only [Successor.wirePCs,List.mem_append,not_or] using
      And.intro ⟨⟨⟨⟨bad.1,bad.2.1⟩,both.1⟩,both.2⟩,checks⟩ bad.2.2.1
  have outside := And.intro (And.intro wire (fun lo hi => scrub ⟨⟨lo,hi⟩,bad.2.2.2⟩)) keys
  change (!(Successor.wirePCs.contains pc.toNat) && !(ReleasePC.recordScrub ≤ pc.toNat && pc.toNat ≤ ReleasePC.recordBack) &&
    !((ReleasePC.failHeaders ++ [ReleasePC.attest, ReleasePC.document, ReleasePC.readFrame]).contains pc.toNat)) = true
  simpa only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, Bool.and_eq_false_imp, decide_eq_true_eq] using outside

/-- The first record-scrub instruction has exactly six possible incoming PCs. -/
theorem first_scrub_sources {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (pc : u.RIP = 0x40108a) :
    s.RIP.toNat ∈ [0x400d93,0x400e2a,0x400e6f,0x400fa9,0x401000,0x401084] := by
  set_option maxRecDepth 65536 in
  exact gate_sources _ [0x40108a] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) inv src sel run on (by rw [pc]; decide)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire

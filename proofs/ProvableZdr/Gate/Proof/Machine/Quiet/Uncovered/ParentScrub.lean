import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteCall
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.FdScrubSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSitesSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ConstSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Pid1Entries Sub.Kept WriteCensus

private def scrubTable := W400980P2.entries.filter fun row =>
  ReleasePC.recordScrub ≤ row.1.toNat && row.1.toNat ≤ ReleasePC.recordBack

def scrubPCs := scrubTable.map fun row => row.1.toNat

private def checkedRow (row : BitVec 64 × WriteKind) : Prop := match row.2 with
  | .none => True
  | .regDisp reg disp width => reg = 0 ∧ width = 1 ∧
      ((row.1.toNat ∈ SlotLoops.constPCs ∧ disp.toNat ≤ 18) ∨
       (row.1.toNat = 0x4010ff ∧ disp = 0) ∨
       (0x401117 ≤ row.1.toNat ∧ row.1.toNat ≤ 0x401132 ∧ disp.toNat < 8))
  | _ => False

private instance (row : BitVec 64 × WriteKind) : Decidable (checkedRow row) := by
  obtain ⟨pc,k⟩ := row
  cases k <;> unfold checkedRow <;> infer_instance

private theorem checked : ∀ row ∈ scrubTable, checkedRow row := by decide +kernel

/-- The scratch wipe is above both record ranges. The body wipe is between
them, even at its final unrolled store when the input has maximum length. -/
theorem scrub_bytes {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat ∈ scrubPCs) (a : Nat) (protected_ : recordAddress a) :
    Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨⟨ip,wk⟩, row, same⟩ := List.mem_map.mp pc
  change ip.toNat = s.RIP.toNat at same
  have ipEq := BitVec.toNat_inj.mp same.symm
  apply (W400980P2.write_region _ (List.mem_filter.mp row).1 inv sel ipEq step).1 a
  have kinds := checked _ row
  cases wk <;> simp only [checkedRow] at kinds
  case none => exact id
  case regDisp reg disp width =>
    obtain ⟨rfl,rfl,whereAt⟩ := kinds
    rintro ⟨j,jlt,addr⟩
    obtain rfl : j = 0 := by omega
    change a = (s.regValue .rax + disp + 0).toNat at addr
    rw [BitVec.toNat_add,BitVec.toNat_add] at addr
    change a = (((s.regValue .rax).toNat + disp.toNat) % (2^64) + 0) % (2^64) at addr
    simp only [Nat.add_zero,Nat.mod_mod] at addr
    rw [same] at whereAt
    have saved : PhaseR14SlotSrc := SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill
    rcases whereAt with ⟨inside,k⟩ | ⟨tail,rfl⟩ | ⟨lo,hi,k⟩
    · have walk := Scrub.inv_ofS (scrubLength_src saved) inv src
      obtain ⟨low, high⟩ := SlotLoops.sess_at_walk walk sel inside
      rcases protected_ with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    · have F := SlotLoops.scrub_4010efS saved
      obtain ⟨bound,sum,pos,part⟩ := SlotLoops.a_atS F inv src sel tail
      change (s.regValue .rax).toNat + (s.regValue .rcx).toNat =
        0x4510c0 + (s.regValue .r14).toNat % 8 at sum
      change (s.regValue .rcx).toNat ≤ (s.regValue .r14).toNat % 8 at part
      change 1 ≤ (s.regValue .rcx).toNat at pos
      change a = ((s.regValue .rax).toNat + 0) % (2^64) at addr
      rcases protected_ with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    · have F := SlotLoops.scrub_4010efS saved
      obtain ⟨low,endPtr,_⟩ := SlotLoops.c_atS F inv src sel lo hi
      have high := SlotLoops.cb_atS F inv src sel lo hi
      change 0x4510c0 ≤ (s.regValue .rax).toNat at low
      change (s.regValue .rax).toNat + 8 ≤ (s.regValue .rcx).toNat at endPtr
      rcases protected_ with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  all_goals contradiction

private theorem scrub_anchor {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat ∈ scrubPCs) : ∃ a, (Control.gateByte u a).isSome = true := by
  obtain ⟨t, found, _⟩ := src.machine.pid1.pid1Process.task
  refine ⟨0x451040, ?_⟩
  rw [scrub_bytes inv src sel step pc _ (Or.inl (by decide))]
  exact inv.endpoint.refined.machine.images.gateBssReadable found (by decide) (by decide)

theorem scrub_inner {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u)
    (pc : s.RIP.toNat ∈ scrubPCs) (target : u.RIP.toNat ∈ scrubPCs) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have bounds := (show ∀ n ∈ scrubPCs, ReleasePC.recordScrub ≤ n ∧ n ≤ ReleasePC.recordBack
    by decide +kernel) _ pc
  have ⟨unmarked,hd,bd,fw,rd,wr,ret,send⟩ := (show ∀ n ∈ scrubPCs,
    quietPC n = true ∧ n ∉ [ReleasePC.headerLoop,ReleasePC.headerRead] ∧ n ∉ [ReleasePC.bodyLoop,ReleasePC.bodyRead] ∧
    n ∉ ReleasePC.frameWrites ∧ n ∉ ReleasePC.readWrapper ∧ n ∉ ReleasePC.writeWrapper ∧
    n ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧ n ∉ ReleasePC.writeRet :: ReleasePC.writeChecks by decide +kernel) _ target
  have owner := siteAt_snoc_none (h := h) (e := ⟨s,.run i,u,es⟩) (enterSite_none_of_quiet unmarked)
  have keep {a b} (safe : ∀ j < b.size, recordAddress (a+j)) (old : bytesAt s a b) : bytesAt u a b :=
    ReadParts.bytesAt_keep old (scrub_anchor inv src sel step pc) (fun j lt => scrub_bytes inv src sel step pc _ (safe _ lt))
  constructor
  · intro header _ hit; cases header
    · exact (bd hit).elim
    · exact (hd hit).elim
  · intro d v ev c _ _ called who; exact (Successor.user_no_call on called who).elim
  · exact fun _ cut => (fw cut).elim
  · intro d v ev c _ _ called who; exact (Successor.user_no_call on called who).elim
  · exact fun _ _ cut => (rd cut).elim
  · exact fun _ _ cut => (wr cut).elim
  · exact fun _ _ cut => (ret cut).elim
  · exact fun _ _ cut => (send cut).elim
  · intro _ _ _
    rw [quiet.2.2.1,quiet.2.2.2.2]
    exact record_keep keep ((inv.endpoint.refined.wire hist).record sel bounds.1 bounds.2)
  · apply fun _ => attested_of_run inv hist quiet (owner ▸ id) ?_
    obtain ⟨b,size,old⟩ := scalar_bytes inv src
    have now := keep (fun j lt => Or.inl (by omega)) old
    simpa only [bytesAt,size] using now.trans old.symm

end ProvableZdr.Gate.Proof.QuietRest.ParentWire

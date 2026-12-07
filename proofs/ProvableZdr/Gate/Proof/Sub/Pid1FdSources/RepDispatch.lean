import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepHeaderModel
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LaunchHeader
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBytes
import ProvableZdr.Gate.Census.SpecialRows

/-! # The phase switch that dispatches a request from state 3 -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhase
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs CallSetup Census Census.Prov
open X86Proofs Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def indexRow : Row where
  anchors := [Span.at 0x400d10]
  live := [⟨0x400d17,0x400d21,[]⟩]
  regs := [.rax]

private def requestArm : Row where
  anchors := [Span.at 0x400e7a]
  live := [⟨0x400e7d,0x400e89,[]⟩]

private theorem indexClosed : indexRow.closed = true := by kept_closed indexRow
private theorem armClosed : requestArm.closed = true := by kept_closed requestArm

private theorem no_model_at_switch_of_agreement (agree : SourceAgreement) (spill : SlotCalls.OutputSpill) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x400d21) (idx : (s.regValue .rax).toNat = 3) :
    ¬ ModelOpen.SlotModel (pid1FdLedger h) := by
  have live : ∃ p ∈ indexRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_singleton_self _,by change 0x400d17 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400d21; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨_,e,_,_,_,_,prior,old,active,run,⟨p,pm,lo,hi,_⟩,regs,ledger,_⟩ :=
    ledgerRow_anchor indexClosed (by decide +kernel) ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x400d10 := List.mem_singleton.mp pm
  have ip : e.before.RIP = 0x400d10 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  have m := prior.endpoint.refined.machine
  obtain ⟨ref,_,_⟩ := m.user active
  obtain ⟨b,byte⟩ := Option.isSome_iff_exists.mp
    (m.images.gateBssReadable (Option.get_mem ref.present) (addr := 0x5510e0) (by decide) (by decide))
  have eff := (F400980P1.row400d10.step m active ip run).1
  have rel : (0x400d10 + BitVec.ofNat 64 7 : BitVec 64) +
      (Img.place_f_400980.rel32 Img.Fn.f_400980.code 27).signExtend 64 = 0x5510e0 := by decide +kernel
  have rax : e.after.regValue .rax = (memLoad e.before.external ((0x400d10 + BitVec.ofNat 64 7 : BitVec 64) +
      (Img.place_f_400980.rel32 Img.Fn.f_400980.code 27).signExtend 64) 8).setWidth 64 := eff.writes
  have kept : s.regValue .rax = e.after.regValue .rax := regs .rax (by decide)
  rw [kept,rax,rel,Pid1Entries.load8 m active (a := 0x5510e0) (by decide) (by decide) byte] at idx
  have small := b.toNat_lt
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat] at idx
  have three : b = 3 := UInt8.toNat_inj.mp (by change b.toNat = 3; omega)
  rw [ledger]
  exact no_model_at_load_of_agreement agree spill prior old active (congrArg BitVec.toNat ip) (three ▸ byte)

/-- The request-arm marker is reached from the fourth entry in the phase table. -/
theorem no_model_at_request_of_agreement (agree : SourceAgreement) (spill : SlotCalls.OutputSpill) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x400e89) : ¬ ModelOpen.SlotModel (pid1FdLedger h) := by
  have live : ∃ p ∈ requestArm.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_singleton_self _,by change 0x400e7d ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400e89; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨_,e,_,_,_,_,prior,old,active,_,⟨p,pm,lo,hi,_⟩,_,ledger,_⟩ :=
    ledgerRow_anchor armClosed (by decide +kernel) ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x400e7a := List.mem_singleton.mp pm
  have ip : e.before.RIP = 0x400e7a := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  obtain ⟨_,j,_,_,ij,sj,oj,pj,rj,cj,earlier⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LaunchHeader
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots.previous) prior old active 0x400d21
      (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel)
  obtain ⟨row,_,_,target⟩ := SpecialRows.step400d21 ij oj pj rj
  have sel : Control.selected j.after := ⟨row.current.trans oj.1,by rw [row.task]; exact oj.2⟩
  have rip : j.after.RIP = 0x400e7a := (congrArg ThreadContext.RIP (cj sel)).trans ip
  have bound := sj.extra.stack.toSS.switch.bound oj .mainPhase pj
  have dest := (target bound).1
  change (j.before.regValue .rax).toNat < 4 at bound
  change j.after.RIP = rodataTarget (GateJumpTable.mainPhase.offset + 8 * (j.before.regValue .rax).toNat) at dest
  have cases' : (j.before.regValue .rax).toNat = 0 ∨ (j.before.regValue .rax).toNat = 1 ∨
      (j.before.regValue .rax).toNat = 2 ∨ (j.before.regValue .rax).toNat = 3 := by omega
  rw [ledger,earlier]
  rcases cases' with z | z | z | z
  all_goals first
    | exact no_model_at_switch_of_agreement agree spill ij sj oj pj z
    | exact absurd (rip.symm.trans (z ▸ dest)) (by decide +kernel)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhase

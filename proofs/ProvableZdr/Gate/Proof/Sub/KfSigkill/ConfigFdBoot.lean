import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxPartsBase
import ProvableZdr.Gate.Census.Prov.WordMemory
import ProvableZdr.Gate.Census.Rows.F400980P0

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86Proofs CallSetup Census Census.Prov Sub.Kept SessionRbxParts

private def moved : Row where
  anchors := [Span.at 0x400ad8]
  live := [⟨0x400adb, 0x400ae2, []⟩]
  regs := [.r15, .rdx]

private def stored : Row where
  anchors := [Span.at 0x400ae2]
  live := [⟨0x400ae9, 0x400b56, []⟩]
  bytes := [(0x44e010, 0x44e018)]
  regs := [.r15]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem regs_at_store {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (sel : Control.selected s) (ip : s.RIP = 0x400ae2) :
    s.regValue .r15 = s.regValue .rdx := by
  have holds := Row.holds_of_regs moved (by decide +kernel) (by simp [moved]) rfl
    (by simp [moved]) inv parts past
  have on : onSpan h (ctxOf s) ⟨0x400adb, 0x400ae2, []⟩ :=
    ⟨by change _ ≤ s.RIP.toNat; rw [ip]; decide, by change s.RIP.toNat ≤ _; rw [ip]; decide,
      List.nil_prefix⟩
  obtain ⟨pre,e,v,rest,i,cut,inv0,dec,sel0,anch,regs,_⟩ :=
    holds _ (here_of sel) ⟨_, by simp [moved], on⟩
  rcases anch with ⟨_,p,mem,pos⟩ | ⟨p,mem,_⟩
  · obtain rfl : p = Span.at 0x400ad8 := List.mem_singleton.mp mem
    have pc : e.before.RIP = 0x400ad8 := pc_of_at rfl rfl pos.1 pos.2.1
    have step := anchor_step inv cut dec
    have effect := effectAt F400980P0.row400ad8 inv0 sel0 step pc
    have wr : e.after.regValue .r15 = e.before.regValue .rdx := effect.writes
    have keep : e.after.regValue .rdx = e.before.regValue .rdx :=
      own_regs (r := { moved with regs := [.rdx] }) (pc := 0x400ad8) (by decide +kernel) inv0 sel0
        (congrArg BitVec.toNat pc) step .rdx (by simp)
    change (ctxOf s).get .r15 = (ctxOf s).get .rdx
    rw [regs .r15 (by simp [moved]), regs .rdx (by simp [moved]), wr, keep]
  · simp [moved] at mem

/-- The word stored from RDX still equals R15 at the boot entry of the read loop. -/
theorem boot_word {h s w} (inv : Invariant installed h s w) (parts : Parts h s) (past : Past h)
    (sel : Control.selected s) (ip : s.RIP = 0x400b56) :
    memLoad s.external 0x44e010 64 = s.regValue .r15 := by
  have calls : ∀ p ∈ stored.live, CallMisses stored p := by
    intro p mem
    obtain rfl : p = ⟨0x400ae9,0x400b56,[]⟩ := List.mem_singleton.mp mem
    exact calls_quiet (by decide +kernel) (by decide +kernel)
  have holds := Row.holds_of_parts stored (by decide +kernel) (by simp [stored]) calls
    (by simp [stored]) inv parts past
  have on : onSpan h (ctxOf s) ⟨0x400ae9,0x400b56,[]⟩ :=
    ⟨by change _ ≤ s.RIP.toNat; rw [ip]; decide, by change s.RIP.toNat ≤ _; rw [ip]; decide,
      List.nil_prefix⟩
  obtain ⟨pre,e,v,rest,i,cut,inv0,dec,sel0,anch,regs,bytes,_⟩ :=
    holds _ (here_of sel) ⟨_, by simp [stored], on⟩
  rcases anch with ⟨_,p,mem,pos⟩ | ⟨p,mem,_⟩
  · obtain rfl : p = Span.at 0x400ae2 := List.mem_singleton.mp mem
    have pc : e.before.RIP = 0x400ae2 := pc_of_at rfl rfl pos.1 pos.2.1
    have step := anchor_step inv cut dec
    have eff := WriteCensus.gateStepExactBacking F400980P0.row400ae2 inv0.endpoint.refined.machine sel0 pc step
    have wr : memLoad e.after.external 0x44e010 64 = e.before.regValue .rdx := eff.1.writes
    have first := WordAt.of_bss_load inv0.endpoint.refined.machine sel0 (by rw [eff.2])
      (addr := 0x44e010) (val := e.before.regValue .rdx) (by decide) (by decide) wr
    have last : WordAt s 0x44e010 (e.before.regValue .rdx).toNat := by
      refine ⟨first.1, first.2.1, fun k small => ?_⟩
      exact (bytes _ ⟨(0x44e010,0x44e018), by simp [stored], by dsimp; omega⟩).trans (first.2.2 k small)
    have r15 := regs .r15 (by simp [stored])
    change s.regValue .r15 = e.after.regValue .r15 at r15
    rw [WordAt.memLoad_eq (addr := 0x44e010) (val := e.before.regValue .rdx) sel last, r15,
      own_regs (r := stored) (pc := 0x400ae2) (by decide +kernel) inv0 sel0 (congrArg BitVec.toNat pc)
        step .r15 (by simp [stored]),
      regs_at_store inv0 (past cut) (past_prefix past cut) sel0 pc]
  · simp [stored] at mem

/-- Setting ACTIVE writes outside CONFIG, so the stored value also holds after activation. -/
theorem activated_word {h s w i u es} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (sel : Control.selected s) (ip : s.RIP = 0x400b56)
    (step : Engine.step P s (.run i) = .next u es) : WordAt u 0x44e010 (s.regValue .r15).toNat := by
  have old := WordAt.of_bss_load (u := s) inv.endpoint.refined.machine sel rfl
    (addr := 0x44e010) (val := s.regValue .r15) (by decide) (by decide) (boot_word inv parts past sel ip)
  have on : onSpan h (ctxOf s) ⟨0x400ae9,0x400b56,[]⟩ :=
    ⟨by change _ ≤ s.RIP.toNat; rw [ip]; decide, by change s.RIP.toNat ≤ _; rw [ip]; decide,
      List.nil_prefix⟩
  have keeps := own_bytes (r := stored) (by decide +kernel) (by simp [stored]) inv parts past sel
    (by rw [ip]; decide +kernel) (by simp [stored]) on step
  refine ⟨old.1, old.2.1, fun j small => ?_⟩
  exact (keeps _ ⟨(0x44e010,0x44e018), by simp [stored], by dsimp; omega⟩).trans (old.2.2 j small)

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd

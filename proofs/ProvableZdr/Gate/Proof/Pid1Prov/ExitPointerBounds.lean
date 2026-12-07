import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransfer
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubWipeSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PipeLoopAtSrc

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov Sub.Kept

set_option maxRecDepth 32768

theorem exitWipePointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (pre : s.RIP.toNat ∈ exitWipeSource) (dest : u.RIP.toNat ∈ exitWipeTargets) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  let tbl := Pid1Entries.Wipe.postTable
  have sources : ∀ pc ∈ exitWipeSource, pc ∈ Pid1Entries.Wipe.postSrc := by decide +kernel
  have targets : ∀ pc ∈ exitWipeTargets, tbl.lookup pc = some (.reg .tail) ∨
      tbl.lookup pc = some (.reg .word) := by decide +kernel
  have initial := Pid1Entries.Wipe.postInvS inv src _ (Control.activeContext on.1 on.2)
  have next := Pid1Entries.Wipe.postStepsAt (sources _ pre) inv on step rfl initial
    (fun ip => Pid1Entries.Wipe.atContS inv src on (BitVec.eq_of_toNat_eq ip))
  have bounds : 0x4510c0 ≤ (u.regValue .rax).toNat ∧ (u.regValue .rax).toNat ≤ 0x5510d0 := by
    rcases targets _ dest with tail | word
    · have data := Pid1Entries.Wipe.sourceReg .tail tail next
      simp only [Pid1Entries.Wipe.RegFact, Pid1Entries.Wipe.vals] at data
      change 0x4510c0 ≤ Pid1Entries.Tail.rv (Pid1Entries.Tail.ctxOf u) .rax ∧
        Pid1Entries.Tail.rv (Pid1Entries.Tail.ctxOf u) .rax ≤ 0x5510d0
      omega
    · have data := Pid1Entries.Wipe.sourceReg .word word next
      simp only [Pid1Entries.Wipe.RegFact, Pid1Entries.Wipe.vals] at data
      change 0x4510c0 ≤ Pid1Entries.Tail.rv (Pid1Entries.Tail.ctxOf u) .rax ∧
        Pid1Entries.Tail.rv (Pid1Entries.Tail.ctxOf u) .rax ≤ 0x5510d0
      omega
  exact rangeDispLanding (List.mem_filter.mp dest).2 reached bounds ⟨_, rfl, rfl⟩ (by decide)

theorem pipePointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (pair : (s.RIP.toNat, u.RIP.toNat) ∈ pipePointers) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have checked : ∀ p ∈ pipePointers, p.1 ∈ [0x400484, 0x400696, 0x403a17] ∧
      regsOK { anchors := [], live := [], regs := [.rax] } p.1 = true ∧
      rangeDispPointer p.2 .rax 0x451080 0x451094 FixedObject.session.objectBound 0x44e040 = true := by
    decide +kernel
  obtain ⟨source, keeps, target⟩ := checked _ pair
  obtain ⟨k, hk, eq⟩ := LibStores.pipe_loop_at_src inv src on source
  have keep := own_regs keeps inv on rfl step .rax (by simp)
  apply rangeDispLanding target reached _ ⟨_, rfl, rfl⟩ (by decide)
  rw [keep, eq]
  omega

theorem cleanupPipePointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (before : s.RIP.toNat = 0x40042c) (after : u.RIP.toNat = 0x40042e) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have rbp := LibStores.rbp_body_src inv src on (by omega) (by omega)
  have keeps : regsOK { anchors := [], live := [], regs := [.rbp] } s.RIP.toNat = true := by
    rw [before]; decide +kernel
  exact literalDispLanding (by rw [after]; decide +kernel) reached
     ((own_regs keeps inv on rfl step .rbp (by simp)).trans rbp)
     (object := FixedObject.session.objectBound) (start := 0x44e040) ⟨_, rfl, rfl⟩ (by decide)

end ProvableZdr.Gate.Proof.Pid1Prov

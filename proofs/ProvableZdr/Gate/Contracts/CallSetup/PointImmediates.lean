import ProvableZdr.Gate.Contracts.CallSetup.ImmediateWord
import ProvableZdr.Gate.Contracts.CallSetup.PointTables
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part01
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part04
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part05
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part07

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge X86 X86Proofs
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- One final heap-word store for each point site, and the two input lengths
not furnished by the receive descriptor lemmas. -/
inductive PointWord where
  | heap (k : PointSite) | publicLength | decodeLength

namespace PointWord

def site : PointWord → PointSite
  | .heap k => k | .publicLength => .firstPublic | .decodeLength => .decode

def off : PointWord → Nat
  | .heap _ => 0 | .publicLength => 0x140 | .decodeLength => 0x160

def value : PointWord → Nat
  | .heap _ => 0 | .publicLength => 32 | .decodeLength => 65

private def blockIndex : PointSite → Nat
  | .firstPublic => 4 | .decode => 5 | .agreement => 6 | .secondPublic => 7

private noncomputable def span (q : PointWord) : BlockSpan :=
  callBlocks[blockIndex q.site]'(by cases q with | heap k => cases k <;> decide +kernel | _ => decide +kernel)

private noncomputable def position (q : PointWord) : Nat :=
  (span q).steps - match q with
    | .heap .secondPublic => 8
    | .heap _ => 7
    | .publicLength | .decodeLength => 18

private noncomputable def effectRow : PointWord → GateEffectSite
  | .heap .firstPublic => storeEffects01[62]'(by decide +kernel)
  | .heap .decode => storeEffects04[33]'(by decide +kernel)
  | .heap .agreement => storeEffects05[61]'(by decide +kernel)
  | .heap .secondPublic => storeEffects07[32]'(by decide +kernel)
  | .publicLength => storeEffects01[51]'(by decide +kernel)
  | .decodeLength => storeEffects04[22]'(by decide +kernel)

private noncomputable def keepers : PointWord → List DispatcherStore
  | .heap _ => [] | .publicLength => localStores01 | .decodeLength => localStores04

private theorem listed (q : PointWord) : ∀ r ∈ keepers q, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc := by
  intro r hr
  apply List.mem_map_of_mem
  cases q with
  | heap k => exact (List.not_mem_nil hr).elim
  | publicLength => simp only [keepers] at hr; simp [dispatcherLocalStores, hr]
  | decodeLength => simp only [keepers] at hr; simp [dispatcherLocalStores, hr]

private def measured (q : PointWord) :=
  let b := span q
  let j := position q
  let pc := b.pc j
  j < b.steps ∧ (∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000) ∧ ¬ ChildWindow pc.toNat ∧
    pc = (effectRow q).pc ∧ 0x4011b1 ≤ pc.toNat ∧ pc.toNat ≤ 0x4057e4 ∧
    (b.pc b.steps).toNat = q.site.pc ∧
    ∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat), p ∈ keepsWordPCs (keepers q) q.off

private theorem measured_at (q : PointWord) : measured q := by
  cases q with
  | heap k => cases k <;> unfold measured <;> decide +kernel
  | _ => unfold measured <;> decide +kernel

private theorem writes (q : PointWord) {h s i u es} (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = (span q).pc q.position)
    (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ memLoad u.external (BitVec.ofNat 64 (0x4479d0+q.off)) 64 = BitVec.ofNat 64 q.value := by
  obtain ⟨_,_,_,row,lo,hi,_,_⟩ := measured_at q
  have step := (effectRow q).step m sel (ip.trans row) run
  refine ⟨by unfold KernelTables; rw [step.2],?_⟩
  have stack : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (m.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [ip]; exact ⟨lo,hi⟩)))
  have stores := step.1.writes
  cases q with
  | heap k =>
    cases k <;>
      change memLoad u.external (s.regValue .rsp + 0) 64 = (0 : BitVec 32).signExtend 64 at stores <;> rwa [stack] at stores
  | publicLength =>
    change memLoad u.external (s.regValue .rsp + 0x140) 64 = (0x20 : BitVec 32).signExtend 64 at stores
    rwa [stack] at stores
  | decodeLength =>
    change memLoad u.external (s.regValue .rsp + 0x160) 64 = (0x41 : BitVec 32).signExtend 64 at stores
    rwa [stack] at stores

theorem at_call_on (q : PointWord) {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP.toNat = q.site.pc) :
    Control.frameWord s (0x4479d0+q.off) q.value := by
  obtain ⟨inside,away,outside,_,_,_,ip,kept⟩ := measured_at q
  have member : span q ∈ callBlocks := List.getElem_mem ..
  apply frameWord_of_store_on member q.position q.off q.value inside away outside (keepers q) (listed q) kept
  · cases q <;> simp only [off] <;> decide
  · cases q <;> simp only [value] <;> decide
  · exact writes q
  · exact transfers
  · exact inv
  · exact sel
  · exact BitVec.toNat_inj.mp (pc.trans ip.symm)

theorem at_call (q : PointWord) (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP.toNat = q.site.pc) :
    Control.frameWord s (0x4479d0+q.off) q.value :=
  at_call_on q (coverage.prior inv) inv sel pc

end PointWord
end ProvableZdr.Gate.Proof.CallSetup

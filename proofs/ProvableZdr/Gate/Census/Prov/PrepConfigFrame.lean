import ProvableZdr.Gate.Census.Prov.ConfigArgument
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P06
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P07
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P09
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup WriteCensus X86 X86Proofs X86.UserProcess

/-- The request's spilled CONFIG pointer and the configured reply offset. -/
def configByte (a : Nat) : Prop := 0x447a98 ≤ a ∧ a < 0x447aa0 ∨ 0x44e038 ≤ a ∧ a < 0x44e040

def prepIndexSites : Nat → List Nat
  | 0 => [0x4033a0,0x4033a8,0x4033b0,0x4033b8,0x4033c0,0x4033c8,0x4033d0]
  | 1 => [0x402cd7,0x402d01]
  | 13 => [0x4032d8,0x403334,0x403354]
  | _ => []

/-- Register bounds used by the two session stores and the format and wipe loops. -/
structure PrepStoreInputs (s : KernelState) : Prop where
  session : s.RIP.toNat ∈ [0x402c02,0x4033f6] → s.regValue .rbx = 0x44e040
  index : ∀ r : Fin 16, s.RIP.toNat ∈ prepIndexSites r.val → (gpr64 s r).toNat ≤ 0x3fe

private def checkedPrepStore (pc : Nat) : WriteKind → Bool
  | .none | .call _ => true
  | .const base w => (pc == 0x402bdf) || decide (0x447aa0 ≤ base.toNat ∧ base.toNat+w ≤ 0x44e038)
  | .regDisp b d w => decide (pc ∈ [0x402c02,0x4033f6] ∧ b = 3 ∧ d.toNat + w ≤ 0x200000)
  | .regIdx b r sc d w => decide (pc ∈ prepIndexSites r.val ∧ b = 4 ∧ sc = 0 ∧ 0x1e0 ≤ d.toNat ∧ d.toNat + w ≤ 0x200)
  | _ => false

private def prepEntries := W4011a0P06.entries ++ W4011a0P07.entries ++ W4011a0P08.entries ++ W4011a0P09.entries

private theorem prepRegion : WriteRegion prepEntries := by
  intro p mem
  simp only [prepEntries,List.mem_append] at mem
  rcases mem with ((m | m) | m) | m
  · exact W4011a0P06.write_region p m
  · exact W4011a0P07.write_region p m
  · exact W4011a0P08.write_region p m
  · exact W4011a0P09.write_region p m

set_option maxRecDepth 8192 in
private theorem prepStore {pc : BitVec 64} (member : pc.toNat ∈ Launch.prepPCs) :
    ∃ w, WriteSpec pc w ∧ checkedPrepStore pc.toNat w = true := by
  let rows := prepEntries.filter (fun p => checkedPrepStore p.1.toNat p.2)
  have covered : ∀ n ∈ Launch.prepPCs, n ∈ rows.map (fun p => p.1.toNat) := by decide +kernel
  obtain ⟨⟨base,w⟩,has,eq⟩ := List.mem_map.mp (covered _ member)
  obtain rfl := BitVec.toNat_inj.mp eq
  obtain ⟨entry,check⟩ := List.mem_filter.mp has
  exact ⟨w,prepRegion _ entry,check⟩

private theorem addNat (x y : BitVec 64) (hi : x.toNat+y.toNat < 2^64) :
    (x+y).toNat = x.toNat+y.toNat := by rw [BitVec.toNat_add,Nat.mod_eq_of_lt hi]

private theorem byteAddr {x : BitVec 64} {j : Nat} (hi : x.toNat+j < 2^64) :
    (x + BitVec.ofNat 64 j).toNat = x.toNat+j := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt hi]

/-- Every ordinary request-preparation row after the spill preserves the two words.
The census checks all 152 rows, including the CALL pushes and the indexed loops. -/
theorem prep_config_gateByte {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (site : s.RIP.toNat ∈ Launch.prepPCs) (afterStore : s.RIP.toNat ≠ 0x402bdf) (args : PrepStoreInputs s)
    (run : Engine.step P s (.run i) = .next u es) {a} (keep : configByte a) :
    Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨wk,rule,check⟩ := prepStore site
  apply (rule inv on rfl run).1
  have bounds := (by decide +kernel : ∀ n ∈ Launch.prepPCs, 0x4011b1 ≤ n ∧ n ≤ 0x4057e4) _ site
  have rsp : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext on.1 on.2) (.inl bounds))
  unfold configByte at keep
  cases wk with
  | none | push | rep _ => simp_all [WriteKind.MayWrite,checkedPrepStore]
  | call len =>
    rintro ⟨j,small,rfl⟩
    have addr : (pushAddr s + BitVec.ofNat 64 j).toNat = 0x4479c8+j := by
      change (s.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat = _
      rw [rsp,byteAddr (by change 0x4479c8+j < 2^64; omega)]; rfl
    rw [addr] at keep
    omega
  | const base width =>
    have limits : 0x447aa0 ≤ base.toNat ∧ base.toNat+width ≤ 0x44e038 := by
      simpa [checkedPrepStore,afterStore] using check
    rintro ⟨j,small,rfl⟩
    rw [byteAddr (by omega)] at keep
    omega
  | regDisp b d width =>
    obtain ⟨where_,rfl,limit⟩ := of_decide_eq_true check
    have val : gpr64 s 3 = 0x44e040 := args.session where_
    rintro ⟨j,small,rfl⟩
    rw [val] at keep
    have base : ((0x44e040 : BitVec 64)+d).toNat = 0x44e040+d.toNat := addNat _ _ (by change 0x44e040+d.toNat < 2^64; omega)
    rw [byteAddr (by omega),base] at keep
    omega
  | regIdx b r sc d width =>
    obtain ⟨where_,rfl,rfl,lo,hi⟩ := of_decide_eq_true check
    have limit := args.index r where_
    rintro ⟨j,small,rfl⟩
    have sp : gpr64 s 4 = 0x4479d0 := rsp
    rw [sp,BitVec.shiftLeft_zero] at keep
    have base : ((0x4479d0 : BitVec 64)+gpr64 s r).toNat = 0x4479d0+(gpr64 s r).toNat :=
      addNat _ _ (by change 0x4479d0+(gpr64 s r).toNat < 2^64; omega)
    have index := addNat ((0x4479d0 : BitVec 64)+gpr64 s r) d (by omega)
    rw [byteAddr (by omega),index,base] at keep
    omega

/-- At two selected endpoints, equality of the protected PID-1 bytes implies equality
of both 64-bit physical loads, including across a change of selected address space. -/
theorem configWords_of_gateBytes {h₀ h₁ : List Edge} {s u : KernelState}
    (ms : Control.MachineControl h₀ s) (su : Control.selected s)
    (mu : Control.MachineControl h₁ u) (uu : Control.selected u)
    (same : ∀ a, configByte a → Control.gateByte u a = Control.gateByte s a) :
    configPointer u = configPointer s ∧ memLoad u.external 0x44e038 64 = memLoad s.external 0x44e038 64 := by
  constructor
  · apply Receive.memLoad_of_gateByte_eq ms su mu uu (by decide) (by decide) (by decide)
    intro i hi; apply same; left; change 0x447a98 ≤ 0x447a98+i ∧ 0x447a98+i < 0x447aa0
    change i < 8 at hi; omega
  · apply Receive.memLoad_of_gateByte_eq ms su mu uu (by decide) (by decide) (by decide)
    intro i hi; apply same; right; change 0x44e038 ≤ 0x44e038+i ∧ 0x44e038+i < 0x44e040
    change i < 8 at hi; omega

end ProvableZdr.Gate.Proof.Census.Prov

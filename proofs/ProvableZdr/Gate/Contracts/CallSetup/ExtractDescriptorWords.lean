import ProvableZdr.Gate.Contracts.CallSetup.ExtractStores
import ProvableZdr.Gate.Contracts.CallSetup.StackAddress

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Crypto
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def eaeAddress : AssignmentRule :=
  gate_assignment 0x403492, 5, .rax, .stack 0x48,
    (lea_r64_effect_step _ 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x48)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x48)) (by decide) (by decide) (by decide))

private def moves (k : ExtractSite) := match k with
  | .eae => eaeAddress :: extractRows .eae | other => extractRows other

private def dynamicWord (k : ExtractSite) (z : Fin 8) := match k with
  | .eae => z.val == 3 | _ => false

private def addr (k : ExtractSite) (z : Fin 8) :=
  if z.val < 4 then 0x4479f0+8*z.val else k.lens+8*(z.val-4)

private def value (k : ExtractSite) (z : Fin 8) :=
  let cell := k.cells[z.val%4]'(Nat.mod_lt _ (by decide))
  if z.val < 4 then cell.1 else cell.2

private def measured (k : ExtractSite) (z : Fin 8) :=
  let b := k.span
  let r := k.wordStores[z].2
  let j := b.steps-k.wordStores[z].1
  j < b.steps ∧ b.pc j = r.row.pc ∧ (0x4011b1 ≤ (b.pc j).toNat ∧ (b.pc j).toNat ≤ 0x4057e4) ∧
    (∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000) ∧ ¬ ChildWindow (b.pc j).toNat ∧
    (∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat),
      p ∈ keepsWordPCs k.localWords r.off ++ (moves k).map AssignmentRule.pc) ∧
    (0x408000 ≤ 0x4479d0+r.off ∧ 0x4479d0+r.off+8 ≤ 0x554728) ∧ value k z < 2^64 ∧
    0x4479d0+r.off = addr k z ∧
    r.src = (if dynamicWord k z then .copy .rax else .immediate (value k z))

private theorem rows_measured (k : ExtractSite) : ∀ z : Fin 8, measured k z := by
  cases k <;> unfold measured <;> decide +kernel

private theorem eae_address_at_store (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x403497) :
    s.regValue .rax = BitVec.ofNat 64 0x447a18 := by
  let b := ExtractSite.eae.span
  let j := b.steps-13
  have mem : b ∈ callBlocks := List.getElem_mem ..
  exact stack_address_after mem coverage j (by decide +kernel) eaeAddress 0x48
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) inv sel (pc.trans (by decide +kernel))

theorem extract_frame_word (k : ExtractSite) (z : Fin 8) (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP.toNat = k.pc) :
    Control.frameWord s (addr k z) (value k z) := by
  obtain ⟨inside,loc,phase,away,out,kept,bss,small,address,src⟩ := rows_measured k z
  let b := k.span
  let j := b.steps-k.wordStores[z].1
  have mem : b ∈ callBlocks := List.getElem_mem ..
  have endPC : (b.pc b.steps).toNat = k.pc := by cases k <;> decide +kernel
  rw [←address]
  apply StackWordRule.at_call mem coverage k.wordStores[z].2 j _ inside loc phase away out k.localWords
    k.localWords_listed (moves k) kept bss small _ inv sel (BitVec.toNat_inj.mp (pc.trans endPC.symm))
  intro h s w prior active ip
  rw [src]
  cases k with
  | eae =>
    by_cases idx : z.val = 3
    · obtain rfl : z = 3 := Fin.ext idx
      exact eae_address_at_store coverage prior active (ip.trans (by change ExtractSite.eae.span.pc (ExtractSite.eae.span.steps-12) = 0x403497; decide +kernel))
    · simp [dynamicWord,idx,RegisterSource.value]
  | _ => rfl

theorem extract_callers_of_direction (coverage : GateTransferCoverage)
    (forward : ∀ (k : ExtractSite) {h s w}, Invariant installed h s w → Control.selected s →
      s.RIP.toNat = k.pc → s.RFLAGS.DF = 0) : ExtractCallers := by
  apply extract_callers_of_memory coverage
  intro k h s w inv sel pc
  refine ⟨forward k inv sel pc,?_⟩
  intro i
  let p : Fin 8 := ⟨i.val,by have := i.isLt; omega⟩
  let l : Fin 8 := ⟨i.val+4,by have := i.isLt; omega⟩
  have left := extract_frame_word k p coverage inv sel pc
  have right := extract_frame_word k l coverage inv sel pc
  have lo : p.val < 4 := i.isLt
  have hi : ¬ l.val < 4 := by dsimp [l]; omega
  have pos : l.val-4 = i.val := by dsimp [l]; omega
  have same : l.val%4 = i.val := by dsimp [l]; have := i.isLt; omega
  constructor
  · simpa only [addr,value,lo,↓reduceIte,Nat.mod_eq_of_lt lo,p,Fin.getElem_fin] using left
  · simpa only [addr,value,hi,↓reduceIte,pos,same,Fin.getElem_fin] using right

end ProvableZdr.Gate.Proof.CallSetup

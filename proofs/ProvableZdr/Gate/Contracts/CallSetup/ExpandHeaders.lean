import ProvableZdr.Gate.Contracts.CallSetup.ExpandDescriptorWords
import ProvableZdr.Gate.Proof.ReceiveChunks

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Crypto CryptoBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private structure HeaderStore where
  row : GateEffectSite
  distance : Nat
  off : Nat
  word : BitVec 16
  read : ∀ (s : KernelState) bits u, (row.effect (attemptState s bits)).Holds s u →
    memLoad u.external (s.regValue .rsp + BitVec.ofNat 64 off) 16 = word

private noncomputable def headerStore : ExpandSite → HeaderStore
  | .sharedSecret => ⟨storeEffects09[49]'(by decide +kernel),21,0x140,0x2000,by intro s bits u holds; exact holds.writes⟩
  | .key => ⟨storeEffects14[29]'(by decide +kernel),21,0x140,0x1000,by intro s bits u holds; exact holds.writes⟩
  | .baseNonce => ⟨storeEffects15[37]'(by decide +kernel),19,0x140,0x0c00,by intro s bits u holds; exact holds.writes⟩
  | .exporter => ⟨storeEffects16[19]'(by decide +kernel),21,0x140,0x2000,by intro s bits u holds; exact holds.writes⟩
  | .request => ⟨storeEffects18[43]'(by decide +kernel),19,0x20,0x1000,by intro s bits u holds; exact holds.writes⟩
  | .reply => ⟨storeEffects19[38]'(by decide +kernel),19,0x20,0x1000,by intro s bits u holds; exact holds.writes⟩

private def measured (k : ExpandSite) :=
  let b := k.span
  let r := headerStore k
  let j := b.steps-r.distance
  j < b.steps ∧ b.pc j = r.row.pc ∧ (0x4011b1 ≤ (b.pc j).toNat ∧ (b.pc j).toNat ≤ 0x4057e4) ∧
    (∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000) ∧ ¬ ChildWindow (b.pc j).toNat ∧
    (∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat),
      p ∈ keepsWordPCs k.localWords r.off ++ [ExpandSite.keyAddress.pc]) ∧
    0x4479d0+r.off = k.cells[0].1 ∧ 0x408000 ≤ 0x4479d0+r.off ∧ 0x4479d0+r.off+8 ≤ 0x554728 ∧
    (Hpke.be 2 k.outputBytes).data.toList = [storedByte r.word 0,storedByte r.word 1]

private theorem measured_at (k : ExpandSite) : measured k := by cases k <;> unfold measured <;> decide +kernel

theorem expand_header_at_on (k : ExpandSite) {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = k.callPC) :
    bytesAt s k.cells[0].1 (Hpke.be 2 k.outputBytes) := by
  obtain ⟨inside,loc,phase,away,out,kept,addr,lo,hi,header⟩ := measured_at k
  let r := headerStore k
  let b := k.span
  let j := b.steps-r.distance
  have mem : b ∈ callBlocks := List.getElem_mem ..
  have last : b.pc b.steps = k.callPC := by cases k <;> decide +kernel
  let seen (bytes : Fin 8 → Option UInt8) := ∀ i : Fin 2, bytes ⟨i.val,by have := i.isLt; omega⟩ = some (storedByte r.word i.val)
  have observed := stackBytes_of_reached_store_on mem j r.off inside away out k.localWords k.localWords_listed
    [ExpandSite.keyAddress.pc]
    (fun m active eq step => (ExpandSite.keyAddress.run m active (List.mem_singleton.mp eq) step).1) kept seen
    (fun {h w t i u es} prior active atRow run => by
      have m := prior.endpoint.refined.machine
      have stack : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (m.dispatcher.stack _
        (Control.activeContext active.1 active.2) (.inl
        (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [atRow]; exact phase)))
      have result := r.row.step m active (atRow.trans loc) run
      refine ⟨by unfold KernelTables; rw [result.2],?_⟩
      intro hist after selected z
      have word := r.read t i.bits u result.1
      rw [stack] at word
      let a := 0x4479d0+r.off
      have wordAt : memLoad u.external (BitVec.ofNat 64 a) 16 = r.word := by
        change memLoad u.external (BitVec.ofNat 64 (0x4479d0+r.off)) 16 = r.word
        rw [BitVec.ofNat_add]; exact word
      have small : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by change 0x4479d0+(headerStore k).off < 2^64; omega)
      have bound := z.isLt
      have byte := Receive.weights_bss_word_byte after selected _ _ wordAt z.val (by omega)
        (by rw [small]; dsimp [a,r]; omega) (by rw [small]; dsimp [a,r]; omega)
      simpa only [small] using byte) transfers inv sel (pc.trans last.symm)
  obtain ⟨ref,_,_⟩ := inv.endpoint.refined.machine.user sel
  apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (Option.get_mem ref.spacePresent)
  have readPair (xs : List UInt8) (eq : xs = [storedByte r.word 0,storedByte r.word 1]) :
      ∀ (i : Nat) (hi : i < xs.length), Control.gateByte s (0x4479d0+r.off+i) = some (xs[i]'hi) := by
    subst xs
    intro i hi
    change i < 2 at hi
    have cases' : i = 0 ∨ i = 1 := by omega
    rcases cases' with rfl | rfl
    · exact observed ⟨0,by decide⟩
    · exact observed ⟨1,by decide⟩
  intro i
  rw [←addr]
  exact readPair _ header i.val i.isLt

theorem expand_header_at (k : ExpandSite) (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = k.callPC) :
    bytesAt s k.cells[0].1 (Hpke.be 2 k.outputBytes) :=
  expand_header_at_on k (coverage.prior inv) inv sel pc

/-- `ExpandCallersAt h` from the classified edges of `h` and the pointer sources at its stores. -/
theorem expand_callers_of_pointers_on {h} (transfers : PriorTransfers h) (sources : ExpandPointerSourcesAt h)
    (direction : ∀ (k : ExpandSite) {s w}, Invariant installed h s w → Control.selected s → s.RIP = k.callPC →
      s.RFLAGS.DF = 0) : ExpandCallersAt h := by
  intro s w inv sel pc
  simp only [expandOp,List.mem_cons,List.not_mem_nil,or_false] at pc
  have which : ∃ k : ExpandSite, s.RIP = k.callPC := by
    rcases pc with p | p | p | p | p | p
    · exact ⟨.sharedSecret,BitVec.toNat_inj.mp p⟩
    · exact ⟨.key,BitVec.toNat_inj.mp p⟩
    · exact ⟨.baseNonce,BitVec.toNat_inj.mp p⟩
    · exact ⟨.exporter,BitVec.toNat_inj.mp p⟩
    · exact ⟨.request,BitVec.toNat_inj.mp p⟩
    · exact ⟨.reply,BitVec.toNat_inj.mp p⟩
  obtain ⟨k,atPC⟩ := which
  obtain ⟨pre,first,post,split,active,ip,noCall⟩ := expand_prefix_at_call_on k transfers inv sel atPC
  exact ⟨k,pre,first,post,split,active,ip,atPC,noCall,
    expand_descriptors_of_header_on k transfers sources inv sel atPC (direction k inv sel atPC)
      (expand_header_at_on k transfers inv sel atPC)⟩

theorem expand_callers_of_pointers (coverage : GateTransferCoverage) (sources : ExpandPointerSources)
    (direction : ∀ (k : ExpandSite) {h s w}, Invariant installed h s w → Control.selected s → s.RIP = k.callPC →
      s.RFLAGS.DF = 0) : ExpandCallers := by
  intro h s w inv sel pc
  simp only [expandOp,List.mem_cons,List.not_mem_nil,or_false] at pc
  have which : ∃ k : ExpandSite, s.RIP = k.callPC := by
    rcases pc with p | p | p | p | p | p
    · exact ⟨.sharedSecret,BitVec.toNat_inj.mp p⟩
    · exact ⟨.key,BitVec.toNat_inj.mp p⟩
    · exact ⟨.baseNonce,BitVec.toNat_inj.mp p⟩
    · exact ⟨.exporter,BitVec.toNat_inj.mp p⟩
    · exact ⟨.request,BitVec.toNat_inj.mp p⟩
    · exact ⟨.reply,BitVec.toNat_inj.mp p⟩
  obtain ⟨k,atPC⟩ := which
  obtain ⟨pre,first,post,split,active,ip,noCall⟩ := expand_prefix_at_call k coverage inv sel atPC
  exact ⟨k,pre,first,post,split,active,ip,atPC,noCall,
    expand_descriptors_of_header k coverage sources inv sel atPC (direction k inv sel atPC) (expand_header_at k coverage inv sel atPC)⟩

end ProvableZdr.Gate.Proof.CallSetup

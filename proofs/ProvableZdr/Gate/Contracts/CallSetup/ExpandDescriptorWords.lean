import ProvableZdr.Gate.Contracts.CallSetup.ExpandStores
import ProvableZdr.Gate.Contracts.CallSetup.PeerSource
import ProvableZdr.Gate.Contracts.Receive.LoadPublic
import ProvableZdr.Gate.Contracts.Receive.LoadAgreement
import ProvableZdr.Gate.Contracts.Receive.LoadPeer
import ProvableZdr.Gate.Contracts.CallSetup.SetupLabeledExpand
import ProvableZdr.Gate.Contracts.CallSetup.AssignmentRule
import ProvableZdr.Gate.Contracts.CallSetup.StackAddress

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Crypto
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def ExpandSite.keyAddress : AssignmentRule :=
  gate_assignment 0x404382, 8, .rax, .stack 0x160,
    (lea_r64_effect_step _ 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide))

private def blockIndex : ExpandSite → Nat
  | .sharedSecret => 9 | .key => 13 | .baseNonce => 14 | .exporter => 15 | .request => 17 | .reply => 18

noncomputable def ExpandSite.span (k : ExpandSite) : BlockSpan :=
  callBlocks[blockIndex k]'(by cases k <;> decide +kernel)

private def value (k : ExpandSite) (z : Fin 10) :=
  let cell := k.cells[z.val/2]'(by have := z.isLt; omega)
  if z.val%2 = 0 then cell.1 else cell.2

/-- The non-immediate expand pointer stores whose source is established before
the final descriptor block or crosses a certified call. -/
def expandPointerSources : List (Nat × RegisterSource × Nat) := [
  (0x40353d,.copy .r14,0x447b10),(0x403599,.copy .r15,0x447bb0),
  (0x404326,.copy .r14,0x447b10),(0x4047a5,.copy .r15,0x447b10),
  (0x404801,.copy .r12,0x447b30),(0x40495c,.copy .rax,0x447b10),
  (0x4049b8,.copy .r12,0x447b30),(0x404e65,.copy .r14,0x4479f0),
  (0x405105,.copy .r14,0x4479f0)]

def ExpandPointerSources : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  ∀ row ∈ expandPointerSources, s.RIP.toNat = row.1 → row.2.1.value s = BitVec.ofNat 64 row.2.2

/-- `ExpandPointerSources` at the stores of one history, read at the split of the history. -/
def ExpandPointerSourcesAt (h : List Edge) : Prop := ∀ {pre x post w}, h = pre ++ x :: post →
  Invariant installed pre x.before w → Control.selected x.before →
  ∀ row ∈ expandPointerSources, x.before.RIP.toNat = row.1 → row.2.1.value x.before = BitVec.ofNat 64 row.2.2

theorem ExpandPointerSources.at (sources : ExpandPointerSources) (h : List Edge) : ExpandPointerSourcesAt h :=
  fun _ prior active => sources prior active

private def measured (k : ExpandSite) (z : Fin 10) :=
  let b := k.span
  let r := k.wordStores[z].2
  let j := b.steps-k.wordStores[z].1
  j < b.steps ∧ b.pc j = r.row.pc ∧ (0x4011b1 ≤ (b.pc j).toNat ∧ (b.pc j).toNat ≤ 0x4057e4) ∧
    (∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000) ∧ ¬ ChildWindow (b.pc j).toNat ∧
    (∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat),
      p ∈ keepsWordPCs k.localWords r.off ++ [ExpandSite.keyAddress].map AssignmentRule.pc) ∧
    (0x408000 ≤ 0x4479d0+r.off ∧ 0x4479d0+r.off+8 ≤ 0x554728) ∧ value k z < 2^64 ∧
    0x4479d0+r.off = k.slices+8*z.val ∧
    (r.src = .immediate (value k z) ∨ (r.row.pc.toNat,r.src,value k z) ∈ expandPointerSources ∨
      (r.row.pc = 0x40438a ∧ r.src = .copy .rax ∧ value k z = 0x447b30))

private theorem rows_measured (k : ExpandSite) : ∀ z : Fin 10, measured k z := by
  cases k <;> unfold measured <;> decide +kernel

private theorem key_address_at_store_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40438a) :
    s.regValue .rax = BitVec.ofNat 64 0x447b30 := by
  let b := ExpandSite.key.span
  let j := b.steps-12
  have mem : b ∈ callBlocks := List.getElem_mem ..
  exact stack_address_after_on mem j (by decide +kernel) ExpandSite.keyAddress 0x160
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) transfers inv sel
    (pc.trans (by decide +kernel))

/-- One expand descriptor word at the CALL, from the classified edges of this history and the
pointer sources at its stores. -/
theorem expand_frame_word_on (k : ExpandSite) (z : Fin 10) {h s w} (transfers : PriorTransfers h)
    (sources : ExpandPointerSourcesAt h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = k.callPC) :
    Control.frameWord s (k.slices+8*z.val) (value k z) := by
  obtain ⟨inside,loc,phase,away,out,kept,bss,small,address,src⟩ := rows_measured k z
  let b := k.span
  let j := b.steps-k.wordStores[z].1
  have mem : b ∈ callBlocks := List.getElem_mem ..
  have endPC : b.pc b.steps = k.callPC := by cases k <;> decide +kernel
  rw [←address]
  apply StackWordRule.at_call_split mem k.wordStores[z].2 j _ inside loc phase away out k.localWords
    k.localWords_listed [ExpandSite.keyAddress] kept bss small _ transfers inv sel (pc.trans endPC.symm)
  intro pre x post c split prior active ip
  rcases src with known | saved | ⟨here,r,n⟩
  · rw [known]; rfl
  · exact sources split prior active _ saved (congrArg BitVec.toNat (ip.trans loc))
  · rw [r,n]
    have earlier : PriorTransfers pre := by
      rw [split] at transfers
      exact transfers.prefix
    exact key_address_at_store_on earlier prior active (ip.trans (loc.trans here))

theorem expand_descriptors_of_header_on (k : ExpandSite) {h s w} (transfers : PriorTransfers h)
    (sources : ExpandPointerSourcesAt h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = k.callPC) (df : s.RFLAGS.DF = 0)
    (header : bytesAt s k.cells[0].1 (Hpke.be 2 k.outputBytes)) : ExpandDescriptors k s := by
  refine ⟨df,header,?_⟩
  intro i
  let p : Fin 10 := ⟨2*i.val,by have := i.isLt; omega⟩
  let l : Fin 10 := ⟨2*i.val+1,by have := i.isLt; omega⟩
  have pEven : p.val%2 = 0 := by dsimp [p]; omega
  have lOdd : l.val%2 ≠ 0 := by dsimp [l]; omega
  have pi : p.val/2 = i.val := by dsimp [p]; omega
  have li : l.val/2 = i.val := by dsimp [l]; omega
  have ap : k.slices+8*p.val = k.slices+16*i.val := by dsimp [p]; omega
  have al : k.slices+8*l.val = k.slices+16*i.val+8 := by dsimp [l]; omega
  constructor
  · simpa only [ap,value,pEven,↓reduceIte,pi,Fin.getElem_fin] using
      expand_frame_word_on k p transfers sources inv sel pc
  · simpa only [al,value,lOdd,↓reduceIte,li,Fin.getElem_fin] using
      expand_frame_word_on k l transfers sources inv sel pc

theorem expand_descriptors_of_header (k : ExpandSite) (coverage : GateTransferCoverage)
    (sources : ExpandPointerSources) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = k.callPC) (df : s.RFLAGS.DF = 0)
    (header : bytesAt s k.cells[0].1 (Hpke.be 2 k.outputBytes)) : ExpandDescriptors k s :=
  expand_descriptors_of_header_on k (coverage.prior inv) (sources.at h) inv sel pc df header

end ProvableZdr.Gate.Proof.CallSetup

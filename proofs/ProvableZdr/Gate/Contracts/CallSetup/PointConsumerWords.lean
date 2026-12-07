import ProvableZdr.Gate.Contracts.CallSetup.PointTables
import ProvableZdr.Gate.Contracts.CallSetup.StoredWord
import ProvableZdr.Gate.Contracts.CallSetup.InstructionHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Crypto
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def AgreementSession : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x402187 → s.regValue .rbx = 0x44e040

/-- The session base at pointer assignments in the current history. -/
def AgreementSessionOn (h : List Edge) : Prop := ∀ {pre rest s w}, h = pre ++ rest →
  Invariant installed pre s w → Control.selected s → s.RIP = 0x402187 → s.regValue .rbx = 0x44e040

def PublicSessionScalar : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x402528 → s.regValue .r15 = 0x451040

/-- The saved scalar address at pointer assignments in the current history. -/
def PublicSessionScalarOn (h : List Edge) : Prop := ∀ {pre rest s w}, h = pre ++ rest →
  Invariant installed pre s w → Control.selected s → s.RIP = 0x402528 → s.regValue .r15 = 0x451040

/-- The byte observations stored at the ECDH CALL. -/
def AgreementStores (h : List Edge) (s : KernelState) : Prop :=
  (∃ front y back, h = front ++ y :: back ∧ parentInstruction y = some 0x402187 ∧
    ∀ j < 8, Control.gateByte s (0x447ac8+j) = some (storedByte (y.before.regValue .rbx+0x3000) j)) ∧
  StoredWord s 0x447ad0 0x447a50 ∧ StoredWord s 0x447b30 32 ∧ StoredWord s 0x447b38 65

/-- The byte observations stored at the second public key CALL. -/
def PublicStores (h : List Edge) (s : KernelState) : Prop :=
  (∃ front y back, h = front ++ y :: back ∧ parentInstruction y = some 0x402528 ∧
    ∀ j < 8, Control.gateByte s (0x4479f0+j) = some (storedByte (y.before.regValue .r15) j)) ∧
  StoredWord s 0x447b30 32

private theorem selected_at_instruction {y : Edge} {pc} (ran : parentInstruction y = some pc) :
    Control.selected y.before ∧ y.before.RIP = pc := by
  unfold parentInstruction at ran
  cases d : y.decision <;> simp only [d] at ran <;> try contradiction
  split at ran
  · rename_i yes
    exact ⟨by simpa [Control.selected] using yes,Option.some.inj ran⟩
  · contradiction

theorem agreement_descriptor_words_on {h s w} (session : AgreementSessionOn h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (stores : AgreementStores h s) :
    ∀ i : Fin PointSite.agreement.inputs.length,
      Control.frameWord s (PointSite.agreement.ptr+8*i.val) PointSite.agreement.inputs[i].start ∧
      Control.frameWord s (PointSite.agreement.lens+8*i.val) PointSite.agreement.inputs[i].size := by
  obtain ⟨⟨pre,y,tail,split,ran,ptr⟩,peer,skLen,pointLen⟩ := stores
  obtain ⟨cursor,prior⟩ := inv.prefix pre.length y (by simp [split])
  have old : Invariant installed pre y.before cursor := by rw [split] at prior; simpa using prior
  obtain ⟨active,source⟩ := selected_at_instruction ran
  rw [session split old active source] at ptr
  intro i
  have pos : i.val < 2 := i.isLt
  have choice : i = ⟨0,by decide⟩ ∨ i = ⟨1,by decide⟩ := by
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with a | b
    · exact Or.inl (Fin.ext a)
    · exact Or.inr (Fin.ext b)
  rcases choice with rfl | rfl
  · exact ⟨StoredWord.frame (n := 0x451040) ptr inv sel (by decide),StoredWord.frame (n := 32) skLen inv sel (by decide)⟩
  · exact ⟨StoredWord.frame (n := 0x447a50) peer inv sel (by decide),StoredWord.frame (n := 65) pointLen inv sel (by decide)⟩

theorem public_descriptor_words_on {h s w} (session : PublicSessionScalarOn h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (stores : PublicStores h s) :
    ∀ i : Fin PointSite.secondPublic.inputs.length,
      Control.frameWord s (PointSite.secondPublic.ptr+8*i.val) PointSite.secondPublic.inputs[i].start ∧
      Control.frameWord s (PointSite.secondPublic.lens+8*i.val) PointSite.secondPublic.inputs[i].size := by
  obtain ⟨⟨pre,y,tail,split,ran,ptr⟩,len⟩ := stores
  obtain ⟨cursor,prior⟩ := inv.prefix pre.length y (by simp [split])
  have old : Invariant installed pre y.before cursor := by rw [split] at prior; simpa using prior
  obtain ⟨active,source⟩ := selected_at_instruction ran
  rw [session split old active source] at ptr
  intro i
  obtain rfl : i = ⟨0,by decide⟩ := Fin.ext (by have d : i.val < 1 := i.isLt; change i.val = 0; omega)
  exact ⟨StoredWord.frame (n := 0x451040) ptr inv sel (by decide),StoredWord.frame (n := 32) len inv sel (by decide)⟩

end ProvableZdr.Gate.Proof.CallSetup

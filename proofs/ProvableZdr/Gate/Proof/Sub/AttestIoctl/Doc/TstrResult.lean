import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrCall
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrEpilogue

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup X86 X86Proofs AttestEnc
open MapMaxDraft (ArgsF FrameK Apart)
set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

def Result (s u : KernelState) (o d b : Nat) (raw : ByteArray) (pos : Nat) : Prop :=
  CalleeSaved s u ∧ FrameK s u o 16 d 0x1000 ∧
    ((∃ n p, CborHead raw pos 3 = some (n, p) ∧ p + n ≤ raw.size ∧ wordAt u o (b + p) ∧
         wordAt u (o + 8) n ∧ DecAt u d b raw (p + n)) ∨ wordAt u o 0)

theorem atRet {h t w i u es s} {C : TCtx} (inv : Invariant installed h t w) (on : Control.selected t)
    (step : Engine.step P t (.run i) = .next u es) (ext : u.external = t.external)
    (rsp : u.regValue .rsp = s.regValue .rsp) (ent : Entry s C.A) (F : TFacts C)
    (frame : FrameK s C.r0 C.o 16 C.d 0x1000) (endPC : Post.p0bd.holds C (snap t)) :
    Result s u C.o C.d C.b C.raw C.pos := by
  obtain ⟨pc, _, bx, r14, bp, ⟨r12, r13, r15⟩, pm, result⟩ := endPC
  simp only [snap_rip] at pc
  have regs := Sub.Kept.RegRows.R406060.reg4060bd inv on (by rw [pc]; rfl) step
  have saved : CalleeSaved s u := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact rsp |
      refine (regs _ (by decide)).trans (Eq.trans ?_ (ent.regs _ (by decide)))
    all_goals assumption
  have fr : FrameK s u C.o 16 C.d 0x1000 := fun z out dec stack =>
    (gateByte_of_ext ext z).trans ((pm z out dec).trans (frame z out dec stack))
  refine ⟨saved, fr, ?_⟩
  have m := inv.endpoint.refined.machine
  rcases result with err | ⟨n, p, ⟨⟨_, dec, hd⟩, fits, nw, pw⟩, ow⟩
  · exact .inr (MapMaxDraft.mapMax_bytesAt_of_ext ext
      (MapMaxDraft.mapMax_word_of_attest m on (n := 0) (by decide) err))
  · have bh := F.b_hi
    obtain ⟨buf, len, _, strict, raw⟩ := dec
    have od := F.od
    have bo := F.bo
    have bd := F.bd
    unfold MapMaxDraft.Apart at od bo bd
    have sameD (z : Nat) (lo : C.d ≤ z) (hi : z < C.d + 0x20)
        (outside : ¬ (C.d + 0x10 ≤ z ∧ z < C.d + 0x18)) :
        Control.gateByte t z = Control.gateByte C.r0 z :=
      pm z (by rcases od with h | h <;> omega) outside
    have sameB (z : Nat) (lo : C.b ≤ z) (hi : z < C.b + C.raw.size) :
        Control.gateByte t z = Control.gateByte C.r0 z :=
      pm z (by rcases bo with h | h <;> omega) (by rcases bd with h | h <;> omega)
    have final : DecAt t C.d C.b C.raw (p+n) := ⟨
      MapMaxDraft.mapMax_wordAt_of_same m on (fun j hj => sameD _ (by omega) (by omega) (by omega)) buf,
      MapMaxDraft.mapMax_wordAt_of_same m on (fun j hj => sameD _ (by omega) (by omega) (by omega)) len,
      MapMaxDraft.mapMax_word_of_attest m on (by omega) pw,
      (sameD _ (by omega) (by omega) (by omega)).trans strict,
      MapMaxDraft.mapMax_bytesAt_of_same m on (fun j hj => sameB _ (by omega) (by omega)) raw⟩
    exact .inl ⟨n, p, hd, fits,
      MapMaxDraft.mapMax_bytesAt_of_ext ext (MapMaxDraft.mapMax_word_of_attest m on (by omega) ow),
      MapMaxDraft.mapMax_bytesAt_of_ext ext (MapMaxDraft.mapMax_word_of_attest m on (by omega) nw),
      MapMaxDraft.decAt_of_ext ext final⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr

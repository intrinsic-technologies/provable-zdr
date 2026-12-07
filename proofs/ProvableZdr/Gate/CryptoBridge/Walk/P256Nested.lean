import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import P256.Proofs.Program.Interface
import P256.Proofs.Sec1.EncodedPoint
import P256.Proofs.Sec1Serialize.Interface
import P256.Proofs.Projective.Multiply.Machine.Loop.Value

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

/-- A callee that determines its own flags can start after any caller. -/
theorem nestedEntry {text} {body : BodyTable text} {inside b watch r p k tick pc live}
    (atPC : RegisterEffect.AtPC body inside b watch r p k tick pc live) :
    RegisterEffect.AtPC body inside b watch r p k tick pc (fun _ => False) := by
  refine ⟨⟨atPC.paired.1,?_⟩,atPC.rip⟩
  intro a q u here
  have ready := atPC.paired.2 here
  exact ⟨ready.ram,ready.shadow,ready.kernel,fun _ h => h.elim,fun _ h => h.elim⟩

/-- The observed HPKE result implies the same SEC1 format consumed by the
standalone decoder. -/
theorem ecdhUncompressed {k a} (obs : ecdhOp.observed k a) :
    a.2.size = 65 ∧ a.2.data[0]? = some 4 := by
  obtain ⟨result,accepted⟩ := Option.isSome_iff_exists.mp obs.2
  by_cases size : a.2.size = 65
  · by_cases tag : a.2.data[0]? = some 4
    · exact ⟨size,tag⟩
    · simp only [Hpke.dh,size,BEq.rfl,Bool.true_and,beq_iff_eq,tag,guard,↓reduceIte,failure,bind,Option.bind] at accepted
      cases accepted
  · simp [Hpke.dh,size,guard,failure] at accepted

/-- An interior CALL has already pushed its return address. The callee runs
against the outer return boundary. Its raw result and the paired prefix share
the same successor and the same number of owned instructions. -/
def NestedRows (entry : BitVec 64) (outputBytes reserve : Nat)
    (reads : RamState → List MemoryRegion) (pre : RamState → ReturnBoundary → Prop)
    (post : RamState → RamState → Prop) : Prop :=
  ∀ (w : Wrapper) (image : (operation w).2.image = .p256) (args : (operation w).1)
    {h e ret state initial f g n m j s} (v : EntryView e.after initial),
    let key : (operation w).2.image ≠ .aesGcm := fun ha => by simp [image] at ha
    let body := keyBodyTable w key
    let inside := w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat
    let b := returnBoundary initial
    let atRow := RegisterEffect.AtPC body inside b v.watch initial (runnerRAM v) e.after
    Reached installed h e.before → Endpoint installed h e.before state → CryptoCall (operation w).2.image e ret →
    MachineReady initial → (operation w).2.valid initial args → Footprint v (operation w).2.image →
    KeyCursor b v.watch f g n m initial (runnerRAM v) e.after →
    Advances b j initial s → atRow j entry (fun _ => False) → pre s b →
    (∀ region ∈ reads s, v.Covers region) →
    (∀ a : Nat, (registerRegion s .rdi outputBytes).Contains a ∨ (Stack.region s reserve).Contains a → inside a) →
    ∃ count t, Advances b count s t ∧ CalleeResult s t b outputBytes reserve ∧ post s t ∧
      atRow (j+count) (returnBoundary s).rip (fun _ => False)

/-- Both gate callers use a 65-byte uncompressed encoding. The decoder may
still reject its coordinates. -/
abbrev UncompressedAffineRows : Prop :=
  ∀ bytes : ByteArray, bytes.size = 65 → bytes.data[0]? = some 4 →
    NestedRows 0x1100d0 80 3360 (fun s => [registerRegion s .rsi 65])
      (fun s b => P256.Proofs.Sec1.AffineDecodePre s b bytes)
      (fun s t => P256.Proofs.Sec1.AffineResultAt t (s.regValue .rdi) (P256.Spec.Points.decodePoint bytes))

abbrev SerializerRows : Prop :=
  ∀ point : Standards.SECG.ECC.Curve.Point,
    NestedRows 0x110d70 65 328 (fun s => [registerRegion s .rsi 72])
      (fun s b => CalleePre s b 0x110d70 72 65 328 ∧ P256.Proofs.Sec1.AffineAt s (s.regValue .rsi) point ∧
        s.regValue .rdx = 0)
      (fun s t => t.regValue .rax = s.regValue .rdi ∧
        (registerRegion s .rdi 65).HasBytes t.external (P256.Proofs.Sec1Serialize.encodedPoint point))

open P256.Spec P256.Proofs P256.Proofs.Projective.Multiply.Machine in
abbrev ProjectiveLoopRows : Prop :=
  ∀ table : Fin 8 → Projective,
    NestedRows 0x103250 96 1400 (fun s => [registerRegion s .rsi 768,registerRegion s .rcx 65])
      (fun s b => Loop.Pre s b ∧ Lookup.TableAt s (s.regValue .rsi) table)
      (fun s t => P256.Proofs.ProjectiveAt t (s.regValue .rdi) (P256.Proofs.Projective.Multiply.ProjectiveLoop.linearCombination table (Loop.Round.digits s)))

end ProvableZdr.Gate.CryptoBridge.P256Body

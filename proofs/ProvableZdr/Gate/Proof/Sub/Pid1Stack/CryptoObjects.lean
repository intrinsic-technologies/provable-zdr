import ProvableZdr.Gate.Census.Prov.PointerFrame
import ProvableZdr.Gate.Contracts.CallSetup.Scalar

/-! # Output objects and register bounds for the measured crypto calls -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Stack.ClaimsJCopy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs CallSetup Census


/-- The output object at each measured crypto CALL (copy of `objectBounds`). -/
def outputObject : Nat → Option Prov.ObjectBound
  | 0x401256 | 0x401398 => some Prov.FixedObject.session.objectBound
  | 0x401319 => some ⟨⟨.constant 0x5510e9, 0⟩, 0x363f⟩
  | 0x40659f => some ⟨⟨.constant 0x5510f1, 0⟩, 0x3637⟩
  | 0x401547 | 0x40191a | 0x401efb | 0x402288 | 0x402647 | 0x4034ee | 0x4035f6 | 0x403fac
  | 0x40413d | 0x4042d7 | 0x4043d8 | 0x40484b | 0x404a15 | 0x404d4c | 0x404f19 | 0x4051b9 =>
      some Prov.FixedObject.phaseLocals.objectBound
  | _ => none

/-- The object's start when it has a constant or `gate_phase` base and no offset. -/
def objStart (o : Prov.ObjectBound) : Option Nat :=
  if o.start.offset = 0 then
    match o.start.base with
    | .constant c => some c
    | .phase => some Control.phaseSP
    | _ => none
  else none

theorem objStart_at {o : Prov.ObjectBound} {lo : Nat} (st : objStart o = some lo) {h : List Edge} {a : Nat}
    (at_ : o.start.At h a) : a = lo := by
  obtain ⟨⟨base, off⟩, cap⟩ := o
  obtain ⟨b, den, eq⟩ := at_
  dsimp only at den eq
  by_cases off0 : off = 0
  · rw [off0] at eq
    cases base with
    | constant c =>
      have hc : c = lo := by simpa [objStart, off0] using st
      have : b = c := den
      omega
    | phase =>
      have hc : Control.phaseSP = lo := by simpa [objStart, off0] using st
      have : b = Control.phaseSP := den
      omega
    | argument _ _ _ => simp [objStart, off0] at st
  · simp [objStart, off0] at st

theorem start_at_of {o : Prov.ObjectBound} {lo : Nat} (st : objStart o = some lo) (h : List Edge) :
    o.start.At h lo := by
  obtain ⟨⟨base, off⟩, cap⟩ := o
  by_cases off0 : off = 0
  · subst off0
    cases base with
    | constant c =>
      have hc : c = lo := by simpa [objStart] using st
      exact ⟨c, rfl, by simp [hc]⟩
    | phase =>
      have hc : Control.phaseSP = lo := by simpa [objStart] using st
      exact ⟨Control.phaseSP, rfl, by simp [hc]⟩
    | argument _ _ _ => simp [objStart] at st
  · simp [objStart, off0] at st

/-- The output range of the CALL lies inside the object for its PC. -/
def OutputInObject (h : List Edge) (s u : KernelState) (im : CryptoImage) : Prop :=
  ∀ o, outputObject s.RIP.toNat = some o → ∃ a, o.start.At h a ∧
    ∀ x, CryptoBridge.inRange (im.output u) x → a ≤ x ∧ x < a + o.capacity

/-! ## The scalar CALL from `DispatcherFrame.secret` -/

private theorem call_target {pc t r : Nat} (mem : (pc, t, r) ∈ ReleasePC.cryptoCalls)
    (pc1547 : pc = 0x401547) : t = 0x1019f0 := by
  subst pc1547
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  omega

theorem placement_401547 {h s w i u es} (inv : Invariant installed h s w)
    {im ret} (call : CryptoCall im ⟨s, .run i, u, es⟩ ret) (pc : s.RIP = 0x401547) :
    OutputInObject h s u im := by
  have target : u.RIP.toNat = 0x1019f0 :=
    call_target call.call (by show s.RIP.toNat = 0x401547; rw [pc]; rfl)
  have isP256 : im = .p256 := by
    obtain ⟨wr, wt, we⟩ := call.image
    have base := congrArg CryptoBridge.Text.base wt
    dsimp only at we
    rw [target] at we
    cases im <;> cases wr <;>
      simp_all [CryptoImage.text, CryptoBridge.Wrapper.text, CryptoBridge.Wrapper.offset,
        CryptoBridge.p256Text, CryptoBridge.hkdfText, CryptoBridge.aesText]
  subst isP256
  have frame := CallSetup.scalar_frame (e := ⟨s, .run i, u, es⟩) inv.endpoint.refined.machine call pc
  intro o hout
  rw [show s.RIP.toNat = 0x401547 by rw [pc]; rfl] at hout
  simp only [outputObject, Option.some.injEq] at hout
  subst hout
  refine ⟨Control.phaseSP, ⟨Control.phaseSP, rfl, by simp [Prov.FixedObject.objectBound]⟩, ?_⟩
  intro x member
  change reg u .rcx ≤ x ∧ x < reg u .rcx + reg u .r8 at member
  rw [frame.output, frame.capacity] at member
  simp only [Prov.FixedObject.objectBound, Prov.FixedObject.bounds, Control.phaseSP]
  omega

/-- Pointer register, its value, length register (`none`: HKDF extract's fixed 32 bytes) and the
largest length, at each crypto CALL. -/
def outputRegs : Nat → Option (X86.Syntax.Reg × Nat × Option X86.Syntax.Reg × Nat)
  | 0x401256 => some (.r8, 0x4510c8, some .r9, 0x100008)
  | 0x401398 => some (.r8, 0x4510c0, some .r9, 0x100010)
  | 0x401319 => some (.r8, 0x5510e9, some .r9, 5)
  | 0x40659f => some (.r8, 0x5510f1, some .r9, 13857)
  | 0x404d4c => some (.r8, 0x447b30, some .r9, 32)
  | 0x401547 | 0x40191a | 0x401efb | 0x402288 | 0x402647 => some (.rcx, 0x447bb0, some .r8, 73)
  | 0x4034ee | 0x403fac | 0x40413d | 0x4042d7 => some (.r9, 0x447b10, none, 32)
  | 0x4035f6 | 0x40484b | 0x404a15 | 0x4043d8 => some (.r8, 0x4479f0, some .r9, 32)
  | 0x404f19 | 0x4051b9 => some (.r8, 0x447ac8, some .r9, 16)
  | _ => none

def RegsAt (s : KernelState) : Prop :=
  ∀ p a l m, outputRegs s.RIP.toNat = some (p, a, l, m) →
    (s.regValue p).toNat = a ∧ ∀ r, l = some r → (s.regValue r).toNat ≤ m

/-- The image of a crypto callee entry. -/
def imageOf : Nat → Option CryptoImage
  | 0x1019f0 | 0x101d10 | 0x1017d0 | 0x1067c0 => some .p256
  | 0x20001420 | 0x20001220 => some .hkdf
  | 0x30001240 | 0x30001380 => some .aesGcm
  | _ => none

theorem image_of_call {im e ret} (call : CryptoCall im e ret) : imageOf e.after.RIP.toNat = some im := by
  obtain ⟨wr, wt, we⟩ := call.image
  have base := congrArg CryptoBridge.Text.base wt
  clear wt
  rw [we]
  cases im <;> cases wr <;>
    simp_all [CryptoImage.text, CryptoBridge.Wrapper.text, CryptoBridge.Wrapper.offset,
      CryptoBridge.p256Text, CryptoBridge.hkdfText, CryptoBridge.aesText, imageOf]

set_option maxHeartbeats 1600000 in
theorem placement_of_regsAt {h w im e ret} (inv : Invariant installed h e.before w)
    (call : CryptoCall im e ret) (ne : e.before.RIP ≠ 0x401547) (R : RegsAt e.before) :
    OutputInObject h e.before e.after im := by
  obtain ⟨s, d, u, es⟩ := e
  change RegsAt s at R
  change OutputInObject h s u im
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := image_of_call call
  have mem := call.call
  dsimp only at mem img
  intro o hout
  unfold RegsAt at R
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  rcases mem with ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
    ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
    ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩
  all_goals
    rw [p1] at hout R
    rw [t1] at img
    simp only [imageOf, Option.some.injEq] at img
    subst img
    simp only [outputObject, Option.some.injEq] at hout
    subst hout
  -- the scalar CALL is excluded by the premise
  case inr.inr.inr.inl =>
    exact (ne (BitVec.toNat_inj.mp (by rw [p1]; rfl))).elim
  all_goals
    obtain ⟨hp, hl⟩ := R _ _ _ _ rfl
    refine ⟨_, start_at_of (lo := _) rfl h, ?_⟩
    intro x mx
    simp only [CryptoImage.output, CryptoBridge.inRange, t1] at mx
    simp only [pR .rcx (by decide), pR .r8 (by decide), pR .r9 (by decide)] at mx
    try simp at mx
    try simp [Prov.FixedObject.objectBound, Prov.FixedObject.bounds, Control.phaseSP]
    first
      | (have hl' := hl _ rfl; omega)
      | omega

end ProvableZdr.Gate.Proof.Sub.Pid1Stack.ClaimsJCopy

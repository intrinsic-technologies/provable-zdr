import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadRunA

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

/-- Observations outside a single store in the output object. -/
def OutWrite (E : Env) (x y : KernelState) (k n : Nat) : Prop :=
  ∀ z, ¬ (E.o + k ≤ z ∧ z < E.o + k + n) → Control.gateByte y z = Control.gateByte x z

theorem outWrite_of_reg {E : Env} (ok : E.Ok) {x y : KernelState} {r : Fin 16} {k n : Nat}
    (room : k + n ≤ 24) (base : gpr64 x r = BitVec.ofNat 64 E.o)
    (fr : ∀ z, ¬ (WriteKind.regDisp r (BitVec.ofNat 64 k) n).MayWrite x z →
      Control.gateByte y z = Control.gateByte x z) : OutWrite E x y k n := by
  intro z outside
  apply fr
  exact not_window (addr_eq base k (by have := ok.oEnd; omega)) (by have := ok.oEnd; omega) outside

theorem OutWrite.mem {E : Env} {x y k n} (out : OutWrite E x y k n) (room : k + n ≤ 24)
    (mem : Mem E x) : Mem E y :=
  Mem.store out (fun _ lo hi => .inl ⟨by omega, by omega⟩) mem

theorem OutWrite.slots {E : Env} {x y k n} (out : OutWrite E x y k n)
    (ok : E.Ok) («slots» : Slots E x) : Slots E y := by
  obtain ⟨w15, w14, wbx⟩ := «slots»
  have := ok.ro
  have := ok.stk
  refine ⟨AttestWord.same (fun j hj => out _ (by omega)) w15,
    AttestWord.same (fun j hj => out _ (by omega)) w14,
    AttestWord.same (fun j hj => out _ (by omega)) wbx⟩

theorem OutWrite.body {E : Env} {x y k n} (out : OutWrite E x y k n) (ok : E.Ok)
    (rsp : y.regValue .rsp = x.regValue .rsp) (body : Body E x) : Body E y :=
  ⟨rsp.trans body.1, out.slots ok body.2⟩

theorem OutWrite.posAt {E : Env} {x y k n q} (out : OutWrite E x y k n)
    (room : k + n ≤ 24) (ok : E.Ok) (pos : PosAt E x q) : PosAt E y q := by
  have := ok.od
  exact AttestWord.same (fun j hj => out _ (by omega)) pos

theorem OutWrite.tagPayload {E : Env} {x y} (out : OutWrite E x y 0 1) (ok : E.Ok)
    (stored : OkSt E x) : OkSt E y := by
  obtain ⟨m, v, q, major, value, pos, spec⟩ := stored
  exact ⟨m, v, q, (out _ (by omega)).trans major,
    AttestWord.same (fun j hj => out _ (by omega)) value, out.posAt (by decide) ok pos, spec⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head

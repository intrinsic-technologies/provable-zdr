import P256.Spec
import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Choice
import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Branch
import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Prepare
import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.ZeroCheck
import P256.Proofs.SecretKeyFromBytes.Encoding
import P256.Proofs.SecretKeyFromBytes.Model

set_option autoImplicit false

open P256.Proofs.Program (CalleePre CalleeResult)

namespace P256.Proofs.SecretKeyFromBytes.Scalar

open P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem scalar_finish [bindings : Bindings] {s t : RamState} {input : ByteArray}
    (hc : ValidCall secretKeyFromBytes s [input])
    (hb : MachineRamUnitStrideDecodable bindings s)
    (hm : SupportedIntegerMachineState bindings.processor s)
    (size : input.size=32) (state : ComparedState s t input) :
    ∃ u, InlineDecoded s u input := by
  obtain ⟨a,ast,arip,aax,af⟩ := Finish.choice_call hc hb hm state.toStage 0x1ba0 0x174cb
    (by decide) (by decide +kernel) (by decide +kernel) state.rip
  have ax : a.regValue .rax =
      if decide (Arith.uint input < Operations.domain.n) then 1 else 0 := by
    rw [aax]
    change ((t.regValue .rdi).setWidth 8).setWidth 64 = _
    rw [state.valid]
    split <;> simp_all
  obtain ⟨b,bst,brip,bf⟩ := Finish.range_branch hc hb hm ast arip ax
  by_cases range : Arith.uint input < Operations.domain.n
  · have bstart : b.RIP = 0x101ba9 := by simpa only [range, decide_true, ite_true] using brip
    have bound : Arith.uint input < 2^256 := by
      simpa only [Arith.uint, Arith.decodeBigEndian, size, show (256:Nat)^32 = 2^256 by decide +kernel] using P256.Proofs.SecretKeyFromBytes.Encoding.octetsToNat_lt input
    obtain ⟨c, cst⟩ := Finish.prepare hc hb hm bst bstart bound
      ((bf.read (n := 64) (r := 15) (by simp)).trans
        ((af.read (n := 64) (r := 15) (by simp [Finish.choiceClobbers])).trans state.limb0))
      ((bf.read (n := 64) (r := 12) (by simp)).trans
        ((af.read (n := 64) (r := 12) (by simp [Finish.choiceClobbers])).trans state.limb1))
      ((bf.read (n := 64) (r := 13) (by simp)).trans
        ((af.read (n := 64) (r := 13) (by simp [Finish.choiceClobbers])).trans state.limb2))
      ((bf.read (n := 64) (r := 5) (by simp)).trans
        ((af.read (n := 64) (r := 5) (by simp [Finish.choiceClobbers])).trans state.limb3))
    obtain ⟨d, dst⟩ := Finish.check_zero hc hb hm cst
    obtain ⟨e, est, erip, ef⟩ := Finish.zero_branch hc hb hm dst.toStage dst.rip
      (zero := decide (Arith.uint input = 0)) (by simpa only [decide_eq_true_eq] using dst.zero)
    by_cases zero : Arith.uint input=0
    · have estart : e.RIP=0x101c08 := by simpa only [zero,decide_true,ite_true] using erip
      have decode : Keys.secretOfBytes input=none := by simp [secretOfBytes_eq,zero]
      exact ⟨e,est.toInlineState,est.execution,by simpa only [decode] using estart⟩
    · have estart : e.RIP=0x101c1f := by simpa [zero] using erip
      have decode : Keys.secretOfBytes input=some (Arith.uint input) := by
        simp [secretOfBytes_eq,size,range,show 0<Arith.uint input by omega]
      refine ⟨e,est.toInlineState,est.execution,?_⟩
      rw [decode]
      exact ⟨estart,
        (ef.read (n:=64) (r:=15) (by simp)).trans dst.limb0,
        (ef.read (n:=64) (r:=12) (by simp)).trans dst.limb1,
        (ef.read (n:=64) (r:=13) (by simp)).trans dst.limb2,
        (ef.read (n:=64) (r:=5) (by simp)).trans dst.limb3⟩
  · have bstart : b.RIP=0x101c08 := by simpa [range] using brip
    have decode : Keys.secretOfBytes input=none := by simp [secretOfBytes_eq,range]
    exact ⟨b,bst.toInlineState,bst.execution,by simpa only [decode] using bstart⟩

end P256.Proofs.SecretKeyFromBytes.Scalar

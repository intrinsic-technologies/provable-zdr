import P256.Proofs.SecretKeyWrapper.Epilogue.Success.Run
import P256.Proofs.SecretKeyWrapper.Epilogue.Success.Tail
import P256.Proofs.SecretKeyWrapper.Epilogue.Restore
import P256.Proofs.SecretKeyFromBytes.Model
import P256.Proofs.Program.Output
import P256.Proofs.SignatureWrapper.Epilogue.Success.Output

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper.Epilogue

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Instructions

set_option maxHeartbeats 800000 in
theorem accept [bindings : Bindings] {initial t : RamState} {d : Nat}
    (pre : Success.Pre initial) (state : State initial t)
    (low : (returnBoundary initial).rip.toNat < 2^32) (rip : t.RIP = 0x101c1f)
    (limb0 : t.regValue .r15 = BitVec.ofNat 64 d)
    (limb1 : t.regValue .r12 = BitVec.ofNat 64 (d / 2^64))
    (limb2 : t.regValue .r13 = BitVec.ofNat 64 (d / 2^128))
    (limb3 : t.regValue .rbp = BitVec.ofNat 64 (d / 2^192)) :
    ∃ fuel u, Returns (returnBoundary initial) fuel t u ∧
      SupportedIntegerMachineState bindings.processor u ∧
      MachineRamUnitStrideDecodable bindings u ∧
      CalleeSavedRegistersUnchanged initial u ∧ DirectionFlagUnset u ∧ SuccessfulStatus u ∧
      MemoryWriteFrame t u #v[registerRegion initial .rcx 40, Success.workRegion initial] ∧
      readOutput secretKeyFromBytes initial u = .ok (Keys.octets32 d) := by
  obtain ⟨b,hb,sb,ipb,fb⟩ := Success.capacity_payload pre state rip
  have mb : b.external = t.external := fb.external (by simp [Component.Covers])
  obtain ⟨nc,c,hc,sc,ipc,frameC,wordsC⟩ := Success.serialize_run pre sb ipb
    ((fb.read (n := 64) (r := 15) (by simp)).trans limb0)
    ((fb.read (n := 64) (r := 12) (by simp)).trans limb1)
    ((fb.read (n := 64) (r := 13) (by simp)).trans limb2)
    ((fb.read (n := 64) (r := 5) (by simp)).trans limb3)
  obtain ⟨nd,z,hd,sd,ipd,frameD⟩ := Success.zeroize_run pre sc ipc
  have payloadD (j : Nat) (hj : j < 4) :
      memLoad z.external (initial.regValue .rcx + 8 + BitVec.ofNat 64 (8*j)) 64 =
        bswap64 (BitVec.ofNat 64 (d / 2^(64*(3-j)))) := by
    have h := Success.output_read_of_work_frame pre frameD (off := 8+8*j) (by omega)
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    exact h.trans (wordsC j hj)
  obtain ⟨g,hg,sg,ipg,axg,lengthG,fg⟩ := Success.finish_store pre sd ipd
  have payloadG (j : Nat) (hj : j < 4) :
      memLoad g.external (initial.regValue .rcx + 8 + BitVec.ofNat 64 (8*j)) 64 =
        bswap64 (BitVec.ofNat 64 (d / 2^(64*(3-j)))) := by
    have keep : memLoad g.external (initial.regValue .rcx + 8 + BitVec.ofNat 64 (8*j)) 64 =
        memLoad z.external (initial.regValue .rcx + 8 + BitVec.ofNat 64 (8*j)) 64 := by
      apply memLoad_congr
      intro i hi
      change (g.external[initial.regValue .rcx + 8 + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 i]?).getD 0 = _
      rw [fg.byte ?_]
      · rfl
      · intro c hc hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        all_goals try exact hv.elim
        obtain ⟨k,hk,heq⟩ := hv
        have heq' : BitVec.ofNat 64 (8 + 8*j + i) = BitVec.ofNat 64 k := by
          apply (BitVec.add_right_inj (initial.regValue .rcx)).mp
          simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.ofNat_eq_ofNat] using heq
        have h := congrArg BitVec.toNat heq'
        simp only [BitVec.toNat_ofNat] at h
        omega
    rw [keep]
    exact payloadD j hj
  obtain ⟨u,hu,machine,bindingsSupported,saved,direction,mu,axu⟩ :=
    restore pre.stack sg.bindingsSupported sg.machine sg.loaded sg.directionFlag
      sg.allocated sg.rsp sg.saved sg.returnAddress ipg pre.outside low
  have frame : MemoryWriteFrame t u
      #v[registerRegion initial .rcx 40, Success.workRegion initial] := by
    intro x hx
    have keepG : g.external[x]? = z.external[x]? := fg.byte (by
      intro comp hcomp hcovers
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hcomp
      rcases hcomp with rfl | rfl | rfl | rfl
      all_goals try exact hcovers.elim
      apply hx (registerRegion initial .rcx 40) (by simp)
      exact Success.output_contains pre (off := 0) (len := 8) (by decide)
        (by simpa only [BitVec.add_zero] using hcovers))
    have keepD : z.external[x]? = c.external[x]? := frameD x (by
      intro r hr hcontains
      exact hx r (by simpa using Or.inr hr) hcontains)
    rw [mu, keepG, keepD, frameC x hx, mb]
  have output : readOutput secretKeyFromBytes initial u = .ok (Keys.octets32 d) := by
    have size : (Keys.octets32 d).size = 32 := SecretKeyFromBytes.octets32_size _
    apply readOutput_of_bytes (by rw [size]; decide)
    · have allocated := (Success.output_writable pre sg).add 0 (len := 8) (by decide)
      have hb := Bytes.of_memLoad (n := 64) (by
        intro i hi
        simpa only [BitVec.add_zero] using allocated.mem i hi)
      rw [lengthG] at hb
      change Bytes u.external (initial.regValue .rcx) 8
        (storedByte (BitVec.ofNat 64 (Keys.octets32 d).size))
      rw [mu,size]
      exact hb
    · change ∀ i < (Keys.octets32 d).size,
        u.external[initial.regValue .rcx + 8 + BitVec.ofNat 64 i]? = some (Keys.octets32 d).data[i]!
      rw [mu,size]
      apply P256.Proofs.SignatureWrapper.Epilogue.Success.bytes_natToOctets
      · intro i hi
        exact ((Success.output_writable pre sg).add 8 (len := 32) (by decide)).mem i hi
      · exact payloadG
  refine ⟨_,u,((((hb.trans hc).trans hd).trans hg).returns hu),
    machine,bindingsSupported,saved,direction,?_,frame,output⟩
  change (u.regValue .rax).setWidth 32 = 0
  rw [axu,axg]
  rfl

end P256.Proofs.SecretKeyWrapper.Epilogue

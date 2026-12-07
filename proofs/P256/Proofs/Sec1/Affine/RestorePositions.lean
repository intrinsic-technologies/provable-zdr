import P256.Proofs.Sec1.Affine.Prologue
import P256.Proofs.Program.Pop
import X86Proofs.Instructions.Call.Form

set_option autoImplicit false

namespace P256.Proofs.Sec1.Affine
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Each POP preserves the caller's memory. At the RET, the stack top is the
return word inherited from the original affine invocation. -/
theorem restore_position [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x1100d0 65 80 3360)
    (st : FrameState s t 80 3360 48) (rip : t.RIP = 0x110d2c) :
    ∃ u, Advances boundary 6 t u ∧ stackPtr u = stackPtr s ∧ stackTop u = (returnBoundary s).rip := by
  let pop {a : RamState} (off depth : Nat) (reg : BitVec 4) (rd : ReadyToStep a)
      (ip : a.RIP = Extracted.textAddress+BitVec.ofNat 64 off) (mem : a.external = t.external)
      (sp : stackPtr a = stackPtr s-BitVec.ofNat 64 depth) (lo : 8 ≤ depth) (hi : depth ≤ 48)
      (dst : reg.setWidth 5 ≠ 4) (bound : off+(encodePopR64 reg).length < 118431)
      (code : Extracted.textBytes.toListFrom off (encodePopR64 reg).length = encodePopR64 reg) :
      ∃ z, Advances boundary 1 a z ∧ ReadyToStep z ∧
        z.RIP = Extracted.textAddress+BitVec.ofNat 64 (off+(encodePopR64 reg).length) ∧
        z.external = t.external ∧ stackPtr z = stackPtr s-BitVec.ofNat 64 (depth-8) := by
    have read : MemReadable a (stackPtr a) 8 := by
      rw [sp]
      exact (readable_of_grow (stack_sub_readable pre.stack (by omega) (by omega)) st.allocated).of_external_eq mem
    have plus : Extracted.textAddress+BitVec.ofNat 64 off+BitVec.ofNat 64 (encodePopR64 reg).length =
        Extracted.textAddress+BitVec.ofNat 64 (off+(encodePopR64 reg).length) := by rw [BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨z,one,ready,effect⟩ := (pop_register_effect_step _ reg dst).advances rd
      (programText_slice ((programLoaded_codeIn st.loaded).of_external_eq mem) off (encodePopR64 reg)
        (Nat.le_of_lt bound) code) ⟨ip,read⟩
      (by
        change Extracted.textAddress+BitVec.ofNat 64 off+BitVec.ofNat 64 (encodePopR64 reg).length ≠ boundary.rip
        rw [plus]
        exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset _ bound))
    have ag : AgreesExcept [.reg (reg.setWidth 5),.reg 4,.rip] a z := effect.agrees
    refine ⟨z,one,ready,effect.rip.trans plus,(ag.external (by simp [Component.Covers])).trans mem,?_⟩
    have inc : stackPtr z = stackPtr a+8 := effect.writes.2
    rw [inc,sp,← BitVec.ofNat_sub_ofNat_of_le depth 8 (by decide : 8 < 2^64) lo]
    rw [BitVec.sub_eq_add_neg (stackPtr s) (BitVec.ofNat 64 depth - BitVec.ofNat 64 8),BitVec.neg_sub,
      BitVec.sub_eq_add_neg,BitVec.add_assoc]
    simp only [BitVec.ofNat_eq_ofNat]
  obtain ⟨a,one,ra,ia,ma,sa⟩ := pop 0x10d2c 48 3 (readyToStep st.machine st.bindingsSupported)
    rip rfl st.rsp (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨b,stepb,rb,ib,mb,sb⟩ := pop 0x10d2d 40 12 ra ia ma sa
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨c,stepc,rc,ic,mc,sc⟩ := pop 0x10d2f 32 13 rb ib mb sb
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨d,stepd,rd,id,md,sd⟩ := pop 0x10d31 24 14 rc ic mc sc
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨e,stepe,re,ie,me,se⟩ := pop 0x10d33 16 15 rd id md sd
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨u,stepu,ru,iu,mu,su⟩ := pop 0x10d35 8 5 re ie me se
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have pos : stackPtr u = stackPtr s := by simpa using su
  refine ⟨u,((((one.trans stepb).trans stepc).trans stepd).trans stepe).trans stepu,pos,?_⟩
  change memLoad u.external (stackPtr u) 64 = memLoad s.external (stackPtr s) 64
  rw [pos,mu]
  exact st.returnAddress

end P256.Proofs.Sec1.Affine

import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderRules

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
open Spec Spec.Gate LinuxUser X86 X86Proofs

theorem copyByte {s u : KernelState} {source target : Syntax.Reg} {b : UInt8}
    (byte : s.regValue source = byteWord b)
    (mov : u.regValue target = ((s.regValue source).setWidth 32).setWidth 64) :
    u.regValue target = byteWord b := by rw [mov,byte]; simp [byteWord]

private theorem byteTest (x y : UInt8) : (x.toBitVec == y.toBitVec) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, UInt8.toBitVec_inj]

theorem compareLF {s u : KernelState} {r : Syntax.Reg} {b : UInt8}
    (value : s.regValue r = byteWord b)
    (cmp : zero u = (cmpSpec ((s.regValue r).setWidth 8) 10).ZF) : zero u = (b == 10) := by
  rw [cmp,cmpSpec_ZF,value]
  simpa [byteWord] using byteTest b 10

theorem compareNUL {s u : KernelState} {r : Syntax.Reg} {b : UInt8}
    (value : s.regValue r = byteWord b)
    (test : zero u = ((((s.regValue r).setWidth 8) &&& ((s.regValue r).setWidth 8)) == 0)) :
    zero u = (b == 0) := by
  rw [test,value]
  simpa [byteWord] using byteTest b 0

abbrev MoveIfZero (s u : KernelState) (dst src : Syntax.Reg) :=
  u.regValue dst = (if zero s then (s.regValue src).setWidth 32 else (s.regValue dst).setWidth 32).setWidth 64

theorem replaceLF {s u : KernelState} {dst src : Syntax.Reg} {b : UInt8} (space : s.regValue src = 32)
    (value : s.regValue dst = byteWord b) (flag : zero s = (b == 10)) (move : MoveIfZero s u dst src) :
    u.regValue dst = byteWord (afterLF b) := by
  rw [move,space,value,flag]
  cases test : b == 10 <;> simp [afterLF,test,byteWord]

theorem replaceNUL {s u : KernelState} {dst src : Syntax.Reg} {b : UInt8} (space : s.regValue src = 32)
    (value : s.regValue dst = byteWord (afterLF b)) (flag : zero s = (b == 0)) (move : MoveIfZero s u dst src) :
    u.regValue dst = byteWord (formatByte b) := by
  rw [move,space,value,flag]
  cases nul : b == 0 <;> cases lf : b == 10 <;> simp [formatByte,afterLF,nul,lf,byteWord]

end ProvableZdr.Gate.Proof.Sub.ChildSetup.Format

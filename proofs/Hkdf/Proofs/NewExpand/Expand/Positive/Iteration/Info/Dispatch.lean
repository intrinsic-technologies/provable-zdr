import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Prepare

set_option autoImplicit false

namespace Hkdf.Proofs.NewExpand.Expand.Info

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def updatePc (previous count : Nat) : BitVec 64 :=
  if count < 64 - previous then 0x2000f6f0 else if previous = 0 then 0x2000f7f5 else 0x2000f74b

def decodeComponents : List Component := [.reg 3, .reg 5, .reg 14, .reg 2, .reg 15, .flags, .rip]

variable [Bindings] {entry s : RamState} {boundary : ReturnBoundary} {key info previous : ByteArray}
  {ptr : BitVec 64} {length : Nat}

theorem selectUpdateObserved {cursorAddress : BitVec 64}
    (pre : SlicePre entry boundary key info ptr cursorAddress length)
    (pos : 0 < length) (limit : length ≤ 8160) (saved : SavedFrame entry s boundary length)
    (pc : s.RIP = 0x2000f721) (cursor : s.regValue .r13 = cursorAddress)
    (active : HmacAt s (stackPtr s + 272) key previous) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = updatePc (previous.size % 64) info.size ∧
      t.regValue .rbx = ptr ∧ t.regValue .rbp = BitVec.ofNat 64 info.size ∧
      t.regValue .r14 = BitVec.ofNat 64 (previous.size % 64) ∧
      t.regValue .rdx = BitVec.ofNat 64 (64 - (previous.size % 64)) ∧
      t.regValue .r15 = BitVec.ofNat 64 info.size - BitVec.ofNat 64 (64 - (previous.size % 64)) ∧
      AgreesExcept decodeComponents s t ∧
      DescriptorOperands boundary s ∧
      ∃ u, Advances boundary 8 s u ∧
        (info.size < 64 - previous.size%64 ∧ u = t ∨
          64 - previous.size%64 ≤ info.size ∧ u.RIP = 0x2000f742 ∧ Advances boundary 2 u t) := by
  have small := Nat.mod_lt previous.size (by decide : 0 < 64)
  obtain ⟨readPtr, readLen, ptrWord, lenWord⟩ := descriptorWords pre pos limit saved cursor
  have ctx := Counter.StackContext.of_pre pre.toBodyPre pos limit
  have index : MemReadable s (rspOf s + 335) 1 := by
    rw [show rspOf s = Counter.base entry from saved.sp]
    exact Counter.read_stack ctx saved.toRunning (off := 335) (by decide) (by decide)
  obtain ⟨v, run, ready, next, src, count, position, room, rest, ag, mem,operands⟩ :=
    readDescriptorObserved boundary (supportedMachine_readyToStep saved.machine) saved.loaded pc
      readPtr readLen index ctx.outside
  change AgreesExcept decodeComponents s v at ag
  have noWrites : StackWrites decodeComponents (stackPtr s) [] := by
    intro c hc a cover
    simp only [decodeComponents, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact cover.elim
  have savedV := (StackWrites.saved pre.toBodyPre pos limit saved run ready ag noWrites (by decide) (by decide)).1
  have posWord := bufferedBytes active
  have capacity : 64 - bufferIndex s = BitVec.ofNat 64 (64 - (previous.size % 64)) := by
    rw [posWord, ← BitVec.ofNat_sub_ofNat_of_le 64 (previous.size % 64) (by omega) (by omega)]
    rfl
  have lenNat : (inputLength s).toNat = info.size := by
    rw [lenWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pre.lengthFits]
  have capNat : (64 - bufferIndex s).toNat = 64 - (previous.size % 64) := by
    rw [capacity, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [lenNat, capNat] at next
  rw [lenWord, capacity] at rest
  rw [posWord] at position
  rw [capacity] at room
  have src' : v.regValue .rbx = ptr := src.trans ptrWord
  have count' : v.regValue .rbp = BitVec.ofNat 64 info.size := count.trans lenWord
  by_cases short : info.size < 64 - (previous.size % 64)
  · exact ⟨8, v, run, savedV, by simpa only [updatePc, ite_eq_left short] using next,
      src', count', position, room, rest, ag,operands,v,run,.inl ⟨short,rfl⟩⟩
  · obtain ⟨t, branch, readyT, branchPc, jump, _⟩ := branchOnBufferedBytes boundary ready
      savedV.loaded (by simpa only [ite_eq_right short] using next) ctx.outside
    have combined : AgreesExcept decodeComponents s t := (ag.trans jump).mono (by decide)
    have savedT := (StackWrites.saved pre.toBodyPre pos limit saved (run.trans branch) readyT combined
      noWrites (by decide) (by decide)).1
    have zero : (Operand.reg 14 : Operand 64).read v = 0 ↔ (previous.size % 64) = 0 := by
      rw [position]
      constructor
      · intro h
        have n := congrArg BitVec.toNat h
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (previous.size % 64) < 2^64 by omega),
          BitVec.reduceToNat] using n
      · intro h
        rw [h]
        rfl
    refine ⟨10, t, run.trans branch, savedT, ?_,
      (jump.read (n := 64) (r := 3) (by decide)).trans src',
      (jump.read (n := 64) (r := 5) (by decide)).trans count',
      (jump.read (n := 64) (r := 14) (by decide)).trans position,
      (jump.read (n := 64) (r := 2) (by decide)).trans room,
      (jump.read (n := 64) (r := 15) (by decide)).trans rest, combined,operands,v,run,
      .inr ⟨Nat.le_of_not_gt short,by simpa only [ite_eq_right short] using next,branch⟩⟩
    simpa only [updatePc, ite_eq_right short, zero] using branchPc

theorem selectUpdate {cursorAddress : BitVec 64}
    (pre : SlicePre entry boundary key info ptr cursorAddress length)
    (pos : 0 < length) (limit : length ≤ 8160) (saved : SavedFrame entry s boundary length)
    (pc : s.RIP = 0x2000f721) (cursor : s.regValue .r13 = cursorAddress)
    (active : HmacAt s (stackPtr s + 272) key previous) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = updatePc (previous.size % 64) info.size ∧
      t.regValue .rbx = ptr ∧ t.regValue .rbp = BitVec.ofNat 64 info.size ∧
      t.regValue .r14 = BitVec.ofNat 64 (previous.size % 64) ∧
      t.regValue .rdx = BitVec.ofNat 64 (64 - (previous.size % 64)) ∧
      t.regValue .r15 = BitVec.ofNat 64 info.size - BitVec.ofNat 64 (64 - (previous.size % 64)) ∧
      AgreesExcept decodeComponents s t := by
  obtain ⟨n,t,steps,sv,ip,ptr,len,index,room,left,frame,_,_⟩ := selectUpdateObserved pre pos limit saved pc cursor active
  exact ⟨n,t,steps,sv,ip,ptr,len,index,room,left,frame⟩

end Hkdf.Proofs.NewExpand.Expand.Info

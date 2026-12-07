import ProvableZdr.Llama2c.ChatLoop.Decode.Filter

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Filter
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)

/-- The release's safe_printf decision for a NUL-terminated piece. -/
def emits : List UInt8 → Bool
  | [] => false
  | [x] => ascii x.toBitVec || white x.toBitVec
  | _::_::_ => true

private theorem singleton {s v m} (x : UInt8) (a : word v 0=x.toBitVec.setWidth 64) :
    ∃ w, StepsLe Img.image 6 (block s .ascii v m) (block s (if emits [x] then .print else .flush) w m) ∧ Live v w := by
  obtain ⟨u,one,regs,val⟩ := printable (m:=m) s x.toBitVec a
  cases yes : ascii x.toBitVec with
  | true =>
    refine ⟨u,?_,regs⟩
    simpa [emits,yes] using one.mono (by decide : 3≤6)
  | false =>
    rw [yes] at one
    obtain ⟨w,two,last⟩ := whitespace (m:=m) s x.toBitVec (val.trans a)
    refine ⟨w,?_,regs.trans last⟩
    simpa [emits,yes] using one.trans two

/-- At both inlined copies, read only the bytes needed to decide whether
    to enter printf or go directly to fflush. All reads stay in the C string. -/
theorem safePrint {s v m bs} (str : CString m (pointer s v) bs) :
    ∃ w, StepsLe Img.image 11 (block s .first v m) (block s (if emits bs then .print else .flush) w m) ∧ Live v w := by
  obtain ⟨u,one,regs,a⟩ := first s str.head.1 str.head.2
  cases bs with
  | nil =>
    exact ⟨u,one.mono (by decide),regs⟩
  | cons x xs =>
    have nz : x.toBitVec≠(0 : BitVec 8) := str.head_nonzero
    have start : StepsLe Img.image 3 (block s .first v m) (block s .second u m) := by
      change StepsLe Img.image 3 _ (block s (if x.toBitVec==0 then .flush else .second) u m) at one
      rw [ite_eq_right (by intro yes; exact nz (beq_iff_eq.mp yes))] at one
      exact one
    have t := str.tail.head
    rw [← regs.ptr s] at t
    obtain ⟨z,two,next,r⟩ := second s t.1 t.2
    cases xs with
    | nil =>
      have atAscii : StepsLe Img.image 2 (block s .second u m) (block s .ascii z m) := two
      obtain ⟨w,test,last⟩ := singleton (s:=s) (m:=m) x (r.trans a)
      exact ⟨w,(start.trans atAscii).trans test,(regs.trans next).trans last⟩
    | cons y ys =>
      have present : y.toBitVec≠(0 : BitVec 8) := str.tail.head_nonzero
      have atPrint : StepsLe Img.image 2 (block s .second u m) (block s .print z m) := by
        change StepsLe Img.image 2 _ (block s (if y.toBitVec != 0 then .print else .ascii) z m) at two
        rw [ite_eq_left (bne_iff_ne.mpr present)] at two
        exact two
      exact ⟨z,(start.trans atPrint).mono (by decide),regs.trans next⟩

end ProvableZdr.Llama2c.ChatLoop.Decode.Filter

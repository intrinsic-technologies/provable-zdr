import ProvableZdr.Llama2c.BuildTokenizer.BuildMainHeader
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainPieceMalloc

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls

/-- The saved file register is set on the way into fread. The one-item
    comparison changes only flags after the external return. -/
theorem ReadArgs.returned {f v w m o log x} (issued : ReadArgs f v w m)
    (post : Fread.regularSpec.post (readCtx f v w m) o log) (test : RegistersKeptBut [19] o.values x) :
    word x 3=word v 3 ∧ word x 5=word v 5 ∧ word x 4=word v 4 ∧
    word x 12=f.file v ∧ word x 13=word v 13 ∧ word x 15=word v 15 ∧
    word x 53=word v 53 ∧ x[22].get 1=0 := by
  have output (i : Nat) (hi : i<Reg.count) (keep : i∉([19] : List Nat)) :=
    congrArg (Value.get 64) (test.get i hi keep)
  obtain ⟨bx,bp,fp,r13,_,r15,ctl⟩ := post.1.2.2
  have sp := post.1.2.1
  change word o.values 4=word w 4+8 at sp
  rw [issued.stack] at sp
  refine ⟨(output 3 (by decide) (by decide)).trans (bx.trans (congrArg (Value.get 64) issued.bx)),
    (output 5 (by decide) (by decide)).trans (bp.trans (congrArg (Value.get 64) issued.bp)),
    (output 4 (by decide) (by decide)).trans (sp.trans (by unfold slot; bv_omega)),
    (output 12 (by decide) (by decide)).trans (fp.trans issued.savedFile),
    (output 13 (by decide) (by decide)).trans (r13.trans (congrArg (Value.get 64) issued.r13)),
    (output 15 (by decide) (by decide)).trans (r15.trans (congrArg (Value.get 64) issued.r15)),
    (output 53 (by decide) (by decide)).trans ((congrArg Prod.fst ctl).trans (congrArg Prod.fst issued.controls)),
    (congrArg (Value.get 1) (test.get 22 (by decide) (by decide))).trans post.2.2⟩

/-- Block 10 tests the original 32,000 count and sets the score offset to
    zero. The first score read sees the same FILE, object, and stack. -/
theorem MainHeader.firstRegs {e caller c v m rs w o log x} (h : MainHeader e caller c v m rs)
    (issued : ReadArgs .header v w m) (post : Fread.regularSpec.post (readCtx .header v w m) o log)
    (test : RegistersKeptBut [19] o.values x) :
    (word x 15).setWidth 32=32000 ∧ ∀ y : Regs, y[3]=⟨64,0⟩ → RegistersKeptBut [3,19,20,21] x y →
      RecordRegs caller 0 (word v 0) e.tp y := by
  obtain ⟨_,bp,sp,fp,limit,count,fs,df⟩ := issued.returned post test
  refine ⟨by rw [count,h.regs.count]; decide,?_⟩
  intro y zero keep
  have get (i : Nat) (hi : i<Reg.count) (k : i∉([3,19,20,21] : List Nat)) := congrArg (Value.get 64) (keep.get i hi k)
  exact ⟨congrArg (Value.get 64) zero,
    (get 5 (by decide) (by decide)).trans (bp.trans h.regs.object),
    (get 4 (by decide) (by decide)).trans (sp.trans h.regs.stack),
    (get 12 (by decide) (by decide)).trans fp,(get 13 (by decide) (by decide)).trans (limit.trans h.regs.bytes),
    (get 53 (by decide) (by decide)).trans (fs.trans h.regs.fs),
    (congrArg (Value.get 1) (keep.get 22 (by decide) (by decide))).trans df⟩

/-- A record read preserves the stride, tokenizer object and active FILE
    across libc and the guarded item-count comparison. -/
theorem RecordRegs.afterRead {caller i ptr tp v f w m o log x} (r : RecordRegs caller i ptr tp v)
    (which : f≠.header) (issued : ReadArgs f v w m) (post : Fread.regularSpec.post (readCtx f v w m) o log)
    (test : RegistersKeptBut [19] o.values x) : RecordRegs caller i ptr tp x := by
  obtain ⟨off,bp,sp,fp,limit,_,fs,df⟩ := issued.returned post test
  have selected : f.file v=ptr := by cases f <;> first | exact (which rfl).elim | exact r.file
  exact ⟨off.trans r.offset,bp.trans r.object,sp.trans r.stack,fp.trans selected,limit.trans r.limit,fs.trans r.fs,df⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build

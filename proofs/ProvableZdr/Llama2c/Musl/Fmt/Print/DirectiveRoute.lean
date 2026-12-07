import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveFields

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

structure ConversionRegs (v w : Regs) (B next : BitVec 64) : Prop where
  stack : word w 4=B
  bp : word w 5=B+320#64
  cursor : word w 3=next
  count : w[8]=v[8]
  bare : word w 10=0
  width : word w 11=0
  empty : word w 12=0
  flags : word w 13=0
  df : w[22]=v[22]
  ctrl : savedControls w=savedControls v

/-- Both FILE error states consume the ordinary register argument before the
error test at block 96. -/
theorem fetchDirective {flag v m B p f ap k i base} (h : DirectiveInputWith flag m B p f ap k i base)
    (sp : word v 4=B) (bp : word v 5=B+320#64) (cursor : word v 3=p) (empty : word v 12=0) :
    Walk 299 (block 20 Fn.printf_core.b20 v m) 108 Fn.printf_core.b108
      (fun w m' => ConversionRegs v w B (p+1#64+1#64) ∧ m'=fetched m B ap k i base) := by
  let fr := h.room
  obtain ⟨a,_,e₁,ra,rfl⟩ := directiveStart k fr bp cursor empty h.letterRead h.letter
  have aMem := directiveWritesMem fr
  have fa := fr.ofSpace aMem.space
  have letterW : Away m (p+1#64) 1 (parserWrites B) := fun w hw =>
    h.letterAway w (List.mem_append_left _ hw)
  have ca := aMem.load (n:=8) h.letterRead.1 letterW
  have sa := aMem.load (n:=8) h.stateRead.1 h.stateAway
  have fileA : memLoad (directiveMem m B) (B+144#64) 64=f := by
    unfold directiveMem; scan_simp [fr.skipL,h.file]
  have argpos : memLoad (directiveMem m B) (B+112#64) 32=0xffffffff#32 := by
    unfold directiveMem; scan_simp [fr.skipL,fr.hitL]
  have va : memLoad (directiveMem m B) (B+120#64) 64=ap := by
    unfold directiveMem; scan_simp [fr.skipL,h.va]
  have rbp : word a 5=B+320#64 := (congrArg (Value.get 64) ra.loop.bp).trans bp
  obtain ⟨b,_,e₂,rb,rfl,bax,tag⟩ := directiveState k fa rbp ra.cursor ra.bare ra.width ra.flags
    (aMem.readable h.letterRead) (ca.trans h.letter) argpos (aMem.readable h.stateRead)
    (sa.trans h.stateByte) (fileA ▸ h.nonnull)
  have still := ra.loop.trans rb.loop
  have bSp := (congrArg (Value.get 64) still.sp).trans sp
  have bBp := (congrArg (Value.get 64) still.bp).trans bp
  have preWrites := parserWritesMem fr h.stack
  have prep := (h.pop.afterWrites preWrites h.listAway h.regAway h.popAway).1
  obtain ⟨c,_,e₃,rc,rfl⟩ := corePop k i base fa bSp bBp tag bax va (aMem.writable h.stack.write) prep
  refine ⟨c,_,((e₁.trans e₂).trans e₃).mono (by decide),?_,rfl⟩
  exact ⟨rc.sp,rc.bp.trans bBp,rc.cursor.trans rb.cursor,(rc.count.trans rb.count).trans ra.count,
    (congrArg (Value.get 64) rc.bare).trans rb.bare,(congrArg (Value.get 64) rc.width).trans rb.width,
    rc.r12.trans ((congrArg (Value.get 64) (rb.length.trans ra.length)).trans empty),
    rc.flags.trans rb.flags,rc.df.trans still.df,rc.controls.trans still.ctrl⟩

/-- Starting immediately after the empty literal, consume the two format
bytes, fetch the specified vararg, and reach the selected conversion body.
All memory assumptions refer to the starting machine state. -/
theorem directiveRoute {v m B p f ap k i base} (h : DirectiveInput m B p f ap k i base)
    (sp : word v 4=B) (bp : word v 5=B+320#64) (cursor : word v 3=p) (empty : word v 12=0) :
    Walk 379 (block 20 Fn.printf_core.b20 v m) (conversionBlock k) (conversionBody k)
      (fun w m' => ConversionRegs v w B (p+1#64+1#64) ∧ m'=dispatched m B ap k i base ∧
        DirectiveFields m' B f (k.load m (base+u64 (8*i.val)))) := by
  let fr := h.room
  obtain ⟨c,_,front,rc,rfl⟩ := fetchDirective h sp bp cursor empty
  have fetchedW := fetchedWritesMem (ap:=ap) (k:=k) (i:=i) (base:=base) fr h.stack
  have disW := dispatchedWritesMem (ap:=ap) (k:=k) (i:=i) (base:=base) fr h.stack
  have fields := directiveFields h
  have fileC : memLoad (fetched m B ap k i base) (B+144#64) 64=f := by
    have eq := fields.file
    unfold dispatched letterStore at eq
    simpa (disch := scan_disch) only [fr.skipL,fetchedW.space] using eq
  have readC := fetchedW.readable h.flagsRead
  have flagsC := fetchedW.load (n:=8) h.flagsRead.1 h.fileAway
  have charC := fetchedW.load (n:=8) h.letterRead.1 h.letterAway
  obtain ⟨d,_,e₄,rfl,rd,bx,dc,db,dw,de,df,idx⟩ := convertReady k (fr.ofSpace fetchedW.space) rc.bp
    rc.cursor fileC readC (by rw [flagsC]; exact h.clear) (fetchedW.readable h.letterRead)
    (charC.trans h.letter) rc.bare rc.flags
  have table := disW.load (n:=32) h.conversionRead.1 h.conversionAway
  obtain ⟨w,_,e₅,rfl,⟨wx,ws,wb,we,wf,_,_,wctrl⟩,live,wdf⟩ := conversionDispatch k idx
    (disW.readable h.conversionRead) (table.trans h.conversion)
  refine ⟨w,_,((front.trans e₄).trans e₅).mono (by decide),?_,rfl,fields⟩
  exact ⟨(congrArg (Value.get 64) (ws.trans rd.sp)).trans rc.stack,
    (congrArg (Value.get 64) (wb.trans rd.bp)).trans rc.bp,
    (congrArg (Value.get 64) (wx.trans bx)).trans rc.cursor,(live.r8.trans dc).trans rc.count,
    (congrArg (Value.get 64) (live.r10.trans db)).trans rc.bare,
    (congrArg (Value.get 64) (live.r11.trans dw)).trans rc.width,
    (congrArg (Value.get 64) (we.trans de)).trans rc.empty,(congrArg (Value.get 64) wf).trans df,
    (wdf.trans rd.df).trans rc.df,(wctrl.trans rd.ctrl).trans rc.ctrl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveRoute
import ProvableZdr.Llama2c.Musl.Fmt.Print.Loop

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

theorem fetchedSaved {flag c m B p f ap k i base} (h : DirectiveInputWith flag m B p f ap k i base)
    (saved : SavedFrame c B m) :
    SavedFrame c B (fetched m B ap k i base) ∧ memLoad (fetched m B ap k i base) (B+144#64) 64=f := by
  let fr := h.room
  have insideArg {m'} (a : BitVec 64) (r : Nat) (v : BitVec 32)
      (hs : Memory.space m'=Memory.space m) (fit : a.toNat+r/8≤336 ∧ 0<r/8) :=
    Region.loadInside (a:=a) (r:=r) fr (q:=ap) v h.apAway hs fit
  have insideLink {m'} (a : BitVec 64) (r : Nat) (v : BitVec 64)
      (hs : Memory.space m'=Memory.space m) (fit : a.toNat+r/8≤336 ∧ 0<r/8) :=
    Region.loadInside (a:=a) (r:=r) fr (q:=B-8#64) v h.linkAway hs fit
  have kept := fetchedWritesMem (ap:=ap) (k:=k) (i:=i) (base:=base) fr h.stack
  refine ⟨⟨fr.ofSpace kept.space,saved.sp,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals unfold fetched poppedMem popLink directiveMem
  all_goals scan_simp [insideArg,insideLink,fr.skipL,saved.ret,saved.rbx,saved.r12,saved.r13,saved.r14,saved.r15,saved.rbp,h.file]

/-- Block 96 takes the F_ERR edge after pop_arg and returns -1 without
reading the argument string or calling a writer. -/
theorem suppressedDirective {c v m B p f ap i base}
    (h : DirectiveInputWith (· ≠ 0) m B p f ap .pointer i base)
    (regs : BeforeDirective v B p 0) (ret : c.Returnable) (saved : SavedFrame c B m)
    (ctrl : savedControls v=savedControls c.args) :
    Runs 359 (block 20 Fn.printf_core.b20 v m) (fun o =>
      c.Returns o ∧ o.store=fetched m B ap .pointer i base ∧ word o.values 0=0xffffffff ∧ o.values[22]=v[22]) := by
  obtain ⟨w,_,route,wr,rfl⟩ := fetchDirective h regs.sp regs.bp regs.cursor regs.empty
  obtain ⟨frame,file⟩ := fetchedSaved h saved
  have foot := fetchedWritesMem (ap:=ap) (k:=ArgKind.pointer) (i:=i) (base:=base) h.room h.stack
  have bad : memLoad (fetched m B ap .pointer i base) f 8 &&& 32#8 ≠ 0 := by
    rw [foot.load (n:=8) h.flagsRead.1 h.fileAway]; exact h.clear
  have rbp : w[5].get 64=B+320#64 := wr.bp
  have fr := frame.region
  have low := ret.2
  suffices end_ : Runs (16+(16+(16+12))) (block 108 Fn.printf_core.b108 w (fetched m B ap .pointer i base)) _ from
    (by obtain ⟨o,path,post⟩ := end_; exact ⟨o,(route.exec path).mono (by decide),post⟩)
  core_step Fn.printf_core.b108_eval [rbp,fr.rdL]
  have mask : ∀ x : BitVec 8, x &&& 32#8 ≠ 0 → x &&& 32#8 = 32#8 := by decide +kernel
  core_step Fn.printf_core.b96_eval [rbp,fr.rdL,file,foot.readable h.flagsRead,mask _ bad]
  core_step Fn.printf_core.b566_eval []
  apply Scan.Runs.doneK lookupCore 12
  · rw [Thread.blockStep_enter lookupCore,Fn.printf_core.b567_eval]
    scan_simp [rbp,fr.rdL,frame.ret,low]; rfl
  · refine ⟨⟨rfl,?_,frame.rbx,frame.rbp,frame.r12,frame.r13,frame.r14,frame.r15,wr.ctrl.trans ctrl⟩,rfl,rfl,wr.df⟩
    change B+336#64=c.rsp+8
    rw [frame.sp]; bv_omega
  · decide

end ProvableZdr.Llama2c.Musl.Fmt.Print

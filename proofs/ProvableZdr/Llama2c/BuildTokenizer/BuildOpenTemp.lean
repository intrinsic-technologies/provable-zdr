import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenCoreWord
import ProvableZdr.Llama2c.Musl.Fmt.Print.StderrTempReady

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Stdio.Formats Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls
set_option maxRecDepth 6000

/-- The facts at the emitting core's entry that the generic stderr pass needs.
    `B` is 64 bytes below the core frame and `R` is fprintf's register-save area. -/
structure OpenCoreFacts (vf core : Call) (path B R : Ptr) (requireQuiet : Bool := true) : Prop where
  base : coreBase core=B+64#64
  vsp : vf.rsp=B+808#64
  stream : word core.args 7=stderr
  df : core.args[22].get 1=0
  file : ErrFile (requireQuiet:=requireQuiet) B 0 core.mem
  va : word core.args 2=B+440#64
  gp : memLoad core.mem (B+440#64) 32=u32 (8*2)
  vaBase : memLoad core.mem (B+440#64+16#64) 64=R
  vaRead : Readable core.mem (B+440#64) 24
  regs : Readable core.mem R 48
  regsAway : NumAway R 48 (errAway B)
  fmt : ProvableZdr.Llama2c.CString core.mem (word core.args 6) ((openRender vf core path).items.flatMap Item.bytes)
  fmtAway : NumAway (word core.args 6) (((openRender vf core path).items.flatMap Item.bytes).length+1) (errAway B)
  ops : ErrOps core.mem B R 2 ((openRender vf core path).items.flatMap Item.operands)
  tables : ErrTables B core.mem
  flush : OpenFlush vf core.mem

/-- Writing the diagnostic into the temporary buffer keeps the flush entry:
    only the frame scratch, gp_offset, buffer and FILE cursor changed. -/
theorem OpenFlush.afterEmit {requireQuiet : Bool} {vf core : Call} {B : Ptr} {L : Nat} {k : KernelData}
    (vsp : vf.rsp=B+808#64) (h : OpenFlush vf core.mem) (fin : ErrFinal (requireQuiet:=requireQuiet) B L core k) : OpenFlush vf k := by
  have kept := fin.kept
  have low := fin.file.low; have ab := fin.file.above; have small := fin.file.small
  have inj : AllInjective core.mem := fin.file.inj.of_space kept.space.symm
  have ul : Memory.userLimit=2^47 := rfl
  have bufN := fin.file.bufNat
  have f40 := stderr40
  have wallN : ∀ w∈errWall B, (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+392) ∨
      (B.toNat+440≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+444) ∨ (B.toNat+512≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨
      (w.1.toNat=0x417048 ∧ w.2=8) := by
    intro w hw
    simp only [errWall,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> dsimp only
    · exact .inl ⟨Nat.le_refl _,by omega⟩
    · exact .inr (.inl ⟨by err_arith low,by err_arith low⟩)
    · exact .inr (.inr (.inl ⟨by omega,by omega⟩))
    · exact .inr (.inr (.inr ⟨f40,rfl⟩))
  have far {x : BitVec 64} {r : Nat} (lo : x.toNat+r/8≤Memory.userLimit)
      (gap : ∀ w∈errWall B, x.toNat+r/8≤w.1.toNat ∨ w.1.toNat+w.2≤x.toNat) : memLoad k x r=memLoad core.mem x r := by
    apply kept.load_disj inj lo
    intro w hw; refine ⟨?_,gap w hw⟩
    rcases wallN w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> omega
  have file := h.stderr
  have fld (off bits : Nat) (hi : off+bits/8≤232) (nz : 0<bits/8) (gap : off+bits/8≤40 ∨ 48≤off) :
      field k (Vfprintf.stream vf) off bits=field core.mem (Vfprintf.stream vf) off bits := by
    rw [file]; unfold field; have a := stderrOff off (by omega)
    apply far (by omega)
    intro w hw; rcases wallN w hw with ⟨a',b⟩|⟨a',b⟩|⟨a',b⟩|⟨a',b⟩ <;> omega
  have old : (Vfprintf.oldBuffer vf).toNat=B.toNat+424 := by
    rw [show Vfprintf.oldBuffer vf=B+BitVec.ofNat 64 424 by unfold Vfprintf.oldBuffer Vfprintf.base; rw [vsp]; bv_omega]
    exact offLit low 424 (by decide)
  have sb : Vfprintf.scratchBuffer vf=errBuffer B := by unfold Vfprintf.scratchBuffer Vfprintf.base errBuffer; rw [vsp]; bv_omega
  refine ⟨⟨WriteRequest.fileAccessOfSpace h.call.file kept.space,kept.readable h.call.old,?_,
    (fld 72 64 (by decide) (by decide) (by decide)).trans h.call.target,kept.writable h.call.push⟩,
    ⟨(fld 88 64 (by decide) (by decide) (by decide)).trans h.window.buffer,
      (fld 96 64 (by decide) (by decide) (by decide)).trans h.window.size,?_,
      (fld 8 64 (by decide) (by decide) (by decide)).trans h.window.rpos,
      (fld 16 64 (by decide) (by decide) (by decide)).trans h.window.rend⟩,file,
    (fld 120 32 (by decide) (by decide) (by decide)).trans h.fd,h.stack.of_space kept.space,h.floor⟩
  · rw [far (by omega) (by intro w hw; rcases wallN w hw with ⟨a',b⟩|⟨a',b⟩|⟨a',b⟩|⟨a',b⟩ <;> omega)]
    exact h.call.nonnull
  · rw [file,fin.file.wbase,fin.file.wpos,fin.file.wend,sb]
    right
    have p := fin.file.posNat
    have e : (errBuffer B+80#64).toNat=B.toNat+592 := by
      rw [show errBuffer B+80#64=B+u64 592 by unfold errBuffer u64; bv_omega]; exact addNat low (by decide)
    rw [p,e,bufN]; omega

theorem openItems (path : Ptr) :
    SnItems [.literal (ascii "couldn't load "),.arg (.str path (ascii "/t")),.literal (ascii "\n")] :=
  .lit (by decide +kernel) (Or.inr ⟨_,_,_,rfl⟩) (.str (.lit (by decide +kernel) (Or.inl rfl) .nil))

/-- The failed-open formatter passes its final FILE and byte frame to the requested postcondition. -/
theorem openOutputBodyWith {requireQuiet : Bool} {vf core : Call} {path B R : Ptr} (h : OpenCoreFacts (requireQuiet:=requireQuiet) vf core path B R)
    {result : KernelData → Prop} (finish : ∀ k, ErrFinal (requireQuiet:=requireQuiet) B 17 core k → result k) :
    OpenOutputBodyWith requireQuiet vf core path result := by
  intro k saved kept fp va
  have total : ((openRender vf core path).bytes .tokenizer).length=17 := by
    change (renderTemplate .tokenizer [ArgVal.str (ascii "/t")]).length=17; decide +kernel
  change EmitReady (tempChoiceFor requireQuiet 17) core (coreBase core) (word core.args 7) ((openRender vf core path).bytes .tokenizer).length
    result
    [.literal (ascii "couldn't load "),.arg (.str path (ascii "/t")),.literal (ascii "\n")] (word core.args 6) 0 0 k
  rw [total,h.base,h.stream]
  rw [h.base] at saved kept
  change memLoad k (coreBase core+144#64) 64=word core.args 7 at fp
  rw [h.base,h.stream] at fp
  rw [h.base] at va
  have tot : itemsOutput [.literal (ascii "couldn't load "),.arg (.str path (ascii "/t")),.literal (ascii "\n")]=17 := by
    rw [itemsOutput_literal,itemsOutput_arg,itemsOutput_literal]
    change (ascii "couldn't load ").length+((stringOutput (ascii "/t")).count+((ascii "\n").length+itemsOutput []))=17
    decide +kernel
  exact stderrTempReady (openItems path) h.tables h.df h.file h.va h.gp h.vaBase h.vaRead h.regs h.regsAway h.fmt h.fmtAway
    h.ops (L:=17) tot (by decide) finish
    saved kept fp va

theorem openOutputBody {requireQuiet : Bool} {vf core : Call} {path B R : Ptr}
    (h : OpenCoreFacts (requireQuiet:=requireQuiet) vf core path B R) :
    OpenOutputBodyFor requireQuiet vf core path :=
  openOutputBodyWith h (fun _ fin => ⟨h.flush.afterEmit h.vsp fin,by rw [h.flush.stderr]; exact fin.file.clear⟩)

end ProvableZdr.Llama2c.BuildTokenizer.Build

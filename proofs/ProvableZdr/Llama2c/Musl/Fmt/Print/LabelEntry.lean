import ProvableZdr.Llama2c.Musl.Fmt.Print.LiteralRoute
import ProvableZdr.Llama2c.Musl.Fmt.Print.LiteralReturn
import ProvableZdr.Llama2c.Musl.Fmt.Print.Dry

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

abbrev label := ascii "Assistant: "

theorem labelLength : label.length=11 := by decide +kernel

/-- Memory read before the sole write in the release's literal-only call. -/
structure LabelEntry (c : Call) : Prop where
  room : Region c.mem (coreBase c) 336
  text : DryText c (coreBase c) (word c.args 6) label
  push : Writable code c.mem (coreBase c-8#64) 8
  nonnull : word c.args 7 ≠ 0
  read : Readable c.mem (word c.args 7) 1
  clear : memLoad c.mem (word c.args 7) 8 &&& 32#8 = 0
  apart : Apart c.mem (word c.args 7) 1 (coreBase c) 328

/-- State at the sole writer call. These equalities identify its ABI
arguments and the formatter values saved across the call. -/
structure LabelChild (c d : Call) : Prop where
  source : word d.args 7=word c.args 6
  length : word d.args 6=11
  file : word d.args 2=word c.args 7
  sp : d.rsp=coreBase c-8#64
  cursor : word d.args 3=word c.args 6+11
  bp : word d.args 5=coreBase c+320#64
  r12 : word d.args 12=11
  r15 : word d.args 15=11
  df : d.args[22]=c.args[22]
  ctrl : savedControls d.args=savedControls c.args
  writes : KeptBytes c.mem d.mem [(coreBase c,328),(coreBase c-8#64,8)]

theorem labelWrite (c : Call) (h : LabelEntry c) :
    ∃ d : Call, LabelChild c d ∧ d.ret=literalPC ∧
      ∀ u, Thread.enterFn image "__fwritex" d.args d.mem [literalFrame] = some u →
        StepsLe image 380 (block 0 Fn.printf_core.b0 c.args c.mem) u := by
  let B := coreBase c
  have bsp : c.rsp=B+328#64 := by dsimp [B,coreBase]; bv_omega
  obtain ⟨v,m,entry,fr,bp,ptr,cnt,prev,df,ctrl,sp,_⟩ := coreEntryWithArgs c B h.room bsp
  have room := h.room.ofSpace fr.kept.space
  have scratch : Region c.mem B 328 := by simpa using h.room.sub 0 328 (by decide) (by decide)
  have local_ := scratch.keptStore fr.kept (by simp) (u32 (intMax-(0+0))) (a:=128#64) (by decide)
  have text : ProvableZdr.Llama2c.CString m (word c.args 6) (label++[]) := by simpa using h.text.afterWrites fr.kept
  have noerror := local_.load (n:=8) h.read.1 (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact h.apart)
  obtain ⟨w,k,scan,keep,hk,ax,n,p,l,prev',q⟩ := literalRoute (n:=0) (k:=0) label [] room bp ptr cnt prev
    (by decide +kernel) text (by decide +kernel) (by decide +kernel) (.inl rfl) fr.file h.nonnull
    (local_.readable h.read) (by change memLoad _ _ 8 &&& 32#8 = 0; rw [noerror]; exact h.clear)
  subst k
  have hs := local_.space
  have wr := h.room.wrL (a:=136#64) hs (by decide : (136#64).toNat+4 ≤ 336 ∧ 0<4)
  have push := local_.writable h.push
  obtain ⟨d,child,step⟩ := literalWrite (by rw [keep.bp]; exact bp) (by rw [keep.sp]; exact sp)
    p ax l n (by decide +kernel) wr push []
  refine ⟨d,⟨child.source,(child.count.trans (by rw [labelLength]; decide)),child.stream,child.stack,?_,?_,?_,?_,?_,?_,?_⟩,
    child.returnPC push,?_⟩
  · unfold word; rw [child.bx,q,labelLength]; rfl
  · unfold word; rw [child.bp,keep.bp]; exact bp
  · unfold word; rw [child.r12,l,labelLength]; rfl
  · unfold word; rw [child.r15,prev',labelLength]; rfl
  · rw [child.df,keep.df,df]
  · rw [child.ctrl,keep.ctrl,ctrl]
  · rw [child.memory]
    exact (scratch.keptStore local_ (by simp) (u32 (0+0)) (a:=136#64) (by decide)).trans
      (KeptBytes.store _ (B-8#64) literalPC)
  · intro u entered
    rw [entered] at step
    exact ((entry.trans scan).trans (StepsLe.blockAt lookupCore step (by decide :
      max 1 (Fn.printf_core.counts 18).length ≤ 16))).mono (by decide +kernel)

end ProvableZdr.Llama2c.Musl.Fmt.Print

import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitReady

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

theorem compileItems {s writer} {choice : WriterChoice s writer} {c B f total result}
    (aligned : AlignedRead) (ret : c.Returnable) (items : List Item) {p n prev m v}
    (ready : EmitReady choice c B f total result items p n prev m) (regs : HeadRegs v B p n prev)
    (orig : Origin c v) : WriteProgram s writer choice.limit (itemCost items) f (fun o => EmitEnd c total o ∧ result o.store)
      (items.flatMap Item.chunks) (block 14 Fn.printf_core.b14 v m) := by
  induction items generalizing p n prev m v with
  | nil =>
    obtain ⟨ready,kept⟩ := ready
    obtain ⟨o,run,abi,st,val_,df⟩ :=
      loopFinish regs ready.frame ret ready.file ready.fits ready.read ready.nul orig.ctrl
    refine ⟨.core (by rfl),o,run,⟨⟨abi,ready.count ▸ val_,df.trans orig.df⟩,st ▸ kept⟩,?_,.inl rfl,fun nt => st ▸ nt⟩
    rw [st]; exact SuccessfulBytes.refl s f m
  | cons i rest ih =>
    cases i with
    | literal bs =>
      obtain ⟨h,pos,fit,issue⟩ := ready
      obtain ⟨d,site,path⟩ := literalSite h regs.stack regs.bp regs.cursor regs.count regs.previous fit
      have use := issue v orig regs d site
      change WriteProgram _ _ _ (256+12*bs.length+itemCost rest) _ _ (bs::rest.flatMap Item.chunks) _
      apply WriteProgram.mono (c:=max (208+12*bs.length) (48+itemCost rest)) _ (Nat.le_refl _) (by omega)
      apply WriterUse.issue (t:=block 14 Fn.printf_core.b14 v m) (kind:=.direct) (frame:=literalFrame) use (.ofLocal (.core (by rfl)) path) ⟨site.file,site.length,site.source ▸ site.bytes⟩
      intro o abi dir ok
      obtain ⟨footer,next⟩ := ok
      obtain ⟨w,m',steps,eq,wr,df,ctrl⟩ := literalNext site abi footer pos (by omega)
      subst m'
      refine ⟨block 19 Fn.printf_core.b19 o.values o.store,rfl,literalResume abi site.link,?_⟩
      exact (ih next wr (orig.afterStep ((df.trans dir).trans site.df) ctrl)).prefix (.core (by rfl)) steps
        (SuccessfulBytes.refl s f o.store)
    | arg op =>
      obtain ⟨h,fit,issue⟩ := ready
      obtain ⟨d,site,path⟩ := literalSite h regs.stack regs.bp regs.cursor regs.count regs.previous (by simpa using fit)
      have use := issue v orig regs d site
      change WriteProgram _ _ _ (1400+op.scanCost+itemCost rest) _ _ ([]::(op.output.chunks++rest.flatMap Item.chunks)) _
      apply WriteProgram.mono (c:=max (208+12*0) (32+(1100+op.scanCost+itemCost rest))) _ (Nat.le_refl _) (by omega)
      apply WriterUse.issue (t:=block 14 Fn.printf_core.b14 v m) (kind:=.direct) (frame:=literalFrame) use (.ofLocal (.core (by rfl)) path) ⟨site.file,site.length,site.source ▸ site.bytes⟩
      intro o abi dir ok
      obtain ⟨ft,args⟩ := ok
      obtain ⟨w,m',steps,eq,wr,df,ctrl⟩ := emptyNext site abi ft
      subst m'
      have origin := orig.afterStep ((df.trans dir).trans site.df) ctrl
      have prog := compileOperand (cost:=itemCost rest) (finish:=fun o => EmitEnd c total o ∧ result o.store) (rest:=rest.flatMap Item.chunks)
        aligned op wr (args w origin wr) (fun u m' ur ud uc more => ih more ur (origin.afterStep ud uc))
      refine ⟨block 19 Fn.printf_core.b19 o.values o.store,rfl,literalResume abi site.link,?_⟩
      exact prog.prefix (.core (by rfl)) steps (SuccessfulBytes.refl s f o.store)

end ProvableZdr.Llama2c.Musl.Fmt.Print

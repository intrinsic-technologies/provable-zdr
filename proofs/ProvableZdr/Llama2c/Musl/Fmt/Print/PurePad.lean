import ProvableZdr.Llama2c.Musl.Fmt.Print.PureReplay

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

/-- A counted __fwritex contract suffices for the two actions. The padding
route executes its real memset, writer, guarded return and epilogue. -/
theorem pureActions {s : FileSink} {w : CallsSpec true} {limit cost}
    (write : ∀ (ctx : w.Ctx) (d : Call), w.size ctx≤limit → w.pre ctx d.args d.mem →
      ∃ o, ExecWithin image cost (WriteAction.direct.entry d.args d.mem []) o ∧ w.post ctx o []) :
    PureActions s w limit (57+cost) := by
  intro action ctx d bound pre
  cases action with
  | direct =>
    obtain ⟨o,exec,post⟩ := write ctx d bound pre
    exact ⟨o,exec.mono (by omega),post⟩
  | padZero =>
    obtain ⟨holds,ret,entry,ready⟩ := pre
    change LabelContext w at ctx
    have same (x y : Call) (h : y.Holds x.args x.mem) : x=y := by
      cases x; cases y; obtain ⟨rfl,rfl⟩ := h; rfl
    have eq := same d ctx.caller holds
    subst d
    obtain ⟨child,site,path⟩ := padWritePath ctx.caller entry
    obtain ⟨size,ok,quiet,res⟩ := ready child site
    obtain ⟨mid,exec,post⟩ := write (ctx.write child) child (Nat.le_trans size bound) ok
    obtain ⟨abi,footer,bytes⟩ := res mid [] post
    obtain ⟨o,run,outer,store,df⟩ := padFinish site ret abi footer.footer
    obtain ⟨k,y,cap,steps,back⟩ := exec.under rfl [padWriterFrame]
    have restore := padResume abi site.ret []
    have trail : StepsLe image (cost+1) (WriteAction.direct.entry child.args child.mem [padWriterFrame])
        (padAt 10 Fn.pad_part_0.b10 mid.values mid.store) := ⟨k+1,by omega,steps.trans (.succ (back.trans restore) (.zero _))⟩
    have head := path _ (WriteAction.direct.enters child [padWriterFrame])
    have full := (head.trans trail).exec run
    refine ⟨o,full.mono (by omega),outer,child,mid,site,post,store,df,store ▸ footer.timer,?_⟩
    rw [store]; exact fun clear => s.append quiet (bytes clear)

end ProvableZdr.Llama2c.Musl.Fmt.Print

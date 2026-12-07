import ProvableZdr.Llama2c.BuildTokenizer.BuildNullRead
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileKernelFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio ReadRequest

private theorem ttyFrame {m k W} (h : KeptBytes m k W) : k.ttys=m.ttys := by
  obtain ⟨_,rfl⟩ := h.eq; rfl

private theorem nullKernel {a tid rs raw m} (h : NullCallback.Logged a tid rs raw m) :
    m.ttys=a.caller.mem.ttys := by
  obtain ⟨before,answers,out,file,log,cur,inc,_,_,_,_,data,back⟩ := h
  have entered := (congrArg KernelData.ttys inc.eq_tasks).trans (ttyFrame (frame a.caller a.buf))
  exact (congrArg KernelData.ttys back.eq_tasks).trans (data.data.kernelFrame.terminal.trans entered)

/-- At all null fread endpoints the actual fault store has the entry tty
    table. This includes the scalar path that read ahead into FILE.buf. -/
theorem nullFaultTtys {K c tid u rs} (h : FreadNull.spec.fault K c tid u rs) :
    u.cursor.store.ttys=c.mem.ttys := by
  change (if _ then _ else _) at h
  split at h
  · obtain ⟨a,refill,raw,m,v,logged,_,_,_,_,_,store⟩ := h
    obtain ⟨o,x,mode,_,_,child⟩ := refill.site
    have childFrame : KeptBytes o.store a.caller.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
    have prev := (ttyFrame childFrame).trans ((ttyFrame mode.frame).trans (ttyFrame (Fread.initialFrame c)))
    have saved := ttyFrame (KeptBytes.store m (word v 4-8) (ReadReply.link true))
    have pack := ttyFrame (KeptBytes.store (ReadReply.spilled true v m) (word a.caller.args 7+8) ((raw+a.buf)++a.buf))
    have pos := ttyFrame (KeptBytes.store (ScalarFault.cursorPair (ReadReply.spilled true v m) (word a.caller.args 7) a.buf raw)
        (word a.caller.args 7+8) (a.buf+1))
    rw [store]; exact pos.trans (pack.trans (saved.trans ((nullKernel logged).trans prev)))
  · exact ttyFrame h.2.2.2

theorem nullFaultWritten {K f v w m tid u rs} (session : Session)
    (h : FreadNull.spec.fault K (readCtx f v w m) tid u rs) : written session u.cursor.store=written session m := by
  have before := ttyFrame (KeptBytes.store (f.store v m) (slot v) f.pc)
  have field : (f.store v m).ttys=m.ttys := by
    cases f with
    | header | score | length => rfl
    | piece => exact ttyFrame (KeptBytes.store m (word v 14) (word v 0))
  have ttys := (nullFaultTtys h).trans (before.trans field)
  unfold written KernelData.tty?
  rw [ttys]

end ProvableZdr.Llama2c.BuildTokenizer.Build

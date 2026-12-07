import ProvableZdr.Llama2c.Musl.Stdio.SeekDispatch

namespace ProvableZdr.Llama2c.Musl.Stdio.Seek
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
theorem syscallSite : SysCall image "__lseek" (Fn.__lseek.ir place___lseek) 1 2 := by
  let e : Entry KernelData := ⟨Fn.__lseek.fn,place___lseek⟩
  have found : image.entry "__lseek" = some e :=
    Image.ofList_entry (code := code) namesNodup (e := e)
      (i := entries.findIdx (fun entry => entry.fn.name == "__lseek")) rfl
  exact ⟨lookup___lseek,⟨rfl,_,rfl,rfl⟩,0x410a6d,Image.blockAddr_of_entry found 1,Image.blockAddr_of_entry found 2⟩

set_option maxRecDepth 8192 in
theorem resumeAddress : image.blockAddr "__lseek" 2 = some 0x410a6f := by
  exact Image.ofList_blockAddr (code := code) namesNodup (e := ⟨Fn.__lseek.fn,place___lseek⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__lseek")) rfl 2

theorem capture {v w : Regs} (live : ∀ i (hi : i < Reg.count), Live (Fn.__lseek.live 1) i → w[i] = v[i]) :
    (callArguments w).arg1 = (callArguments v).arg1 ∧ (callArguments w).arg2 = (callArguments v).arg2 ∧
    (callArguments w).arg3 = (callArguments v).arg3 ∧ Keep v w := by
  have same (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__lseek.live 1) i) := live i hi h
  have ctrl := savedControls_of_eq (congrArg (Value.get 64) (same 53 (by decide) (by decide)))
    (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
      (same 39 (by decide) (by decide)))
  exact ⟨congrArg (Value.get 64) (same 7 (by decide) (by decide)),
    congrArg (Value.get 64) (same 6 (by decide) (by decide)),
    congrArg (Value.get 64) (same 2 (by decide) (by decide)),
    same 3 (by decide) (by decide), same 4 (by decide) (by decide), same 5 (by decide) (by decide),
    same 12 (by decide) (by decide), same 13 (by decide) (by decide), same 14 (by decide) (by decide),
    same 15 (by decide) (by decide), ctrl⟩

/-- The syscall return's sign test accepts the entire release offset range. Its
normalizer returns through the original caller's slot without a memory write. -/
theorem finish (c : Call) (v : Regs) (m : KernelData) (keep : Keep c.args v)
    (space : m.currentSpace? = c.mem.currentSpace?) (backing : m.backing = c.mem.backing)
    (ret : c.Returnable) (good : ¬Musl.ErrorResult (word v 0)) :
    ∃ o, ExecWithin image 16 (callee 2 Fn.__lseek.b2 v m []) o ∧ c.Returns o ∧
      word o.values 0 = word v 0 ∧ o.store = m := by
  let resume : Call := ⟨v,m⟩
  have rsp : resume.rsp = c.rsp := congrArg (Value.get 64) keep.2.1
  have tag : resume.ret = c.ret := by
    change memLoad m resume.rsp 64 = _
    rw [rsp]; exact Musl.memLoad_of_memory space backing _ _
  have rd : Readable m resume.rsp 8 := by
    rw [rsp]
    exact ⟨ret.1.1,Accessible.of_space' (congrArg (·.getD {}) space) ret.1.2⟩
  obtain ⟨o,steps,returns,value,_,_,store⟩ := reply resume ⟨rd,tag ▸ ret.2⟩ (fun bad => (good bad).elim)
  have p : (Call.mk v c.mem).Returns o := by
    have same : (Call.mk v c.mem).ret = c.ret := by
      change memLoad c.mem resume.rsp 64 = _; rw [rsp]; rfl
    exact ⟨returns.1.trans (by rw [tag,same]),returns.2⟩
  exact ⟨o,steps,keep.tail_returns p,by simpa only [resume,ite_eq_right good] using value, store good⟩

end ProvableZdr.Llama2c.Musl.Stdio.Seek

import ProvableZdr.Llama2c.ReadCheckpoint.OpenedFile

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls
open Img

theorem failedCloseMemory {a tid ev m final_} (close : Fopen.Closed a tid ev m final_) (nk : NoKvm m) :
    final_.currentSpace?=m.currentSpace? ∧ final_.backing=m.backing := by
  obtain ⟨args,k,_,eff,back⟩ := close.effect
  have cur := close.before.current.symm.trans close.current
  have caps := eff.kept (close.before.noKvm nk)
  have view : k.currentSpace?=ev.1.external.currentSpace? := by
    unfold KernelData.currentSpace? KernelData.currentTask? KernelData.task? KernelData.space?
    rw [caps.1,caps.2.1,caps.2.2.1]
  have start := (phaseSame close.before cur).1
  have end_ := (phaseSame back (caps.1.trans close.current)).1
  exact ⟨(end_.space.trans view).trans start.space,(end_.backing.trans caps.2.2.2).trans start.backing⟩

/-- A failed tokenizer fopen can be denied at open or close an fd after
    malloc returns null. In both cases the caller retains its writable stack. -/
theorem failedOpenWindow {a : Fopen.Context} {tid o rs below above}
    (h : Fopen.Result a tid o rs) (null : word o.values 0=0)
    (here : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp below above)
    (depth : 1120≤below) (top : 8≤above) (codeEq : a.E.code=code)
    (instructions : ∀ x∈a.E.code, FileHeap.Foreign a.E x.1 1)
    {rsp lo hi} (win : Window a.caller.mem rsp lo hi)
    (foreign : FileHeap.Foreign a.E (rsp-BitVec.ofNat 64 lo) (lo+hi)) : Window o.store rsp lo hi := by
  have spills := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  cases h with
  | denied r err raw saved zero frame errno df =>
    exact win.of_space (frame.space.trans (((reply r (r.before.current.symm.trans r.current)).1.mspace).trans spills.space))
  | opened _ _ _ _ nz ret _ _ => exact (nz (ret.symm.trans null)).elim
  | @failed e m v inner mid ans event r saved child returned zero closed _ _ =>
    have initial := fdopenHere here depth top (replyCurrent r) r saved child
    have view := (reply r (r.before.current.symm.trans r.current)).1.mspace
    have start := win.of_space ((Fdopen.prefixFrame inner).space.trans (child.frame.space.trans (view.trans spills.space)))
    obtain ⟨H,_,allocated,A,_,fail|done_⟩ := returned.allocation
    · have mapped := windowAfter A.heap initial.inv codeEq instructions start foreign
      have noKvm := A.heap.sys.ready.kvm
      obtain ⟨_,_,store⟩ := fail
      exact (store ▸ mapped).of_space (congrArg (fun s : Option AddressSpace => s.getD {}) (failedCloseMemory closed (store ▸ noKvm)).1)
    · exact (done_.file.rep.nonnull zero).elim

end ProvableZdr.Llama2c.BuildTokenizer.Build

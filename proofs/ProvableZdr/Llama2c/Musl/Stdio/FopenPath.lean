import ProvableZdr.Llama2c.Musl.Stdio.FopenCleanup

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The first SYS_open presents the same direction flag as the public entry,
including the calls to strchr and the flag decoder under the caller's stack. -/
theorem request {c} (h : OpenEntry.Room c) (s : List (Frame KernelData)) :
    ∃ t w v, Thread.enterFn image "fopen" c.args c.mem s=some t ∧
      StepsLe image 310 t (block 4 Fn.fopen.b4 w (OpenEntry.requestMem c) s) ∧
      (block 4 Fn.fopen.b4 w (OpenEntry.requestMem c) s).step image=.kernel v (OpenEntry.requestMem c) (.block "fopen" 4 5 s) ∧
      OpenEntry.Request c v ∧ v[22]=c.args[22] := by
  obtain ⟨t,w,v,ent,path,sys,req⟩ := OpenEntry.request h []
  have source : Thread.enter image "fopen" 4 w (OpenEntry.requestMem c) []=some (block 4 Fn.fopen.b4 w (OpenEntry.requestMem c) []) := by
    rw [Thread.enter_of_func lookup]; rfl
  have flag : w[22]=c.args[22] := (Direction.steps path (Direction.startFn (s:=[]) (by decide) trivial ent)).2.2.choose_spec.1
  have sysDF := Direction.step (d:=c.args[22]) ⟨"fopen",4,w,_,[],by decide,trivial,flag,source⟩; rw [sys] at sysDF
  have under := Direction.prefixUnder path s
  rw [Thread.enterFn_stack_eq ent] at under
  refine ⟨_,w,v,?_,under,?_,req,sysDF⟩
  · rw [Thread.enterFn_stack (stack:=[]) s,ent]; rfl
  · apply KernelStep.instruction openSite
    rw [Thread.blockStep_enter lookup,Fn.fopen.b4_eval,Thread.transfer_call_sys] at sys ⊢
    cases sys; rfl

theorem toChild {c token v m} (r : Saved c v) (room : NormRoom v m) (ax : word v 0=fd token)
    (write : Writable code m (slot c (6 : Slot)) 8) (s : List (Frame KernelData)) :
    ∃ inner u, Thread.enterFn image "__fdopen" inner.args inner.mem (childFrame::s)=some u ∧
      StepsLe image 26 (block 5 Fn.fopen.b5 v m s) u ∧ Child c inner (spilled v m) token ∧ inner.args[22]=v[22] := by
  obtain ⟨w,k,p,norm⟩ := normalize room []
  have ok : ¬Musl.ErrorResult (word v 0) := by rw [ax]; cases token <;> decide
  have val := norm.ax.trans (ite_eq_right (α:=Ptr) ok)
  obtain rfl := norm.success ok
  have reg := r.kept norm.sp norm.saved
  have spill := KeptBytes.store m (word v 4-8) normPC
  obtain ⟨inner,u,atFn,route,child⟩ := dispatch reg (val.trans ax) (spill.writable write) []
  have path := p.trans route
  have source : Thread.enter image "fopen" 5 v m []=some (block 5 Fn.fopen.b5 v m []) := by rw [Thread.enter_of_func lookup]; rfl
  have run := (show Direction.Start v[22] (block 5 Fn.fopen.b5 v m []) from ⟨_,_,_,_,[],by decide,trivial,rfl,source⟩).running
  have flag := Direction.enterFnDF atFn (Direction.steps path run)
  have under := Direction.prefixUnder path s
  rw [Thread.enterFn_stack_eq atFn] at under
  refine ⟨inner,_,?_,under,child,flag⟩
  rw [Thread.enterFn_stack (stack:=[childFrame]) (childFrame::s),atFn]; rfl

theorem denied {c v m} (r : Saved c v) (room : NormRoom v m) (bad : Musl.ErrorResult (word v 0))
    (f : Footer c m) (ret : c.Returnable) (apart : ∀ i : Slot, i.val≤4 → ∀ x∈normRanges v m, Apart m (slot c i) 8 x.1 x.2) :
    ∃ o, ExecWithin image 30 (block 5 Fn.fopen.b5 v m []) o ∧ c.Returns o ∧ word o.values 0=0 ∧
      KeptBytes m o.store (normRanges v m) ∧ memLoad o.store (Musl.errnoSlot (spilled v m) (word v 53)) 32=(-(word v 0)).setWidth 32 := by
  obtain ⟨w,k,path,norm⟩ := normalize room []
  have regs := r.kept norm.sp norm.saved
  obtain ⟨o,ep,abi,zero,mem⟩ := errorReturn (f.kept norm.frame apart) ret regs.toRemain (norm.ax.trans (ite_eq_left bad))
  exact ⟨o,path.exec ep,abi,zero,mem ▸ norm.frame,mem ▸ norm.errno bad⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fopen

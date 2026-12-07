import ProvableZdr.Llama2c.Musl.Stdio.FreadEntry
import ProvableZdr.Llama2c.Musl.Stdio.Direction

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The pop sequence and return guard in the two frozen stdio routines have
identical machine effects on the same six saved registers and stack slots. -/
theorem epilogue_eq (v : Regs) (m : KernelData) :
    (block 17 Fn.fread.b17 v m).blockStep image = (Fgets.block 26 Fn.fgets.b26 v m).blockStep image := by
  rw [Thread.blockStep_enter lookup,Thread.blockStep_enter Fgets.lookup,Fn.fread.b17_eval,Fn.fgets.b26_eval]
  repeat' first | rfl | split

theorem epilogue {c v m} (frame : Fgets.ExitFrame c m) (sp : word v 4 = c.rsp-72)
    (ctrl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin image 8 (block 17 Fn.fread.b17 v m) o ∧ c.Returns o ∧ word o.values 0 = word v 0 ∧ o.store = m ∧ o.values[22]=v[22] := by
  obtain ⟨o,step,abi,value,store⟩ := Fgets.epilogue_step frame sp ctrl
  have entry : Thread.enter image "fgets" 26 v m [] = some (Fgets.block 26 Fn.fgets.b26 v m) := by
    rw [Thread.enter_of_func Fgets.lookup]; rfl
  have dir := Direction.within (by decide) entry
    (ExecWithin.doneAt Fgets.lookup step (by decide : (Fn.fgets.counts 26).length ≤ 8))
  rw [←epilogue_eq] at step
  exact ⟨o,ExecWithin.doneAt lookup step (by decide : (Fn.fread.counts 17).length ≤ 8),
    abi,value,store,dir⟩

/-- Once every requested byte has been accounted for, fread returns the
saved item count. No further FILE access occurs on this unlocked path. -/
theorem complete {c v m} (frame : Fgets.ExitFrame c m) (sp : word v 4 = c.rsp-72)
    (ctrl : savedControls v = savedControls c.args) (noneLeft : word v 3 = 0)
    (lockRead : Readable m (flag c) 4) (unlocked : memLoad m (flag c) 32 = 0) :
    ∃ o, ExecWithin image 15 (block 10 Fn.fread.b10 v m) o ∧ c.Returns o ∧
      word o.values 0 = word v 13 ∧ o.store = m ∧ o.values[22]=v[22] := by
  have finish : ∃ w, (block 10 Fn.fread.b10 v m).blockStep image = .next (block 18 Fn.fread.b18 w m) ∧
      word w 4 = c.rsp-72 ∧ word w 13 = word v 13 ∧ savedControls w = savedControls c.args ∧ w[22]=v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b10_eval]
    change Value.get 64 v[3] = 0 at noneLeft
    rw [noneLeft]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,sp,rfl,ctrl,rfl⟩
  obtain ⟨w,finish,ws,wi,wc,wd⟩ := finish
  have lock : ∃ u, (block 18 Fn.fread.b18 w m).blockStep image = .next (block 19 Fn.fread.b19 u m) ∧
      word u 4 = c.rsp-72 ∧ word u 13 = word v 13 ∧ savedControls u = savedControls c.args ∧ u[22]=v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b18_eval]
    have loc : Value.get 64 w[4]+4 = flag c := by change word w 4+4=_; rw [ws]; unfold flag; bv_omega
    rw [loc,ite_eq_left lockRead,unlocked]
    change ∃ u, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,ws,wi,wc,wd⟩
  obtain ⟨u,lock,us,ui,uc,ud⟩ := lock
  have result : ∃ x, (block 19 Fn.fread.b19 u m).blockStep image = .next (block 17 Fn.fread.b17 x m) ∧
      word x 4 = c.rsp-72 ∧ word x 0 = word v 13 ∧ savedControls x = savedControls c.args ∧ x[22]=v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b19_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,us,ui,uc,ud⟩
  obtain ⟨x,result,xs,xi,xc,xd⟩ := result
  obtain ⟨o,done_,abi,value,store,df⟩ := epilogue frame xs xc
  exact ⟨o,ExecWithin.step lookup (N:=2) (by decide) (by decide) finish
    (ExecWithin.step lookup (N:=3) (by decide) (by decide) lock
    (ExecWithin.step lookup (N:=2) (by decide) (by decide) result done_)),abi,value.trans xi,store,df.trans xd⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fread

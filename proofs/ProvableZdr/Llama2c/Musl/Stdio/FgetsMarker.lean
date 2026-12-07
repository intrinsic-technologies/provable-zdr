import ProvableZdr.Llama2c.Musl.Stdio.FgetsCall
import ProvableZdr.Llama2c.Musl.Stdio.UflowInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem markerReturn {c v m} (frame : ExitFrame c m) (saved : Registers c v)
    (pos : word v 12 = dest c) (rc : word v 0 = 0xffffffff) :
    ∃ o, ExecWithin image 15 (block 29 Fn.fgets.b29 v m) o ∧
      c.Returns o ∧ word o.values 0 = 0 ∧ o.store = m := by
  have fail : ∃ w, (block 29 Fn.fgets.b29 v m).blockStep image = .next (block 31 Fn.fgets.b31 w m) ∧
      Registers c w ∧ word w 12 = dest c := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b29_eval]
    unfold word at rc
    rw [rc]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨saved.file,saved.sp,saved.dest,saved.lock,saved.ctrl⟩,pos⟩
  obtain ⟨w,fail,wf,wp⟩ := fail
  have noData : ∃ u, (block 31 Fn.fgets.b31 w m).blockStep image = .next (block 25 Fn.fgets.b25 u m) ∧
      word u 4 = c.rsp-72 ∧ word u 14 = 0 ∧ savedControls u = savedControls c.args ∧ word u 0 = 0 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b31_eval]
    have same : Value.get 64 w[13] = Value.get 64 w[12] := wf.dest.trans wp.symm
    simp only [same,cmpSpec_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.fgets.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,wf.sp,wf.lock,wf.ctrl,rfl⟩
  obtain ⟨u,noData,sp,lock,ctrl,ax⟩ := noData
  have unlocked : ∃ x, (block 25 Fn.fgets.b25 u m).blockStep image = .next (block 26 Fn.fgets.b26 x m) ∧
      word x 4 = c.rsp-72 ∧ savedControls x = savedControls c.args ∧ word x 0 = 0 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b25_eval]
    unfold word at lock; rw [lock]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,sp,ctrl,ax⟩
  obtain ⟨x,unlocked,sp,ctrl,ax⟩ := unlocked
  obtain ⟨o,path,abi,val,store⟩ := epilogue frame sp ctrl
  exact ⟨o,ExecWithin.step lookup (N:=2) (by decide) (by decide) fail
    (ExecWithin.step lookup (N:=3) (by decide) (by decide) noData
    (ExecWithin.step lookup (N:=2) (by decide) (by decide) unlocked path)),abi,val.trans ax,store⟩

structure Marker where
  caller : Call
  id : TtyId
  tty : Tty
  tail : List Tty.Input

abbrev Marker.op (a : Marker) := Uflow.Input.marker a.id a.tty a.tail

def markerSpec : CallsSpec true where
  Ctx := Marker
  pre a v m := a.caller.Holds v m ∧ Entry a.caller ∧ a.caller.Returnable ∧
    ∀ inner, Child a.caller inner → Resume a.caller a.op inner
  post a o rs := a.caller.Returns o ∧ word o.values 0 = 0 ∧ ∃ inner out,
    Child a.caller inner ∧ Uflow.Post ⟨inner,a.op⟩ out rs ∧ o.store = out.store

theorem marker_budget : ∀ limit, CallsBudgetAt image "fgets" markerSpec limit 156 := by
  apply singleRefill markerSpec 15
  intro a v m hp
  obtain ⟨holds,entry,ret,h⟩ := hp
  refine ⟨a.caller,a.op,holds,entry,?_⟩
  intro inner child _
  have resume := h inner child
  refine ⟨resume.ready,?_⟩
  intro out rs post
  obtain ⟨frame,saved,pos,_⟩ := child.restore entry ret resume post
  obtain ⟨o,path,abi,val,store⟩ := markerReturn frame saved pos post.2.1
  exact ⟨o,path,abi,val,inner,out,child,post,store⟩

theorem marker_contract : SatisfiesCalls image "fgets" markerSpec := fun limit => ⟨156,marker_budget limit⟩

theorem Child.invariant {c inner s H files phase} (child : Child c inner)
    (inv : StdioInv s (FileHeap.owns H) files phase c.mem)
    (apart : StackApart c.mem files (ranges c (allSpills c))) : StdioInv s (FileHeap.owns H) files phase inner.mem := by
  rw [child.mem]; exact inv.afterStack (called_frame c) apart

/-- Completed fgets on the marker returns null and leaves the arbitrary tty
tail behind sticky EOF, with every persistent FILE represented. -/
theorem marker_preserve {a o rs s H files} (post : markerSpec.post a o rs)
    (pre : markerSpec.pre a a.caller.args a.caller.mem)
    (inv : StdioInv s (FileHeap.owns H) files .marker a.caller.mem) (id : a.id = s.pty)
    (apart : StackApart a.caller.mem files (ranges a.caller (allSpills a.caller)))
    (nested : ∀ inner, Child a.caller inner → Uflow.Retained inner files ∧
      ∀ v m, Uflow.AfterToread inner v m → ∀ reader, Uflow.Reader inner m reader → a.op.Retained reader files) :
    StdioInv s (FileHeap.owns H) files .eof o.store := by
  obtain ⟨_,_,inner,out,child,returned,store⟩ := post
  obtain ⟨layout,keep⟩ := nested inner child
  have transition : Uflow.Transition s a.op .marker .eof := by
    unfold Marker.op; rw [id]; exact .marker _ _
  rw [store]
  exact returned.preserve (pre.2.2.2 inner child).ready (child.invariant inv apart) transition layout keep

end ProvableZdr.Llama2c.Musl.Stdio.Fgets

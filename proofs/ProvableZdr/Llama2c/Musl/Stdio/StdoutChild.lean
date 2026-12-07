import ProvableZdr.Llama2c.Musl.Stdio.StdoutVM
import ProvableZdr.Llama2c.Musl.Stdio.WriteCall

namespace ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

def lineMode (c : Call) (raw : Ptr) (m : KernelData) :=
  if raw=0 then m else memStore m (word c.args 7+144) (-1 : BitVec 32)

def childStore (c : Call) (raw : Ptr) (m : KernelData) :=
  memStore (lineMode c raw m) (c.rsp-32) (0x40f15a : Ptr)

def frames (s : List (Frame KernelData)) : List (Frame KernelData) :=
  .call "__stdout_write" 6 (some ⟨64,0x40f15a⟩) :: s

structure Child (c : Call) (raw : Ptr) (m : KernelData) (inner : Call) : Prop where
  file : word inner.args 7=word c.args 7
  source : word inner.args 6=word c.args 6
  count : word inner.args 2=word c.args 2
  stack : inner.rsp=c.rsp-32
  abi : CalleeSavedKept c.args inner.args
  memory : inner.mem=childStore c raw m

private theorem branch {c v m raw} (saved : Saved c v) (value : word v 0=raw)
    (mode : Writable code m (word c.args 7+144) 4) (s : List (Frame KernelData)) :
    ∃ w, Saved c w ∧ StepsLe image 3 (block 3 Fn.__stdout_write.b3 v m s)
      (block 5 Fn.__stdout_write.b5 w (lineMode c raw m) s) := by
  have first : ∃ u, (block 3 Fn.__stdout_write.b3 v m s).blockStep image=
      .next (if raw=0 then block 5 Fn.__stdout_write.b5 u m s else block 4 Fn.__stdout_write.b4 u m s) ∧ Saved c u := by
    rw [Thread.blockStep_enter lookup,Fn.__stdout_write.b3_eval]
    change Value.get 64 v[0]=raw at value
    simp only [value,BitVec.and_self,testFlags,Option.getD_some,beq_iff_eq]
    by_cases zero : raw=0 <;> simp only [zero,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.__stdout_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some,beq_self_eq_true]
    all_goals
      refine ⟨?_,?step,?_⟩
      case step => rfl
      exact ⟨saved.file,saved.source,saved.count,saved.stack,saved.abi⟩
  obtain ⟨u,first,ok⟩ := first
  by_cases zero : raw=0
  · rw [ite_eq_left zero] at first
    rw [lineMode,ite_eq_left zero]
    exact ⟨u,ok,StepsLe.blockAt lookup first (by decide : max 1 (Fn.__stdout_write.counts 3).length≤3)⟩
  · rw [ite_eq_right zero] at first
    have second : ∃ w, (block 4 Fn.__stdout_write.b4 u m s).blockStep image=
        .next (block 5 Fn.__stdout_write.b5 w (lineMode c raw m) s) ∧ Saved c w := by
      rw [Thread.blockStep_enter lookup,Fn.__stdout_write.b4_eval]
      have p : Value.get 64 u[8]=word c.args 7 := ok.file
      simp only [p,image_code,mode,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
        Fn.__stdout_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some,lineMode,zero]
      refine ⟨?_,?step,?_⟩
      case step => rfl
      exact ⟨ok.file,ok.source,ok.count,ok.stack,ok.abi⟩
    obtain ⟨w,second,preserved⟩ := second
    exact ⟨w,preserved,(StepsLe.blockAt lookup first (by decide : max 1 (Fn.__stdout_write.counts 3).length≤2)).trans
      (StepsLe.blockAt lookup second (by decide : max 1 (Fn.__stdout_write.counts 4).length≤1))⟩

/-- From the actual ioctl continuation, the two branches enter the ordinary
writer with the original three C arguments and the linked return address. -/
theorem handoff {c v m raw} (saved : Saved c v) (value : word v 0=raw)
    (mode : Writable code m (word c.args 7+144) 4) (spill : Writable code m (c.rsp-32) 8)
    (s : List (Frame KernelData)) :
    ∃ inner t, Child c raw m inner ∧ Thread.enterFn image "__stdio_write" inner.args inner.mem (frames s)=some t ∧
      StepsLe image 7 (block 3 Fn.__stdout_write.b3 v m s) t := by
  obtain ⟨w,live,path⟩ := branch saved value mode s
  have writable : Writable code (lineMode c raw m) (c.rsp-32) 8 := by
    unfold lineMode; split
    · exact spill
    · simpa only [writable_memStore_iff] using spill
  have rsp : Value.get 64 w[4]-8=c.rsp-32 := by change word w 4-8=_; rw [live.stack]; bv_omega
  have call_ : ∃ args, (block 5 Fn.__stdout_write.b5 w (lineMode c raw m) s).blockStep image=
      .ofOption (Thread.enterFn image "__stdio_write" args (childStore c raw m) (frames s)) ∧
      Child c raw m ⟨args,childStore c raw m⟩ := by
    rw [Thread.blockStep_enter lookup,Fn.__stdout_write.b5_eval]
    dsimp only
    rw [rsp,image_code,ite_eq_left writable,Thread.transfer_call_fn]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨live.file,live.source,live.count,rfl,live.abi,rfl⟩
  obtain ⟨args,call_,child⟩ := call_
  have entered : ∃ t, Thread.enterFn image "__stdio_write" args (childStore c raw m) (frames s)=some t := by
    rw [Thread.enterFn_of_func WriteRequest.lookup]; exact ⟨_,rfl⟩
  obtain ⟨t,ent⟩ := entered
  rw [ent] at call_
  exact ⟨_,t,child,ent,path.trans (StepsLe.blockAt lookup call_ (by decide : max 1 (Fn.__stdout_write.counts 5).length≤4))⟩

end ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite


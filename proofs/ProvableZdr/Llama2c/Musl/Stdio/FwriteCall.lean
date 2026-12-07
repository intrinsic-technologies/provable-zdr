import ProvableZdr.Llama2c.Musl.Stdio.FwriteCount
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwrite
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev Out := CFG.Output Value KernelData Reg.count

theorem Child.guard {c inner} (h : Child c inner) (e : Entry c) : inner.ret=linkPC := by
  change memLoad inner.mem inner.rsp 64=_
  rw [h.mem,h.sp]
  exact memLoad_memStore_kernel code (Fgets.pushed c) _ (by decide) (by decide) _ ((Fgets.pushed_frame c).writable (e.room.write 8 (by decide)))

theorem returnStep {c inner o} (h : Child c inner) (e : Entry c) (ret : inner.Returns o) (s : List (Frame KernelData)) :
    Thread.ret image (frames s) o = .next (block 3 Fn.fwrite.b3 o.values o.store s) := by
  have tag := ret.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) (h.guard e))
  unfold frames; rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup]; rfl

/-- Common caller frame needed from each verified branch of __fwritex.
The syscall trace and stream-specific output facts remain in its postcondition. -/
structure Boundary (c inner : Call) (out : Out) : Prop where
  abi : inner.Returns out
  amount : (word out.values 0).toNat≤(total c).toNat
  frame : Fgets.ExitFrame c out.store
  unarmed : NoArmedTimer out.store

def wrap (core : CallsSpec true) : CallsSpec true where
  Ctx := Call × core.Ctx
  size a := core.size a.2
  pre a v m := a.1.Holds v m ∧ Entry a.1 ∧
    ∀ inner, Child a.1 inner → core.pre a.2 inner.args inner.mem ∧ ∀ out log, core.post a.2 out log → Boundary a.1 inner out
  post a o log := a.1.Returns o ∧ ∃ inner mid, Child a.1 inner ∧ core.post a.2 mid log ∧
    word o.values 0=resultItems a.1 (word mid.values 0) ∧ o.store=mid.store
  exit a := core.exit a.2
  faultMap := core.faultMap
  fault K a := core.fault K a.2

/-- Compose any __fwritex case with the public fwrite without losing its
observations. The wrapper adds at most 39 decisions, including the guarded
return and the unsigned division on a short write. -/
theorem wrapBudget {core : CallsSpec true} {limit b} (run : CallsBudgetAt image "__fwritex" core limit b) :
    CallsBudgetAt image "fwrite" (wrap core) limit (b+39) := by
  intro a v m sz hp s
  obtain ⟨⟨rfl,rfl⟩,entry,h⟩ := hp
  obtain ⟨t,inner,enter,child,call⟩ := Fwrite.enter a.1 entry s
  have facts := h inner child
  obtain ⟨u,entered,body⟩ := run a.2 inner.args inner.mem sz facts.1 (frames s)
  obtain ⟨j,cap,steps⟩ := call u entered
  have frame := (Fgets.pushed_frame a.1).trans (KeptBytes.store (Fgets.pushed a.1) (linkSlot a.1) linkPC)
  obtain ⟨back,eq⟩ := frame.eq
  have input : inner.mem={a.1.mem with backing:=back} := child.mem.trans eq
  refine ⟨t,enter,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry inner.mem tid := (show CallsTaskEntry a.1.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image (wrap core) a s tid obs acc) (b+(16+1)) acc u := by
    apply Calls.resumeOrStop (b:=16) (body K L tid nested.current nested.alone α obs acc) (store ▸ nested)
    · intro mid log post _
      have bound := facts.2 mid log post
      obtain ⟨o,path,abi,result,kept⟩ := finish (child.resume bound.abi) bound.frame bound.amount
      refine ⟨_,returnStep child entry bound.abi s,?_⟩
      apply CallReturn.segment path rfl s bound.unarmed (fun loc => loc "fwrite" _ 3 _ lookup rfl)
      intro w done_; exact CallsEnd.of_returnThread done_ ⟨abi,inner,mid,child,post,result,kept⟩ rfl
    · intro w log stopped end_; exact .inl (.inr ⟨stopped,log,end_,rfl⟩)
    · intro w log fault end_; exact .inr ⟨fault,log,end_,rfl⟩
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) steps tail).mono (by omega)

theorem wrapContract {core : CallsSpec true} (run : SatisfiesCalls image "__fwritex" core) :
    SatisfiesCalls image "fwrite" (wrap core) := by
  intro limit; obtain ⟨b,h⟩ := run limit; exact ⟨b+39,wrapBudget h⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwrite

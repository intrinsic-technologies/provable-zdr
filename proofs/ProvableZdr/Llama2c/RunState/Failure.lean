import ProvableZdr.Llama2c.RunState.Diagnostic
import ProvableZdr.Llama2c.Musl.Fn.ExitDrainedLayout
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.RunState.Diagnostic
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state Musl.Stdio
set_option maxRecDepth 16000

abbrev Replies := List (KernelState × Decision)
abbrev shutdown := Exit.History.silentSpec ProvableZdr.Llama2c.ExitReady

def Drained (v : Regs) (m : KernelData) (session : Session) : Prop :=
  Writable Img.image.code m (word v 4-8) 8 ∧ ∀ w, word w 7=1 → word w 4=word v 4-8 → RegistersKeptBut [4,7] v w →
    ∃ x : ExitCtx, x.caller.Holds w (pushed v m 0x4017b9) ∧ x.session=session ∧ ProvableZdr.Llama2c.ExitReady x

def Ready (v : Regs) (m : KernelData) (session : Session) : Prop :=
  Readable m 0x416fc0 8 ∧ Writable Img.image.code m (word v 4-8) 8 ∧ ∀ w, Message v m w →
    ∃ first : Bool, Fwrite.DirectRoom ⟨w,pushed v m 0x4017af⟩ first ∧ ∀ o rs,
      Fwrite.DirectPost ⟨w,pushed v m 0x4017af⟩ first o rs → Drained o.values o.store session

def Reported (v : Regs) (m : KernelData) (rs : Replies) : Prop :=
  ∃ w first o, Message v m w ∧ Fwrite.DirectPost ⟨w,pushed v m 0x4017af⟩ first o rs

abbrev ExitOneAt (session : Session) (tid : Tid) (u : Thread KernelData) : Prop :=
  ExitThread Img.image tid (fun k status => status=1 ∧ written session k≤Spec.Llama2c.outMax) u

private theorem taskPush {v m tid} (t : CallsTaskEntry m tid) (pc : BitVec 64) :
    CallsTaskEntry (pushed v m pc) tid := by
  obtain ⟨_,eq⟩ := memStore_kernel_eq m (word v 4-8) pc
  unfold pushed; rw [eq]; exact t.of_tasks rfl rfl

noncomputable def exitCost := 2+callsBudget Img.image "exit" shutdown 0

private theorem stop {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (v : Regs) (m : KernelData) (s : Frames)
    (session : Session) (ready : Drained v m session) (cur : CallsTaskEntry m tid) :
    CallsSegment L tid obs (fun a u => a=acc ∧ ExitOneAt session tid u) exitCost acc (block 23 (b23 π) v m s) := by
  obtain ⟨wr,drained⟩ := ready
  obtain ⟨w,call,one,sp,kept⟩ := exitOne v m s wr
  obtain ⟨x,⟨args,mem⟩,sess,ok⟩ := drained w one sp kept
  have status : x.status=1 := by unfold ExitCtx.status; rw [←args,one]; rfl
  obtain ⟨u,found,run⟩ := Calls.budget Exit.History.silentContract 0 x w _ (Nat.le_refl _) ⟨⟨args,mem⟩,ok⟩ (frames 24 0x4017b9 s)
  rw [found] at call
  have path : StepsN Img.image 2 (block 23 (b23 π) v m s) u := StepsN.of_blockStep (F:=ir π) lookup call
  have task := taskPush (v:=v) cur 0x4017b9
  apply CallsInvariant.steps (fun loc => loc "malloc_run_state" _ 23 _ lookup rfl) path
  apply Calls.mapEnd (run K L tid task.current task.alone α obs acc)
  rintro a t ((⟨_,_,_,_,_,_,_,no,_⟩|⟨_,rs,⟨ex,nil⟩,eq⟩)|⟨_,_,no,_⟩)
  · exact no.elim
  · subst rs
    refine ⟨by simpa [callsObserved] using eq,?_⟩
    unfold ProvableZdr.Llama2c.exitSpec at ex
    simpa only [ExitOneAt,sess,status] using ex
  · exact no.elim

/-- The checked-failure path emits exactly fwrite's reply list and exits one,
    regardless of its returned item count. -/
theorem game {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (v : Regs) (m : KernelData) (s : Frames)
    (session : Session) (ready : Ready v m session) (cur : CallsTaskEntry m tid) :
    CallsSegment L tid obs (fun a u => ∃ rs, Reported v m rs ∧ a=acc++callsObserved obs rs ∧ ExitOneAt session tid u)
      (5+(189+(exitCost+1))) acc (block 22 (b22 π) v m s) := by
  obtain ⟨rd,wr,admits⟩ := ready
  obtain ⟨w,call,args⟩ := fwrite v m s rd wr
  obtain ⟨first,hpre,drained⟩ := admits w args
  let c : Call := ⟨w,pushed v m 0x4017af⟩
  have pre : Fwrite.directSpec.pre (c,first) w c.mem := ⟨⟨rfl,rfl⟩,hpre⟩
  obtain ⟨u,found,run⟩ := Fwrite.directBudget 0 (c,first) w c.mem (Nat.le_refl _) pre (frames 23 0x4017af s)
  rw [found] at call
  have path : StepsN Img.image 5 (block 22 (b22 π) v m s) u := StepsN.of_blockStep (F:=ir π) lookup call
  have task := taskPush (v:=v) cur 0x4017af
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr found)
  have pc : c.ret=0x4017af := by
    change memLoad _ (word w 4) 64=_
    rw [args.sp]; exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wr
  apply CallsInvariant.steps (fun loc => loc "malloc_run_state" _ 22 _ lookup rfl) path
  apply Calls.resumeOrStop (run K L tid task.current task.alone α obs acc) (store ▸ task)
  · intro o rs post now
    have tag := post.1.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) pc)
    have ret : Thread.ret Img.image (frames 23 0x4017af s) o=.next (block 23 (b23 π) o.values o.store s) := by
      rw [frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]; rfl
    exact ⟨_,ret,Calls.mapEnd (stop obs (acc++callsObserved obs rs) _ _ s session (drained o rs post) now)
      (fun _ _ h => ⟨rs,⟨w,first,o,args,post⟩,h⟩)⟩
  · intro _ _ _ h; exact h.elim
  · intro _ _ _ h; exact h.elim

end ProvableZdr.Llama2c.RunState.Diagnostic

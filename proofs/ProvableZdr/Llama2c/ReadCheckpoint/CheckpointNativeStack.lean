import ProvableZdr.Mallocng.ScratchDepth.Interior.CompletePrefix
import ProvableZdr.Mallocng.ScratchDepth.Interior.SettledReply
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng.ScratchDepth.Interior

/-- A signal frame at least as large as the invoking stack cannot belong to it.
    A nested handler records its entire interrupted stack in the new frame. -/
def Marked (floor : Nat) (stack : List (Frame KernelData)) : Prop :=
  ∃ r, Frame.signal r ∈ stack ∧ floor ≤ sizeOf (Frame.signal r)

theorem markedSize {floor stack} (h : Marked floor stack) : floor < sizeOf stack := by
  obtain ⟨_,mem,bound⟩ := h
  exact Nat.lt_of_le_of_lt bound (List.sizeOf_lt_of_mem mem)

theorem handlerMarked {floor f site cont} {stack : List (Frame KernelData)} (h : floor ≤ sizeOf stack) :
    Marked floor [.restorer,.signal (.block f site cont stack)] := by
  refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
  exact Nat.le_trans h (by simp_wf; omega)

private theorem signalTransfer {floor img f b stack tr u} (marked : Marked floor stack)
    (go : Thread.transfer img f b stack tr=.next u) : Marked floor u.stack := by
  obtain ⟨r,mem,bound⟩ := marked
  refine ⟨r,?_,bound⟩
  match tr, go with
  | .jump ⟨.local _,_,_⟩, h => exact Thread.enter_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ mem
  | .jump ⟨.fn _,_,_⟩, h => exact Thread.enterFn_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ mem
  | .jump ⟨.dyn,_,_⟩, h => exact Thread.enterAt_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ mem
  | .jump ⟨.sys,_,_⟩, h | .jump ⟨.trap,_,_⟩, h => exact nomatch h
  | .jump ⟨.sigreturn,_,_⟩, h => rw [Thread.transfer_jump_sigreturn] at h; split at h <;> cases h
  | .call ⟨label,_,_⟩ ⟨dest,_,_,_⟩, h =>
    cases dest with
    | «local» _ =>
      cases label with
      | «local» _ => exact Thread.enter_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ List.mem_cons_of_mem _ mem
      | fn _ => exact Thread.enterFn_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ List.mem_cons_of_mem _ mem
      | dyn => exact Thread.enterAt_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ List.mem_cons_of_mem _ mem
      | _ => cases h
    | _ => cases label <;> cases h
  | .returned o, h =>
    rw [Thread.transfer_returned] at h
    match stack, h with
    | [], h | .signal _ :: _, h => exact nomatch h
    | .call _ _ _ :: _, h =>
      rw [Thread.ret_call] at h; split at h
      · rw [Thread.enter_stack_eq (Thread.Outcome.ofOption_eq_next.mp h)]
        exact (List.mem_cons.mp mem).resolve_left (by intro eq; cases eq)
      · cases h
    | .restorer :: _, h =>
      rw [Thread.ret_restorer] at h; split at h
      · rw [Thread.enterAt_stack_eq (Thread.Outcome.ofOption_eq_next.mp h)]
        exact (List.mem_cons.mp mem).resolve_left (by intro eq; cases eq)
      · cases h
  | .stuck, h => exact nomatch h

private theorem signalStep {floor} {img : Image KernelData} {t u : Thread KernelData} (marked : Marked floor t.stack) (go : t.step img=.next u) : Marked floor u.stack := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index+1<(F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go <;> cases go
    exact marked
  · rw [Thread.step_last found inner] at go
    exact signalTransfer marked go

/-- A running block reply selects its continuation or its retry block, or
    starts a handler with a signal frame. All three use the captured registers. -/
theorem replyLanding {img : Image KernelData} {K : Knows} {x z : State img}
    {tid f site cont stack regs a u}
    (call : PendingCall x tid f site cont stack regs)
    (go : (linuxUserVM img K).step x (.reply a)=.next z []) (run : Running z tid u) :
    (∃ b, (b=cont ∨ b=site) ∧
      Thread.enter img f b (argsOf (Machine.ThreadContext.capture z.machine)) z.machine.external stack=some u) ∨ u.stack = [.restorer,.signal (.block f site cont stack)] := by
  have after := (step_next go).2
  change settle img K x.machine.external z.machine (born x z.machine)=some z.positions at after
  have chosen := (settle_some after).1 tid
  obtain ⟨task,found,user⟩ := run.user
  simp only [born,call.position,settleTask,found,user,userContext?,run.current,ite_true,run.position] at chosen
  split at chosen <;> try contradiction
  simp only [Position.resume,Resume.settle] at chosen
  split at chosen
  · left; refine ⟨cont,.inl rfl,?_⟩; simpa using chosen
  split at chosen
  · left; refine ⟨site,.inr rfl,?_⟩; simpa using chosen
  · right
    cases result : Resume.handler img z.machine.external (Machine.ThreadContext.capture z.machine) (.block f site cont stack) with
    | none => rw [result] at chosen; contradiction
    | some th =>
      rw [result] at chosen; cases chosen
      exact Thread.enterAt_stack_eq result

/-- An ordinary native game cannot remove a signal marker. Further handler
    deliveries store the marked stack inside an even larger signal frame. -/
theorem suffixClean {floor} {img : Image KernelData} {G : Image.Instrs engineMachine img} {α : Type}
    {tid obs keep} {Q : List α → Thread KernelData → Prop} {n acc t x}
    (walk : CallSteps G.lifting tid obs keep Q n acc t) (ag : Agrees G.lifting x)
    (running : Running x tid t) (only : OnlyTask x.machine tid)
    (end_ : ∀ {log last}, Q log last → ¬ Marked floor last.stack) : ¬ Marked floor t.stack := by
  induction walk generalizing x with
  | stop h => exact end_ h
  | step next more ih =>
    obtain ⟨y,go,run',a⟩ := G.run_step next ag running {}
    have store := thread_step_store next
    rw [(running_relation ag running).store,(running_relation a run').store] at store
    have one : OnlyTask y.machine tid := fun i k h => only i k (by rw [store] at h; exact h)
    exact fun mark => ih a run' one (signalStep mark next)
  | @call n acc th args m f F site cont stack P stable next syscall ready reply more ih =>
    obtain ⟨y,go,ag',phase,regs,pending,num,live⟩ := ag.run_call G running next syscall {}
    have store := (running_relation ag running).store
    have atCall : CallAt G.lifting tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag',pending,num,live,TaskAlone.phaseChanged only phase,store ▸ ready,phase⟩
    have replies := reply _ _ _ atCall
    obtain ⟨a,z,ok⟩ := replies.some
    rcases replies.every a with rejected|⟨z',u,step,active,solo,_⟩
    · rw [ok] at rejected; contradiction
    cases ok.symm.trans step
    have clean := ih _ _ _ _ _ _ atCall ok active (ag'.of_step G.runRule ok) active solo
    have sameStack : stack = th.stack := by
      rcases Thread.step_kernel next with ⟨_,eqn⟩|⟨_,eqn,_⟩ <;> cases eqn
      rfl
    rcases replyLanding pending ok active with ⟨b,_,en⟩|mark
    · have frames := Thread.enter_stack_eq en
      rw [frames,sameStack] at clean
      exact clean
    · rw [mark,sameStack] at clean
      exact fun marked => clean (handlerMarked (Nat.le_of_lt (markedSize marked)))

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative

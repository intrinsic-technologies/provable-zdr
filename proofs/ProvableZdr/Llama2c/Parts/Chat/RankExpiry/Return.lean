import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

namespace RankExpiry

open Mallocng.ScratchDepth.Interior Parts.Chat

theorem callSteps_acc_holds {tid : Tid}
    {Q : List (KernelState × Decision) → Thread KernelData → Prop}
    {H : List (KernelState × Decision) → Prop}
    (hPrefix : ∀ a b, H (a ++ b) → H a)
    (hEnd : ∀ acc u, Q acc u → H acc)
    {n acc u x}
    (cs : CallSteps Img.instrs.lifting tid ReplyHistory ExpiryKeeps Q n acc u)
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (only : OnlyTask x.machine tid) :
    H acc := by
  induction cs generalizing x with
  | stop h => exact hEnd _ _ h
  | step next tail ih =>
    obtain ⟨y, go, run', ag'⟩ := Img.instrs.run_step next ag run {}
    have store := thread_step_store next
    rw [(running_relation ag run).store, (running_relation ag' run').store] at store
    have one : OnlyTask y.machine tid := fun i k h => only i k (by rw [store] at h; exact h)
    exact ih ag' run' one
  | @call m acc th args k f F site cont stack P keep next syscall ready reply tail ih =>
    obtain ⟨y, go, ag', phase, regs, pending, num, live⟩ := ag.run_call Img.instrs run next syscall {}
    have store := (running_relation ag run).store
    have atCall : CallAt Img.instrs.lifting tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag', pending, num, live, TaskAlone.phaseChanged only phase, store ▸ ready, phase⟩
    have replies := reply _ _ _ atCall
    obtain ⟨a, z, ok⟩ := replies.some
    rcases replies.every a with rejected | ⟨z', u', step, active, solo, _⟩
    · rw [ok] at rejected; contradiction
    cases ok.symm.trans step
    have hAfter := ih _ _ _ a z u' atCall ok active (ag'.of_step Img.instrs.runRule ok) active solo
    exact hPrefix acc (ReplyHistory y.machine (.reply a)) hAfter

theorem callsObserved_replyHistory (rs : List (KernelState × Decision)) :
    callsObserved ReplyHistory rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simpa only [callsObserved, List.flatMap_cons, ReplyHistory, List.singleton_append] using
      congrArg (List.cons r) ih

/-- Every endpoint of `Public.spec` under `chatActivationAt` logs only `replyRule` replies. -/
theorem chatEnd_replyRule {l ds H} {costs : ChatCosts}
    (acc : List (KernelState × Decision)) (u : Thread KernelData)
    (hEnd : CallsEnd (K := Img.instrs.knows) Img.image (Public.spec (costs.toPublic l))
      (chatActivationAt l ds H) mainCaller l.tid ReplyHistory [] acc u) :
    ∀ r ∈ acc, replyRule r := by
  rcases hEnd with (⟨_, _, rs, _, _, _, _, post, obs⟩ | ⟨_, _, hExit, _⟩) | ⟨_, rs, hFault, obs⟩
  · have hacc : acc = rs := by simpa only [List.nil_append, callsObserved_replyHistory] using obs
    rw [hacc]; exact post.history
  · exact hExit.elim
  · have hacc : acc = rs := by simpa only [List.nil_append, callsObserved_replyHistory] using obs
    rw [hacc]; exact hFault.2.2.2


theorem historyOfRank {l ds H n acc u x}
    (suffix : CallSteps Img.instrs.lifting l.tid ReplyHistory ExpiryKeeps
      (CallsEnd (K := Img.instrs.knows) Img.image (Public.spec ((chatCosts l).toPublic l))
        (chatActivationAt l ds H) mainCaller l.tid ReplyHistory []) n acc u)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u) (alone : OnlyTask x.machine l.tid) :
    Public.history.holds acc :=
  callSteps_acc_holds (H := fun rs => ∀ r ∈ rs, replyRule r)
    (fun _ _ valid r mem => valid r (List.mem_append_left _ mem))
    (chatEnd_replyRule (costs := chatCosts l)) suffix ag run alone

/-- The free trace can be restricted to the empty suffix. The whole
    physical accumulator satisfies the public per-reply rule. -/
private theorem relog {a out rs acc} (post : Public.Normal a out rs)
    (hist : Public.history.holds acc) : Public.Normal a out acc := by
  refine { post with history := hist, mainFrame := ?_ }
  obtain ⟨c,J,t,_,_,J',tables,sorted,_,owned,arg,_,hp,allocs,kept,frame,before⟩ := post.mainFrame
  exact ⟨c,J,t,acc,[],J',tables,sorted,by simp,owned,arg,⟨by simp,by simp⟩,
    hp,allocs,kept,frame,before⟩

abbrev EndAt (l : Launch) (ds : List Decision) (H : HeapState) :=
  CallsEnd (K := Img.instrs.knows) Img.image (Public.spec ((chatCosts l).toPublic l))
    (chatActivationAt l ds H) mainCaller l.tid ReplyHistory []

theorem atReturn {l ds H p x u out acc}
    (cut : CutState l .chat ds H) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (point : ∀ {q z}, ChatWalkReach l ds q z → ChatReachedPoint l ds H q z)
    (reach : ChatWalkReach l ds p x) (before : ¬ RowStop l .chat (atPrefix l ds) x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (ret : ReturnThread Img.image mainCaller out u)
    (tag : out.tag = some ⟨64,Llama2c.Main.LegPlans.Site.chat.pc⟩)
    (hist : Public.history.holds acc) : EndAt l ds H acc u := by
  have pop := Llama2c.Main.LegPlans.Site.chat.ret (outer := []) tag
  obtain ⟨_,go,back,_⟩ := Img.instrs.run_step (ret.step.trans pop) ag run {}
  obtain ⟨o,rs,other,post⟩ := (point (reach.step before go trivial)).normal ⟨out,back⟩
  have eq := other.thread_eq back
  have vals : o.values = out.values := Vector.toArray_inj.mp
    (congrArg (fun th : Thread KernelData => th.cursor.scope.toArray) eq)
  have mem : o.store = out.store := congrArg (fun th : Thread KernelData => th.cursor.store) eq
  have tags : o.tag = out.tag := post.returned.1.trans
    ((congrArg (fun pc : BitVec 64 => some (⟨64,pc⟩ : Value)) (chatEntryReturnWord cut here)).trans tag.symm)
  have same : o = out := by cases o; cases out; congr
  subst o
  obtain ⟨F,fn,last,stk,fin⟩ := ret
  exact .inl (.inl ⟨F,out,acc,fn,last,stk,fin,relog post hist, by simp [callsObserved_replyHistory]⟩)

end RankExpiry
end ProvableZdr.Llama2c.Parts.Chat

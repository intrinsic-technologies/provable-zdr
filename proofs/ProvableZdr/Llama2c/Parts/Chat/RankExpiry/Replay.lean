import ProvableZdr.Llama2c.Parts.Chat.RankExpiry.Closure
import ProvableZdr.Llama2c.Parts.Chat.RankExpiry.Return
import ProvableZdr.Llama2c.Parts.Chat.WalkReply
import ProvableZdr.Mallocng.ScratchDepth.Interior.CallTransport
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TimerStep

namespace ProvableZdr.Llama2c.Parts.Chat.RankExpiry

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat
open ScratchDepth.Interior Certificates.ChatCode.RegisteredExt

private abbrev shifted (u : Thread KernelData) (f : OpenFileId) (st : Timerfd.State)
    (dl : Deadline) (tm : TimeState) :=
  u.withStore (expiredKernel u.cursor.store f st dl tm)

private theorem shiftedRet {out t stack} (ret : ReturnThread Img.image stack out t)
    (loc : ExpiryLocal Img.code t.cursor.body) (f st dl tm) :
    ReturnThread Img.image stack {out with store := expiredKernel out.store f st dl tm}
      (shifted t f st dl tm) := by
  obtain ⟨F,fn,last,frames,fin⟩ := ret
  exact ⟨F,fn,last,frames,returned_expired loc fin f st dl tm⟩

private theorem guard {o : Llama2c.Main.LegPlans.Out} {v} (pop : Thread.ret Img.image mainCaller o = .next v) :
    o.tag = some ⟨64,Llama2c.Main.LegPlans.Site.chat.pc⟩ := by
  unfold mainCaller at pop
  rw [Thread.ret_call] at pop
  split at pop
  · rename_i accepts
    cases h : o.tag with
    | none => simp [Frame.accepts,h] at accepts
    | some val =>
      simp [Frame.accepts,h] at accepts
      exact congrArg some accepts.symm
  · contradiction

/-- Follow both pure executions until the first outer return, a fault, or a
    syscall. At a syscall the original universal reply continuation applies. -/
theorem replayRank {l ds H}
    (cut : CutState l .chat ds H) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (fault : FaultExpiry l)
    (point : ∀ {p x}, ChatWalkReach l ds p x → ChatReachedPoint l ds H p x)
    {n acc u} (cs : CallSteps Img.instrs.lifting l.tid ReplyHistory ExpiryKeeps (EndAt l ds H) n acc u)
    {file : OpenFileId} {opened : OpenFile} {st : Timerfd.State} {dl : Deadline} (tm : TimeState) (target : opened.target = .timerfd st) (armed : st.timer = .armed dl)
    {p x y} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (agY : Agrees Img.instrs.lifting y) (runY : Running y l.tid (shifted u file st dl tm))
    (reach : ChatWalkReach l ds p y) (member : chatAllocMember u.fn)
    (low : LaunchState.LowPages (Memory.space u.cursor.store))
    (found : u.cursor.store.openFiles.openFiles.get? file = some opened)
    (hist : Public.history.holds acc) :
    CallSteps Img.instrs.lifting l.tid ReplyHistory ExpiryKeeps (EndAt l ds H) n acc (shifted u file st dl tm) := by
  induction cs generalizing p x y with
  | @stop n acc u endpoint =>
    have before := WalkReply.runningOutside (ds := ds) agY runY member
    obtain ⟨frames,_,_,pure⟩ := (point reach).replay before runY
    have loc : ExpiryLocal Img.code u.cursor.body := pure (v := (shifted u file st dl tm).withStack frames) (StepsLe.refl _ _)
    apply CallSteps.stop
    rcases endpoint with (⟨F,o,rs,fn,last,stk,fin,post,_⟩ | ⟨_,_,impossible,_⟩) | ⟨_,rs,endFault,obs⟩
    · have ret : ReturnThread Img.image mainCaller o u := ⟨F,fn,last,stk,fin⟩
      have tag := post.returned.1.trans
        (congrArg (fun pc : BitVec 64 => some (⟨64,pc⟩ : Value)) (chatEntryReturnWord cut here))
      exact atReturn cut here point reach before agY runY (shiftedRet ret loc file st dl tm) tag hist
    · exact impossible.elim
    · have cur := (running_relation ag run).store
      have moved := fault loc (cur ▸ run.current) low endFault file st dl tm
      exact .inr ⟨.of_current moved.2.1,rs,moved,obs⟩
  | @call n acc u args k f F site cont stack ready keeps step syscall admitted every resume _ =>
    exact .call ready keeps (syscall_store (running_relation ag run).boundary step syscall _)
      syscall (keeps _ _ _ _ _ _ found target armed admitted) every resume
  | @step n acc u v step tail ih =>
    have before := WalkReply.runningOutside (ds := ds) agY runY member
    obtain ⟨frames,_,stack,pure⟩ := (point reach).replay before runY
    have loc : ExpiryLocal Img.code u.cursor.body := pure (v := (shifted u file st dl tm).withStack frames) (StepsLe.refl _ _)
    obtain ⟨x',_,next,ag'⟩ := Img.instrs.run_step step ag run {}
    have shiftedStep := Llama2c.Main.BuildTokenizerSampler.stepExpiredOfLocal loc step file st dl tm
    obtain ⟨y',go,nextY,agY'⟩ := Img.instrs.run_step shiftedStep agY runY {}
    by_cases outer : ∃ o, ReturnThread Img.image mainCaller o u
    · obtain ⟨o,ret⟩ := outer
      exact .stop (atReturn cut here point reach before agY runY (shiftedRet ret loc file st dl tm)
        (guard (o := o) (ret.step.symm.trans step)) hist)
    · have nextMember : chatAllocMember v.fn := by
        by_cases returns : ∃ o, ReturnThread Img.image u.stack o u
        · obtain ⟨o,ret⟩ := returns
          obtain ⟨fs,hfs,valid⟩ := stack
          change u.stack = fs ++ mainCaller at hfs
          cases fs with
          | nil => exact (outer ⟨o,by simpa only [hfs,List.nil_append] using ret⟩).elim
          | cons fr rest =>
            obtain ⟨g,b,pc,rfl,mem,_⟩ := valid fr List.mem_cons_self
            have pop := ret.step.symm.trans step
            rw [hfs,List.cons_append,Thread.ret_call] at pop
            split at pop
            · obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp pop)
              exact mem
            · contradiction
        · exact closureNext (running_relation ag run).boundary (running_relation ag' next).boundary member
            (fun o h => returns ⟨o,h⟩) step
      have store := thread_step_store step
      exact .step shiftedStep (ih ag' next agY' nextY (reach.step before go trivial) nextMember
        (by rw [store]; exact low) (by rw [store]; exact found) hist)

end ProvableZdr.Llama2c.Parts.Chat.RankExpiry

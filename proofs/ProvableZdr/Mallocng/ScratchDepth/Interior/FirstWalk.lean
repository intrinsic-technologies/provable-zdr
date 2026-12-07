import ProvableZdr.Mallocng.ScratchDepth.Interior.FirstDecision

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Img

private def logStep (l : Launch) (a : List Decision × List (KernelState × Decision)) (d : Decision) :=
  (a.1 ++ [d], replyAfter a.2 (atPrefix l a.1) d)

private theorem foldLog {l entry now acc} (h : NativeReplies l entry now acc) :
    (now.drop entry.length).foldl (logStep l) (entry,[]) = (now,acc) := by
  induction h with
  | start => simp
  | step h d ih =>
    rw [List.drop_append_of_le_length h.prefix.length_le,List.foldl_append,ih]
    rfl

theorem replies_unique {l entry now a b} (ha : NativeReplies l entry now a) (hb : NativeReplies l entry now b) : a = b :=
  congrArg Prod.snd ((foldLog ha).symm.trans (foldLog hb))

/-- Return facts for this invocation's physical thread and exact reply list. -/
def FirstRetPost (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (S : CallsSpec false) (c : S.Ctx) : Prop :=
  ∀ {now x acc u o}, AllocatorInterior l instrs entry start stack now x → NativeReplies l entry now acc →
    Running x l.tid u → ReturnThread image stack o u → S.post c o acc

theorem firstRet_of_walk {l entry start stack f} {S : CallsSpec false} {c : S.Ctx} {args t}
    (contract : SatisfiesCalls image f S) (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (walk : Walked l entry start stack)
    {selected rule} (trace : ∀ o rs, S.post c o rs → HeapTrace selected rule rs)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c {o with store := k} rs)) :
    FirstRetPost l entry start stack S c := by
  let i : Invocation := ⟨S,c,l.tid,[],rsp start.machine,selected,rule,trace,noExit⟩
  have bare : Thread.enterFn image f args start.machine.external [] = some (t.withStack []) := by
    rw [Thread.enterFn_stack (stack := stack) [],enter]; rfl
  obtain ⟨n,native⟩ := contract.callSteps pre bare
  have tail : i.Suffix n [] (t.withStack []) := native instrs.knows instrs.lifting l.tid run.current only _ recordReply []
  have init : FirstCursor i stack [] start := .user (by simpa [under,←Thread.enterFn_stack_eq enter,i] using run) (.start _) tail
  have full := walk
  obtain ⟨j,tid,_,_,states⟩ := walk
  have collect {now x} (inside : AllocatorInterior l instrs entry start stack now x) :
      ∃ a, NativeReplies l entry now a ∧ FirstCursor i stack a x := by
    induction inside with
    | entryState _ _ => exact ⟨[],.start,init⟩
    | @step p x y d prior before go ih =>
      obtain ⟨a,record,cursor⟩ := ih
      have next := cursor.step (j := j) rfl tid (states prior).1
        (fun u ru => full.runningLocal prior ru)
        (fun input u o eqn ru ret => before ⟨input,u,o,eqn,ru,ret⟩) go
      refine ⟨_,record.step d,?_⟩
      rw [prior.physical.2]
      exact next
  intro now x acc u o inside log runs ret
  obtain ⟨a,rec_,cursor⟩ := collect inside
  obtain rfl := replies_unique rec_ log
  exact cursor.atRet (states inside).1.environment.1 runs ret (full.runningLocal inside runs) stable

end ProvableZdr.Mallocng.ScratchDepth.Interior

import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.ChatLoop.TokenSite

namespace ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

theorem chatNonpublic {l q u} (rel : ThreadRel Img.instrs 0 u (atPrefix l q))
    (fn : u.fn = "chat") : ¬ publicAt l q := by
  obtain ⟨_,hi⟩ := chatThreadPC rel fn
  rintro ⟨pc,n,atPC,request⟩
  rw [atPC.rip] at hi
  have ne (v : BitVec 64) (above : 0x405ba0 ≤ v.toNat) : pc ≠ v := by
    rintro rfl
    omega
  rw [publicRequest,ite_eq_right (ne 0x40639d (by decide)),ite_eq_right (ne 0x406040 (by decide)),
    ite_eq_right (ne 0x406127 (by decide))] at request
  contradiction

theorem userRequests {l x u} (run : Running x l.tid u) : ChatRequests l x := by
  have noSyscall {e} (pending : ∃ task, x.machine.external.task? l.tid = some task ∧ task.phase = .syscall e) : False := by
    obtain ⟨a,found,user⟩ := run.user
    obtain ⟨b,stored,sys⟩ := pending
    cases Option.some.inj (found.symm.trans stored)
    rw [user] at sys
    contradiction
  exact ⟨fun _ h => (noSyscall h.2.1).elim,fun _ _ _ h => (noSyscall h).elim⟩

theorem ordinaryPoint {l ds H p x u} (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid u) (atX : atPrefix l (ds ++ p) = x.machine)
    (fn : u.fn = "chat") (closed : RowReceiptLog l ds (ds ++ p) [])
    {before rest J fixed visits} (split : p = before ++ rest)
    (paid : ChatPaid l ds (ds ++ before) J fixed visits) (gap : NoReturn l (ds ++ before) rest)
    (cap : paidPageCap fixed visits ≤ chatPageCap 512)
    (decode : ChatDecode l x) (writes : ChatWrites l x) (stack : u.stack = mainCaller) (locality : ChatPureLocal) :
    ChatReachedPoint l ds H p x := by
  have rel : ThreadRel Img.instrs 0 u (atPrefix l (ds ++ p)) := atX ▸ running_relation ag run
  have replay := ChatReplay.ofLabels (ds := ds) locality ag (by
    intro _ v other
    cases other.thread_eq run
    exact ⟨fn ▸ Or.inl (by decide),fn ▸ True.intro,[],stack,by simp [ChatFrames]⟩)
  have away (out) (r : Running x l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])) : False := by
    have h := congrArg Thread.fn (run.thread_eq r)
    rw [fn] at h
    exact (by decide : "chat" ≠ "main") h
  refine ⟨?_,fun ⟨out,r⟩ => (away out r).elim⟩
  refine ⟨⟨⟨[],⟨by simp,by simp,fun _ => closed⟩,by simp⟩,
    ⟨before,rest,J,fixed,visits,split,paid.selected,gap⟩,?_,siteFactsOfChatThread rel fn,?_⟩,
    userRequests run,decode,writes,replay,.inl ⟨chatNonpublic rel fn,closed⟩⟩
  · intro K ns k hist
    rw [split, ←List.append_assoc] at hist
    exact Nat.le_trans (paid.pages K ns k (receiptsBeforeGap hist gap)) cap
  · intro out other
    exact (away out other).elim

end ProvableZdr.Llama2c.Parts.Chat.PrologueSlice

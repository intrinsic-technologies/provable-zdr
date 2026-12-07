import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseLoads
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadWords
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ReaderWords

/-! # Before the creating open, no record-loop close can free a live slot -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open X86Proofs CallSetup Census Sub.Kept Sub.Pid1OpenSites Sub.MTruncate

private def armCloses : List WordClose :=
  [.requestLoop,.weightsFile,.inputWrite,.inputRead,.outputWrite,.markerWrite,.overflowLoop]

private theorem arm_close_caller {h ctx} (pc : ctx.RIP.toNat = 0x400232)
    (live : ∃ p ∈ armPath.live ++ armPath.anchors, onSpan h ctx p) :
    ∃ c ∈ armCloses, [c.caller] <+: callSites h := by
  obtain ⟨p,mem,lo,hi,chain⟩ := live
  have cover : (armPath.live ++ armPath.anchors).all (fun p =>
      !(p.has 0x400232) || armCloses.any (fun c => decide (p.chain = [c.caller]))) = true := by decide +kernel
  have has : p.has 0x400232 = true := by simpa [Span.has,← pc] using And.intro lo hi
  have listed := List.all_eq_true.mp cover _ mem
  simp only [has,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at listed
  obtain ⟨c,known,eq⟩ := listed
  exact ⟨c,known,eq ▸ chain⟩

private theorem arm_load_live {g} {t : KernelState} {c : WordClose} (mem : c ∈ armCloses) (pc : t.RIP.toNat = c.load) :
    ∃ p ∈ armPath.live, onSpan g (ThreadContext.capture t) p := by
  have all : armCloses.all (fun c => armPath.live.any (fun p => p.has c.load && p.chain.isEmpty)) = true := by decide +kernel
  have known := List.all_eq_true.mp all _ mem
  simp only [List.any_eq_true,Bool.and_eq_true,Span.has,decide_eq_true_eq,List.isEmpty_iff] at known
  obtain ⟨p,member,⟨lo,hi⟩,nil⟩ := known
  exact ⟨p,member,pc ▸ lo,pc ▸ hi,nil ▸ List.nil_prefix⟩

private theorem sentinel_load {s a} (on : Control.selected s) (addr : WordClose.SlotAddress a)
    (sent : ∀ b, sessionFdByte b → Control.gateByte s b = some 255) :
    memLoad s.external a 32 = 0xffffffff := by
  have bytes : ∀ j < 4, sessionFdByte (a.toNat+j) := by
    rcases addr with rfl | ⟨k,small,eq⟩
    · intro j hj; right; change 0x5510dc ≤ 0x5510dc+j ∧ 0x5510dc+j < 0x5510e0; omega
    · intro j hj; left; rw [eq]; omega
  refine WordAt.load32 (fd := 0xffffffff) on ?_ (by decide) ?_
  · rcases bytes 0 (by decide) with h | h <;> omega
  · intro j lt
    have small : j < 4 := by simpa only [leBytes_length] using lt
    have byte := sent _ (bytes j small)
    change Control.gateByte s _ = _
    rw [byte]
    have cases4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases4 with rfl | rfl | rfl | rfl <;> rfl

/-- All seven close callers on the serving path obtain their low 32 bits from a
session word. During LOAD that word is still the initialization sentinel. -/
theorem load_close_sentinel_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (fam : Receive.Fam (monAt installed h).session.phase)
    (onPath : StaysOn (armPath.live ++ armPath.anchors) h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 3) :
    (Engine.syscallArguments call.entry.context).arg1.setWidth 32 = 0xffffffff := by
  let ctx := Pid1Prov.savedIssueContext call.entry
  have found := Option.get_mem call.present
  have phase := Cleanup.phase_of_pending call
  have covered := (complete_row src.machine found (.inl phase) 0).1
  rw [nr] at covered
  have classified : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232 := by decide +kernel
  have ip : ctx.RIP.toNat = 0x400232 := classified _ covered rfl
  have here : Here s ctx := .inr ⟨call.task,call.entry,found,.inl phase,rfl⟩
  obtain ⟨c,member,chain⟩ := arm_close_caller ip (onPath ctx here (by rw [ip]; decide +kernel))
  obtain ⟨pre,e,tail,v,a,cut,prior,old,on,pc,addr,reg,_⟩ := WordClose.at_issue c inv src here ip chain
  have act := activated_on_arm prior old (here_capture on) (arm_load_live member pc)
  have unwiped := before_wipe prior old on (by rw [pc]; cases c <;> decide)
  have prevFam := (ModelOpen.creating_prefix pre (e :: tail) (cut ▸ fam)).1
  have word := sentinel_load on addr (load_fd_sentinels_of_agreement agree bss prior old act unwiped prevFam)
  change (ctx.get .rdi).setWidth 32 = _
  rw [reg,word]
  rfl

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

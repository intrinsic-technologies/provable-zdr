import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Invocation
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Retimed
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Block

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Llama2c.BuildTokenizer Cleanup

private abbrev caller := LegPlans.Site.freeTokenizer.frames []

noncomputable abbrev plan (l : Launch) (row : List Decision) (I : HeapState) (t : Tables) (sorted : BitVec 64) :=
  Machine.freePlan l (callAt (atPrefix l row)) I t sorted

def freeCost (l : Launch) (n : Nat) := n+1+armedCount l.initial.external

/-- Release one vocabulary piece, the vocabulary vector, or the scores
vector. The resume block refers to the very heap and ordinal paid by this RET. -/
theorem inner {l row p x I t sorted H n b i v m} (a : BuildTokenizer.Free.Site)
    (cut : CutState l .freeTokenizer row I) (ready : Free.Ready (plan l row I t sorted))
    (limit : CallsBudgetAt Img.image "free" (freeSpec replyRule) 0 n)
    (atIndex : a.atIndex i) (regs : Free.RegsAt (plan l row I t sorted) v)
    (data_ : Free.State (plan l row I t sorted) i m H) (idx : a=.piece → word v 3=BitVec.ofNat 64 i)
    (at_ : AtCursor l row p H (Free.block a.label a.body v m caller) x)
    (next : ∀ p' y w k J, AtCursor l row p' J (Free.block (a.label+1) a.after w k caller) y →
      Free.RegsAt (plan l row I t sorted) w → Free.State (plan l row I t sorted) (i+1) k J →
      (a=.piece → word w 3=BitVec.ofNat 64 (i+1)) → RowSuffix l .freeTokenizer (atPrefix l row) b p' y) :
    RowSuffix l .freeTokenizer (atPrefix l row) ((b+freeCost l n)+ordinaryCost l 4) p x := by
  let P := plan l row I t sorted
  let site := innerReturn a caller
  obtain ⟨wr,_⟩ := ready.push a i v m H atIndex data_ regs
  obtain ⟨rd,_⟩ := data_.site regs atIndex idx
  obtain ⟨w,step,passed⟩ := Free.callSite a v m caller rd wr
  rw [entered] at step
  apply blockSpan cut.closed (by cases a <;> rfl) step (by cases a <;> decide) _ p x at_
  intro entry z arrival
  obtain ⟨timers,running⟩ := wrapperAt arrival
  obtain ⟨k,hist,mem,actual⟩ := retimedCall passed timers
  have live := stateAfterTimers data_ hist
  obtain ⟨hc,admits⟩ := ready.allocate a i v k H atIndex live regs idx w actual
  obtain ⟨write,apart⟩ := ready.push a i v k H atIndex live regs
  have pointer : word (a.child v w k).args 7=P.address i := actual.pointer.trans (live.site regs atIndex idx).2
  have pre := admits.prepared live ready (by cases a <;> simp only [Free.Site.atIndex] at atIndex <;> omega) pointer
  have word_ : hc.call.ret=a.guard := by
    rw [admits.call]
    change memLoad (memStore k (word v 4-8) a.guard) (word w 4) 64=a.guard
    rw [actual.sp]
    exact memLoad_memStore_kernel Img.image.code k _ (by decide) (by decide) _ write
  have adr : hc.call.rsp=reg (atPrefix l row) .rsp-BitVec.ofNat 64 32 := by
    rw [admits.call]
    change word w 4=_
    rw [actual.sp,regs.sp]
    change (callAt (atPrefix l row)).rsp-24-8=_
    rw [callAt_rsp]; bv_omega
  have argsEq : hc.call.args=w := congrArg Call.args admits.call
  apply invoke site cut arrival.toPoint arrival.agrees (argsEq ▸ running) arrival.only limit
    (by rw [argsEq,mem]; exact pre) admits.env admits.heap word_ (by decide) adr
  intro finish y o J physical agree run alone _ _ hp filtered kept
  obtain ⟨bank,progress,index⟩ := admits.next ready regs live idx actual pointer apart hp filtered kept
  exact next finish y o.values o.store J ⟨physical,agree,alone,_,run,.start _⟩ bank progress index

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree

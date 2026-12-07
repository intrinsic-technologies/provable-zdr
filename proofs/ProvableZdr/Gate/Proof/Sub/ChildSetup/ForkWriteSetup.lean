import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepRow
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderedWrite
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepRegion

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Pid1Prov Sub.Kept

private def beforeWrite : Row where
  anchors := [Span.at 0x402c4d, Span.at 0x403382, Span.at 0x40339a]
  live := [⟨0x402c55,0x402d1b,[]⟩,⟨0x4032c7,0x403379,[]⟩,
    ⟨0x400160,0x40016e,[0x403379]⟩,⟨0x4066d0,0x406714,[0x402c62]⟩]

set_option maxRecDepth 100000 in
private theorem beforeWrite_closed : beforeWrite.closed = true := by decide +kernel

/-- A pending request write retains the attempt, exact pipe descriptions and queues
from the successful branch after the third pipe2. The accepted write cannot have
come from either retry branch. -/
theorem pendingWrite_after_statusTest {h s w f input fd count}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e)
    (write : Launch.PendingPipeWrite input fd count s) :
    ∃ pre e rest v, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧
      SourceFacts pre e.before ∧ Control.selected e.before ∧ e.before.RIP = 0x402c4d ∧
      PrepKeeps pre h e.before s := by
  obtain ⟨c,_,_,_,_,_,rip,_⟩ := write.call
  have here := Pid1FdSources.here_pending c
  have issue : (savedIssueContext c.entry).RIP.toNat = 0x40016e := by
    change (BitVec.sub c.entry.returnPoint.rip 2).toNat = _
    rw [rip]; decide
  have chain := (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderedWrite
    ProvableZdr.Gate.Proof.Sub.ChildSetup.writeChain) inv head cont
  have live : ∃ p ∈ beforeWrite.live, onSpan h (savedIssueContext c.entry) p :=
    ⟨⟨0x400160,0x40016e,[0x403379]⟩,by decide,by change 0x400160 ≤ _; rw [issue]; decide,
      by change _ ≤ 0x40016e; rw [issue]; decide,chain⟩
  obtain ⟨pre,e,v,rest,j,cut,prior,dec,sel,anchored,_,_,stay,_⟩ :=
    beforeWrite.holds_regs_src beforeWrite_closed (fun _ no => by cases no) rfl
      (fun _ no => by cases no) inv src _ here live
  have earlier := src_prefix src cut
  rcases anchored with ⟨_,p,mem,pos⟩ | ⟨_,bad,_⟩
  · have ip : e.before.RIP = 0x402c4d := by
      simp only [beforeWrite,List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact BitVec.eq_of_toNat_eq (Nat.le_antisymm pos.2.1 pos.1)
      all_goals
        have retry : e.before.RIP = 0x403382 ∨ e.before.RIP = 0x40339a := by
          first | exact .inl (BitVec.eq_of_toNat_eq (Nat.le_antisymm pos.2.1 pos.1))
                | exact .inr (BitVec.eq_of_toNat_eq (Nat.le_antisymm pos.2.1 pos.1))
        obtain ⟨next,dst⟩ := writeRetryFallsThrough prior earlier sel (PhaseSrc.anchor_step inv cut dec) retry
        have measured : ReleasePC.reached e.after.RIP.toNat = true := by
          rcases dst with pc | pc <;> rw [pc] <;> decide +kernel
        obtain ⟨_,span,hit,lo,hi,_⟩ := after_anchor_on (r := beforeWrite) inv here live cut stay next measured
        have miss : ∀ p ∈ beforeWrite.live ++ beforeWrite.anchors, ∀ n ∈ [0x403384,0x40339c],
            ¬ (p.lo ≤ n ∧ n ≤ p.hi) := by decide +kernel
        have atPC : e.after.RIP.toNat ∈ [0x403384,0x40339c] := by
          rcases dst with pc | pc <;> rw [pc] <;> decide
        exact (miss _ hit _ atPC ⟨lo,hi⟩).elim
    have stage := stage_afterPrepSpill (prepInv_of_source prior earlier)
      (.inr ⟨_,⟨_,Control.activeContext sel.1 sel.2,ip⟩,by decide +kernel,by decide⟩)
    exact ⟨pre,e,rest,v,cut,prior,earlier,sel,ip,prepKeeps_from_anchor (r := beforeWrite) inv src cut
      sel ⟨p,mem,pos⟩ stay here live stage (.inr (by decide +kernel)) (by decide +kernel)⟩
  · cases bad

end ProvableZdr.Gate.Proof.Sub.ChildSetup

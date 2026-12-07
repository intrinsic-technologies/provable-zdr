import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineSampleKeep
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineSampledRegisters
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineWordRows
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseWake

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept

def SamplesKept (r : Row) : Prop := ∀ p ∈ r.live ++ r.anchors, ∀ row ∈ Coverage.syscallRows,
  p.has row.1 = true → Allowed row.2

theorem sameSample {h a b} (ha : SampledReply h a) (hb : SampledReply h b) : a = b := by
  obtain ⟨i,t,⟨ai,q,qi,qt⟩,rfl⟩ := ha
  obtain ⟨j,v,⟨aj,p,pj,pv⟩,rfl⟩ := hb
  obtain rfl := Option.some.inj (ai.symm.trans aj)
  obtain rfl := Option.some.inj (qi.symm.trans pj)
  rw [Option.some.inj (qt.symm.trans pv)]

theorem sampleAtAnchor {r : Row} (hold : KeptHolds r) (noReturns : r.returns = [])
    (allowed : SamplesKept r) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    ∃ (pre : List Edge) (e : Edge) (rest : List Edge) (v : Cursor) (i : StepInputs),
      h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧ Control.selected e.before ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∃ p ∈ r.anchors, onSpan pre (ThreadContext.capture e.before) p) ∧
      (∀ reg ∈ r.regs, s.regValue reg = e.after.regValue reg) ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte e.after a) ∧
      ∀ due, SampledReply pre due → SampledReply h due := by
  obtain ⟨pre,e,v,rest,i,split,before,run,on,anchor,regs,bytes,stay,_⟩ := hold inv _ (here_capture sel) live
  refine ⟨pre,e,rest,v,i,split,before,on,run ▸ (after_edge (split ▸ inv.reached)).1,
    Sub.Kept.anchored_anchor noReturns anchor,?_,bytes,?_⟩
  · intro reg mem
    have same : (ThreadContext.capture s).get reg = s.regValue reg := by cases reg <;> rfl
    exact same.symm.trans (regs reg mem)
  · rintro due ⟨j,t,sample,eq⟩
    refine ⟨j,t,?_,eq⟩
    rw [split]
    apply sampled_along sample
    intro y mem c observed who
    rcases List.mem_cons.mp mem with rfl | later
    · exact (no_call_of_run run observed).elim
    obtain ⟨first,last,cut⟩ := List.append_of_mem later
    have full : h = (pre ++ e :: first) ++ y :: last := by simp [split,cut]
    obtain ⟨_,invY⟩ := inv_split inv full
    obtain ⟨task,entry,pc,_,_,_,row,here,ip⟩ := call_site (parts_of_inv invY).machine observed who
    have reached := List.all_eq_true.mp rows_reached _ row
    dsimp only at reached
    obtain ⟨p,mem,lo,hi,_⟩ := stay first y last cut _ here (by rw [ip]; exact reached)
    rw [ip] at lo hi
    exact allowed p mem _ row (Span.has_iff.mpr ⟨lo,hi⟩)

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof

import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot

/-! # The history and ledger at the anchor of a descriptor-free control-flow row -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Sub.Pid1OpenSites

/-- The selected anchor, the source history, and the descriptor and register facts
along a row that contains no completed descriptor call. -/
theorem ledgerRow_anchor {r : Row} (closed : r.closed = true)
    (safe : fdSafe (r.live ++ r.anchors) = true)
    (plain : r.byHand = [] ∧ r.bytes = [] ∧ r.dead = [] ∧ r.returns = [])
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (live : ∃ p ∈ r.live, onSpan h ctx p) :
    ∃ g e rest v i, h = g ++ e :: rest ∧ Invariant installed g e.before v ∧ SourceFacts g e.before ∧
      Control.selected e.before ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∃ p ∈ r.anchors, onSpan g (ThreadContext.capture e.before) p) ∧
      (∀ reg ∈ r.regs, ctx.get reg = e.after.regValue reg) ∧ pid1FdLedger h = pid1FdLedger g ∧
      (Control.selected e.after → ReleasePC.reached e.after.RIP.toNat = true →
        ∃ k, ∃ p ∈ r.live ++ r.anchors, onSpan k (ThreadContext.capture e.after) p) := by
  obtain ⟨g,e,v,rest,i,cut,before,run,sel,anchor,regs,_,stays,_⟩ :=
    Row.holds_of_regs r closed (by simp [plain.1]) plain.2.1 (by simp [plain.2.2.1])
      inv (parts_of_src src) (fun cut => parts_of_src (src_at src cut)) ctx here live
  have ledger := ledger_stays safe (g ++ [e]) h.length (Nat.le_refl _) inv
    (fun cut => (src.past cut).1.1) rest (by rw [cut]; simp)
    (fun pre x post sp c hc hr => by simpa using stays pre x post sp c hc hr)
    (fun c hc _ => by
      obtain rfl := Here.unique hc here
      obtain ⟨p,mem,pos⟩ := live
      exact ⟨p,List.mem_append_left _ mem,pos⟩) ⟨ctx,here⟩
  rw [pid1FdLedger_snoc_other (by simp [fdReply,run])] at ledger
  rcases anchor with ⟨_,p,mem,on⟩ | ⟨p,mem,_⟩
  · exact ⟨g,e,rest,v,i,cut,before,src_at src cut,sel,run ▸ step_at inv cut,⟨p,mem,on⟩,
      regs,ledger,anchor_after inv here live cut stays⟩
  · rw [plain.2.2.2] at mem
    cases mem

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

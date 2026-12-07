import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Words

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine
open Sub.Pid1OpenSites Sub.Kept

/-- A writer can be the anchor itself. Only the subsequent instructions must avoid writers. -/
theorem wordRow_anchor (bss : BssFdStepSrc) {r : Row} (closed : r.closed = true)
    (safe : fdSafe (r.live ++ r.anchors) = true) (free : writerFree r.live = true)
    (plain : r.byHand = [] ∧ r.bytes = [] ∧ r.dead = [] ∧ r.returns = [])
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (live : ∃ p ∈ r.live, onSpan h ctx p) :
    ∃ g, ∃ e : Edge, ∃ v i, Invariant installed g e.before v ∧ SourceFacts g e.before ∧
      e.decision = .run i ∧ Control.selected e.before ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∃ p ∈ r.anchors, onSpan g (ThreadContext.capture e.before) p) ∧
      (∀ reg ∈ r.regs, ctx.get reg = e.after.regValue reg) ∧
      pid1FdLedger h = pid1FdLedger g ∧
      ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte e.after a := by
  obtain ⟨g,e,v,rest,i,cut,before,ran,selected,anchor,regs,_,stays,noAnchor⟩ :=
    Row.holds_of_regs r closed (by simp [plain.1]) plain.2.1 (by simp [plain.2.2.1])
      inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) ctx here live
  obtain ⟨step,start⟩ := anchor_edge (e0 := e) (cut ▸ inv.reached)
  have stay {pre post : List Edge} {x : Edge} (sp : rest = pre ++ x :: post) :
      StaysOn (r.live ++ r.anchors) ((g ++ [e]) ++ pre) x.before :=
    fun c hc hr => by simpa using stays pre x post sp c hc hr
  have last : StaysOn (r.live ++ r.anchors) h s := by
    intro c hc _
    obtain rfl := Here.unique hc here
    obtain ⟨p, mem, on⟩ := live
    exact ⟨p, List.mem_append_left _ mem, on⟩
  have history : h = (g ++ [e]) ++ rest := by simpa using cut
  have ledger := ledger_stays safe (g ++ [e]) h.length (Nat.le_refl _) inv
    (fun sp => (src.past sp).1.1) rest history (fun _ _ _ sp => stay sp) last ⟨_,here⟩
  rw [pid1FdLedger_snoc_other (by simp [fdReply,ran])] at ledger
  have words := words_stays bss safe (g ++ [e]) e.after h.length (Nat.le_refl _) inv src
    rest history start (fun _ _ _ sp => stay sp) (fun pre x post sp j run sel mem => by
      have reached := List.all_eq_true.mp writers_reached _ mem
      obtain ⟨p, list, on⟩ := stays pre x post sp _ (here_capture sel) reached
      rcases List.mem_append.mp list with ordinary | atAnchor
      · have missed := List.all_eq_true.mp free _ mem
        have hit : r.live.any (fun q => q.has x.before.RIP.toNat) = true :=
          List.any_eq_true.mpr ⟨p,ordinary,has_of_on on⟩
        simp [hit] at missed
      · exact noAnchor pre x post j sp run sel (.inl ⟨reached,p,atAnchor,on⟩)) last ⟨ctx,here⟩
  rcases anchor with ⟨_, p, mem, on⟩ | ⟨p, mem, _⟩
  · exact ⟨g,e,v,i,before,src_at src cut,ran,selected,ran ▸ step,⟨p,mem,on⟩,regs,ledger,words⟩
  · rw [plain.2.2.2] at mem
    cases mem

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

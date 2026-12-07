import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorInvocation
import ProvableZdr.Gate.CryptoBridge.Interleaving

namespace ProvableZdr.Gate.Proof.CertifiedInvocation
open X86 X86.Machine X86.UserProcess _root_.X86Proofs CryptoBridge Spec Spec.Gate
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

private theorem actualEdge {tid allow s trace u} (path : Edges tid allow s trace u) :
    ∀ e ∈ trace, Engine.step Machine.Profile.platform e.before e.decision = .next e.after e.events := by
  induction path with
  | nil => simp
  | cons step _ _ ih =>
    intro e hit
    rcases List.mem_cons.mp hit with rfl | more
    · exact step
    · exact ih _ more

private theorem peerView {s d u es} (solo : Solo pid1 s) (other : Other pid1 s d)
    (step : Engine.step Machine.Profile.platform s d = .next u es) : SameProcessView s u := by
  obtain view | impossible := solo.interleaving (fun _ _ => False) other step
  exact view
  exact impossible.elim

/-- Every disjoint caller range equals its value at entry on both sides of
every edge, through and including the first returning instruction. A trace
that stops earlier retains its certified RAM suffix. -/
theorem caller_memory_until_return [Bindings] {im e ret} (c : CertifiedInvocation im e ret)
    (solo : Solo pid1 e.after) {trace v} (edges : Edges pid1 (fun _ _ _ => True) e.after trace v)
    (base n : Nat) (bound : base+n ≤ 2^64)
    (apart : ∀ j < n, ¬c.wrapper.writeFootprint (im.output e.after) (reg e.after .rsp) (reg e.before .rsp) (base+j)) :
    let preserves := fun (before : KernelState) (xs : List Edge) (last : KernelState) =>
      (∀ edge ∈ xs, memory edge.before pid1 base n = memory before pid1 base n ∧
        memory edge.after pid1 base n = memory before pid1 base n) ∧
      memory last pid1 base n = memory before pid1 base n
    (preserves e.after trace v ∧ ∃ r fuel, Path c.boundary fuel r c.final ∧ c.live r v) ∨
    ∃ pre post u, trace = pre ++ post ∧ Edges pid1 (fun _ _ _ => True) e.after pre u ∧
      Done pid1 c.boundary c.watch c.final u ∧ preserves e.after pre u := by
  intro preserves
  let live r k := c.live r k ∧ Solo pid1 k
  let done r k := Done pid1 c.boundary c.watch r k ∧ Solo pid1 k
  let keeps := fun s i u => FootprintFrame (c.writes s i)
    (c.wrapper.writeFootprint (im.output e.after) (reg e.after .rsp) (reg e.before .rsp)) s u
  have cert : Certificate pid1 c.boundary (fun _ _ _ => True) c.forms live done := by
    refine ⟨fun h selected => c.cert.covered h.1 selected, ?_, ?_, ?_⟩
    · intro r k d u es h other step allow
      exact ⟨c.cert.frame h.1 other step allow,(peerView h.2 other step).solo h.2⟩
    · intro r k t h sel form bare i
      obtain ⟨u,own,next⟩ := c.cert.advance h.1 sel form bare i
      exact ⟨u,own,next,h.2.of_tables (c.ownFrame h.1 own).tables⟩
    · intro r k t h sel form bare i
      obtain ⟨u,own,returned⟩ := c.cert.finish h.1 sel form bare i
      exact ⟨u,own,returned,h.2.of_tables (c.ownFrame h.1 own).tables⟩
  have observed {xs u} (tr : Edges pid1 (fun _ _ _ => True) e.after xs u)
      (frames : ∀ edge ∈ xs, FramedEdge pid1 (fun _ _ _ => True) (Solo pid1) keeps edge) :
      preserves e.after xs u := by
    apply tr.caller_memory base n bound apart frames
    intro edge hit other
    have same := peerView (frames _ hit).1.1 other (actualEdge tr _ hit)
    simp only [memory,KernelData.task?,KernelData.space?,same.tasks,same.spaces,same.backing]
  rcases interval_with_frame cert (fun h => h.2) (fun h => h.2) (keeps := keeps) (fun h own => c.ownFrame h.1 own)
    c.path ⟨c.entry,solo⟩ edges with ⟨frames,r,fuel,suffix,h⟩ | ⟨pre,post,u,split,tr,returned,frames⟩
  · exact .inl ⟨observed edges frames,r,fuel,suffix,h.1⟩
  · exact .inr ⟨pre,post,u,split,tr,returned.1,observed tr frames⟩

end ProvableZdr.Gate.Proof.CertifiedInvocation

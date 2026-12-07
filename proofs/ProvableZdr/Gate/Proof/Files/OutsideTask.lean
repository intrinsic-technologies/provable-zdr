import ProvableZdr.Gate.Proof.Files.References
import ProvableZdr.Gate.Proof.NetworkPeer
import ProvableZdr.Gate.Proof.SocketTable

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

private def node (f : OpenFile) := match f.target with
  | .file n => some n | .driver d => d.node? | _ => none

private theorem opened_from_map {a b : KernelData} {n : Nat} (old : BoundedReferences n a)
    (same : ∀ id, (b.openFiles.openFiles.get? id).map node =
      (a.openFiles.openFiles.get? id).map node) :
    ∀ p ∈ b.openFiles.openFiles.toList, (match p.2.target with
    | .file f => f < n | .driver d => ∀ id, d.node? = some id → id < n | _ => True) := by
  rintro ⟨id,f⟩ member
  have newFound := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have eq := same id
  change (b.openFiles.openFiles[id]?).map node = (a.openFiles.openFiles[id]?).map node at eq
  rw [newFound] at eq
  cases was : a.openFiles.openFiles[id]? with
  | none => rw [was] at eq; contradiction
  | some g =>
    rw [was] at eq
    have sameNode := Option.some.inj eq
    have small := old.opened (id,g) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
    have oldBound : ∀ i, node g = some i → i < n := by
      intro i found
      cases t : g.target <;> simp [node,t] at small found <;> first | exact small _ found | simpa [found] using small
    cases t : f.target <;> dsimp only <;> try trivial
    case file id => exact oldBound _ (sameNode.symm.trans (by simp [node,t]))
    case driver d => exact fun i h => oldBound i (sameNode.symm.trans (by simpa only [node,t] using h))

theorem network_references {s u sock event es n} (old : BoundedReferences n s.external)
    (protocols : OnlyVsockSockets s.external)
    (step : Engine.step P s (.network sock event) = .next u es) : BoundedReferences n u.external := by
  have view := network_view step
  have machine := congrArg EngineSocketView.machine view
  have kept {α : Type} (proj : KernelData → α) := congrArg (fun x : KernelState => proj x.external) machine
  constructor
  · exact (kept (·.fileSystem)) ▸ old.tree
  · exact (kept (·.fsContexts)) ▸ old.cwd
  · apply opened_from_map old
    intro id
    let mask := fun (f : OpenFile) => match f.target.testEpoll with
      | .is _ => {f with target := .epoll {}} | .isNot | .unknown => f
    have eq := congrArg (fun v : EngineSocketView => (v.file id).map node) view
    change ((u.external.openFiles.openFiles.get? id).map mask).map node =
      ((s.external.openFiles.openFiles.get? id).map mask).map node at eq
    have noChange : node ∘ mask = node := by
      funext f; cases h : f.target <;> simp [mask,node,h,OpenTarget.testEpoll]
    simpa only [Option.map_map,noChange] using eq
  · exact (kept (·.spaces)) ▸ old.spaces
  · exact (kept (·.pendingExecs)) ▸ old.execs

end ProvableZdr.Gate.Proof.Files

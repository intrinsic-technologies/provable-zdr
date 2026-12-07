import ProvableZdr.Spec.Gate.Projection
import ProvableZdr.Gate.LinuxLemmas.Pipe
import LinuxUserProofs.Process.EngineProjection

/-! The release-side sink frame consumed by the two-process replay. Compile in the downstream
provable-zdr proofs environment so this package can keep its dependency on LinuxUser alone. -/

namespace ProvableZdr.Gate.Proof

open LinuxUser Spec.Gate

namespace ChildSink

/-- These are the observer's child edges, including parent-notification replies on an idle CPU. -/
def selected (tid : Tid) (e : Edge) : Bool :=
  match e.decision with
  | .run _ => e.before.external.current == some tid
  | .reply _ => e.before.external.current == some tid ||
      (e.before.external.current.isNone && e.before.external.notifyingChild == some tid.toProcessId)
  | .schedule t | .resume t _ => t == tid
  | _ => false

end ChildSink

end ProvableZdr.Gate.Proof

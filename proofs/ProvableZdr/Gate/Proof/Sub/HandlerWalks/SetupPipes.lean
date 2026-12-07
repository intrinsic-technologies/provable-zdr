import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostForkCalls
import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint
import ProvableZdr.Spec.Llama2c.Statements

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

/-- The three conclusions of the census of the child's setup, for any pair of pipe IDs. -/
def SetupPipeEffect (e : Edge) (input output : PipeId) : Prop :=
  ((Quiet.edgeFootprint e).pipes = false ∧ (Quiet.edgeFootprint e).openFiles = false) ∨
  (∃ c, e.call = some c ∧ c.nr = 3) ∨
  (Llama2c.pipeBytes e.after input = Llama2c.pipeBytes e.before input ∧
    Llama2c.pipeBytes e.after output = Llama2c.pipeBytes e.before output ∧
    (e.before.external.pipeHasWriter input = false → e.after.external.pipeHasWriter input = false))

end ProvableZdr.Gate.Proof.Sub.HandlerWalks

import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Output

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

/-- The physical scalar read facts apply to the marker as well as the output. -/
structure ScalarInput (h : List Edge) (w : Cursor) (e : Edge) (i : Nat) (q : Attempt)
    (c : Call) (n : Int) (id : PipeId) (bs : ByteArray) : Prop where
  invariant : Invariant installed h e.before w
  step : Engine.step P e.before e.decision = .next e.after e.events
  cs : CallStep h e c i q
  nr : c.nr = 0
  result : c.result = some n
  read : SinkRead e c q n id bs

theorem OutputInput.scalar {h w e i q c n id bs} (input : OutputInput h w e i q c n id bs) :
    ScalarInput h w e i q c n id bs :=
  ⟨input.invariant,input.step,input.cs,input.nr,input.result,input.read⟩

structure ReadEffect (s u : KernelState) (id : PipeId) (bs : ByteArray) : Prop where
  consume : Llama2c.pipeBytes s id = bs.toList ++ Llama2c.pipeBytes u id
  eof : bs.size = 0 → Llama2c.pipeBytes u id = []
  others : ∀ other, other ≠ id → u.external.pipe? other = s.external.pipe? other

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts

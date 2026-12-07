import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack

/-! # The read-section walk's control facts from the source facts

`Skel` (`WalkSkel.lean`) at one state of one history, from `SourceFacts` at that state: the step
lemmas `Skel.run_of` and `Skel.other_of` take their stack facts from the source facts at the
source of each edge (`Sub.Pid1FdSources.src_at`), not from the walk's global `Premises`.

* `retTop_of_src`: at a gate RET, the popped word is the top frame's continuation.
* `skel_of_src`: `Skel h s`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

/-- The word a gate RET pops is the continuation of the top frame (`ret_top` from the source
facts). -/
theorem retTop_of_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (ret : Pid1Phase.RetSuccessor s) :
    ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation := by
  obtain ⟨lo, hi, opcode⟩ := ret
  obtain ⟨f, tail, head, slot⟩ := retAlignedAt_of_src src inv active lo hi opcode
  have saved := src.extra.liveFrames f (by rw [head]; exact List.mem_cons_self)
  exact ⟨f, tail, head, saved.stackTop_eq active slot⟩

/-- One edge of `Skel`, from the source facts at its source. -/
theorem skel_step_src {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (skel : Skel h s) :
    Skel (h ++ [⟨s, d, u, es⟩]) u := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    exact Skel.run_of inv active step (src.extra.stack.toSS.switch.bound active)
      (retTop_of_src inv src active) (fun pc head => mainRet_src inv src active pc head) skel
  · exact Skel.other_of inv src.machine step (fun i eq sel => own ⟨i, eq, sel⟩) skel

/-- The control invariant at a state with source facts. -/
theorem skel_of_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Skel h s := by
  refine (History.historyOfInvariant (A := fun h s => SourceFacts h s → Skel h s)
    (fun _ loaded _ => Skel.boot loaded) ?_ inv).1 src
  intro h e held _ w source step src'
  have srcPrev : SourceFacts h e.before :=
    Sub.Pid1FdSources.src_at src' (pre := h) (x := e) (tail := []) rfl
  obtain ⟨s, d, u, es⟩ := e
  exact skel_step_src source srcPrev step (held srcPrev)

end ProvableZdr.Gate.Proof.Pid1Entries

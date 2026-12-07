import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.CryptoReturn
import ProvableZdr.Gate.Proof.AttestSiteRows

/-! Provenance of a parked PID 1 in its actual reached history. -/
namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The first edge of an uninterrupted parked interval saves the selected context or completes
an outstanding measured entry. The registers in these two cases have different origins. -/
def ParkingSource (ctx : Machine.ThreadContext) (s : KernelState) : Prop :=
  (Control.selected s ∧ ctx = Machine.ThreadContext.capture s) ∨
  ∃ t entry v, s.external.task? pid1 = some t ∧ Coverage.Carries t.phase entry ∧
    Coverage.MeasuredEntry entry ∧ ctx = entry.complete v

def ParkedWith (s : KernelState) (ctx : Machine.ThreadContext) : Prop :=
  ∃ t, s.external.task? pid1 = some t ∧ t.phase = .parked ctx

/-- An archived prefix, the first parking edge, and all subsequent peer edges. Each edge
ends with the same saved context. After the first, each also starts with that context. -/
def ParkedInterval (h : List Edge) (s : KernelState) (ctx : Machine.ThreadContext) : Prop :=
  ∃ pre first tail w, h = pre ++ first :: tail ∧ Invariant installed pre first.before w ∧
    ParkingSource ctx first.before ∧
    CryptoBridge.Edges pid1 (fun _ _ _ => True) first.before (first :: tail) s ∧
    (∀ e ∈ first :: tail, CryptoBridge.Other pid1 e.before e.decision ∧ ParkedWith e.after ctx) ∧
    ∀ e ∈ tail, ParkedWith e.before ctx

private theorem parkedInterval_step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ∀ ctx, ParkedWith s ctx → ParkedInterval h s ctx)
    (step : Engine.step P s d = .next u es) (ctx : Machine.ThreadContext) (held : ParkedWith u ctx) :
    ParkedInterval (h ++ [⟨s,d,u,es⟩]) u ctx := by
  obtain ⟨task, found, ph⟩ := held
  let edge : Edge := ⟨s,d,u,es⟩
  have notOwn (i) (dec : d = .run i) : ¬Control.selected s := by
    subst d
    intro sel
    rcases Census.run_pid1_direct inv sel step task found with
      user | ⟨_, pending, _⟩ | ⟨_, trapped⟩ | ⟨_, exiting⟩ <;>
      first | (rw [ph] at user; cases user) | (rw [ph] at pending; cases pending)
            | (rw [ph] at trapped; cases trapped) | (rw [ph] at exiting; cases exiting)
  have peer : CryptoBridge.Other pid1 s d :=
    fun i dec cur => notOwn i dec (run_selected cur (dec ▸ step))
  have fresh (source : ParkingSource ctx s) : ParkedInterval (h ++ [edge]) u ctx :=
    ⟨h, edge, [], w, rfl, inv, source, .cons step (fun _ => trivial) .nil,
      by simpa only [List.forall_mem_singleton] using And.intro peer (show ParkedWith u ctx from ⟨task, found, ph⟩),
      by simp⟩
  have frame := (Census.nonPid1Frame_step Pid1Stack.handlers inv mi step notOwn).1
  rcases frame.visible ctx (Pid1Stack.scrub_of_parked found ph) with prior | ⟨t,en,v,was,carries,eq⟩
  · by_cases sel : Control.selected s
    · exact fresh (.inl ⟨sel, Option.some.inj (prior.symm.trans (Control.activeContext sel.1 sel.2))⟩)
    · have parked := Pid1Stack.parked_of_scrub prior sel
      obtain ⟨pre, first, tail, v, hist, snapshot, source, path, peers, rows⟩ := old ctx parked
      refine ⟨pre, first, tail ++ [edge], v, by simp [hist, List.append_assoc, edge],
        snapshot, source, acceptedEdges_snoc path step, ?_, ?_⟩
      · intro e mem
        change e ∈ (first :: tail) ++ [edge] at mem
        rcases List.mem_append.mp mem with prev | last
        · exact peers e prev
        · obtain rfl := List.mem_singleton.mp last
          exact ⟨peer, task, found, ph⟩
      · intro e mem
        rcases List.mem_append.mp mem with prev | last
        · exact rows e prev
        · obtain rfl := List.mem_singleton.mp last
          exact parked
  · exact fresh (.inr ⟨t, en, v, was, carries, Pid1Stack.measured_of_carries mi was carries, eq⟩)

/-- The parked context arises on this trace. The prefix before the saving or completing edge
carries the cursor and the machine invariant snapshot used by the wire and instruction proofs. -/
theorem parkedInterval_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ ctx, ParkedWith s ctx → ParkedInterval h s ctx := by
  apply SourceFacts.carried (X := fun h s => ∀ ctx, ParkedWith s ctx → ParkedInterval h s ctx) _ _ inv src
  · rintro _ _ _ loaded ctx ⟨t, found, parked⟩
    obtain ⟨_, t', row, user⟩ := boot_pid1_process loaded
    cases Option.some.inj (row.symm.trans found)
    rw [user] at parked
    cases parked
  · exact fun snapshot facts old step => parkedInterval_step snapshot facts.machine old step

end ProvableZdr.Gate.Proof.Sub.ParkedPid1

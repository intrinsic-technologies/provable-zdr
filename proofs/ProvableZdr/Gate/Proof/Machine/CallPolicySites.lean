import ProvableZdr.Gate.Proof.Machine.CallPolicyPermitted
import ProvableZdr.Gate.Proof.Machine.CallPolicyWaitFiles
import ProvableZdr.Gate.Contracts.Coverage.IoctlPhase

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The engine read site's extra evidence. A reply names a descriptor in the caller's table.
A retry reads the wait's retained open description and needs exactly the frozen target. -/
def ReadSite (e : Edge) (c : Call) : Prop :=
  match e.decision with
  | .reply _ => (descriptorFile? e.before c.tid (c.args.arg1.setWidth 32).toNat).isSome = true
  | .resume _ _ => ∃ f, e.callFile c = some f ∧ ReadTarget c f
  | _ => True

/-- On replies the only outstanding write case is the marker at descriptor zero.
On retries the non-socket waits are already covered by task validity. -/
def WriteSite (e : Edge) (c : Call) : Prop :=
  match e.decision with
  | .reply _ => (c.args.arg1.setWidth 32).toNat = 0 →
      ∀ f, e.callFile c = some f → f.target ≠ .file 6
  | .resume tid _ => ∀ task entry wait, e.before.external.task? tid = some task →
      task.phase = .blocked entry (.socket (.vsock wait)) →
      ∀ f, e.callFile c = some f → WriteTarget c.tid f.target
  | _ => True

theorem permitted_of_sites {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Coverage.Pid1CallSites s) (call : (Edge.mk s d u es).call = some c)
    (readSite : c.tid ≠ pid1 → childExecutable s c.tid = some 4 → (c.nr = 0 ∨ c.nr = 19) →
      ReadSite ⟨s,d,u,es⟩ c)
    (writeSite : (c.nr = 1 ∨ c.nr = 20) → WriteSite ⟨s,d,u,es⟩ c) :
    permittedCall installed ⟨s,d,u,es⟩ c := by
  have src := source inv mi sites call
  apply permitted inv call src
  cases d <;> try contradiction
  case reply ans =>
    refine ⟨ioctlReply mi call, ?_, ?_⟩
    · intro child image nr
      obtain ⟨f, found⟩ := Option.isSome_iff_exists.mp (readSite child image nr)
      have args : Llama2c.argsOk c.nr c.args = true := by
        cases src <;> first | assumption | contradiction
      exact ⟨f, found, engineReadTarget args nr (mi.childFds.engine _ _ _ child image found)⟩
    · intro nr f file
      exact writeDescriptor mi src nr file (fun zero => writeSite nr zero f file)
  case resume tid ans =>
    refine ⟨?_, readSite, ?_⟩
    · intro parent nr
      obtain ⟨who, task, entry, wait, found, phase, number, _⟩ := Contracts.Attempt.call_resume rfl call
      have atInit : tid = pid1 := who.symm.trans parent
      exact (Coverage.IoctlPending.noBlock mi.ioctlPending (atInit ▸ found) phase
        (BitVec.eq_of_toNat_eq (number.symm.trans nr))).elim
    · intro nr f file
      exact resumeWrite mi call file (fun t e w hit blocked => writeSite nr t e w hit blocked f file)

end ProvableZdr.Gate.Proof.CallPolicy

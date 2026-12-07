import ProvableZdr.Gate.Contracts.Wire.AttestEffect
import ProvableZdr.Gate.Contracts.Wire.AttestWrapperCut

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- At the first live RET after ioctl or getrandom, reduce the complete
endpoint refinement to the machine, child table, monitor, and retained-key
facts for this edge. No child attempt or return history is introduced here. -/
theorem attest_live_refinement {h : List Edge} {e : Edge} {w c}
    (inv : Invariant installed h e.before w)
    (live : gateUser e.after) (pc : e.after.RIP = 0x4000f8 ∨ e.after.RIP = 0x400157)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 16 ∨ c.nr = 318)
    (actor : e.actor = some pid1) (empty : e.events = [])
    (attempts : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts)
    (tasks : ∀ tid : Tid, 1 < tid.val → e.after.external.task? tid = e.before.external.task? tid)
    (procs : ∀ tid : Tid, 1 < tid.val →
      e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId)
    (taskDomain : ∀ t, t ∈ e.after.external.tasks → t ∈ e.before.external.tasks)
    (procDomain : ∀ p, p ∈ e.after.external.processes → p ∈ e.before.external.processes)
    (machine : Control.MachineControl (h ++ [e]) e.after)
    (keyAt : ∀ key, siteAt (h ++ [e]) e.after ∈ [.attest,.document,.readFrame,.fail] →
      ((monAt installed (h ++ [e])).session.phase = .load key ∨
        ∃ f, (monAt installed (h ++ [e])).session.phase = .sending f (.load key)) →
      AttestedKey installed (h ++ [e]) e.after key) :
    Refinement installed (h ++ [e]) e.after w := by
  have keep : childAfter (outstandingChild h) e = outstandingChild h := by
    rcases nr with value | value <;> simp [childAfter,call,pid,value]
  have parent : ChildWindow e.after.RIP.toNat := by rcases pc with ip | ip <;> rw [ip] <;> decide +kernel
  refine ⟨fun _ => attest_live_wrapper_cut live pc keyAt,
    attest_return_attempts inv.endpoint.refined.attempts call nr actor empty attempts tasks procs,machine,
    Successor.kill_away live ?_ ?_,inv.endpoint.refined.lifetime.advance keep taskDomain procDomain (fun _ _ _ _ => parent)⟩
  all_goals rcases pc with ip | ip <;> rw [ip] <;> decide +kernel


end ProvableZdr.Gate.Contracts.Wire

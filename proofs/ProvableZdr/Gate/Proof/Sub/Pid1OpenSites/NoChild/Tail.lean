import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampledAttempt
import ProvableZdr.Gate.Census.Prov.LastBranch
import ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

/-! # The two entries into the no-child join, and the quiet tail after them

`noChild_source`: the last PID-1 instruction before a selected state at 0x403a61 is one of the
two conditional branches 0x40379f (`jne`, preparation failed) and 0x4037ad (`js`, fork failed).
The physically preceding 0x403a5f is a `jmp` elsewhere.

`session_after_jump`: from a solo state after that branch on, the passive edges are silent, so
the monitor at the end is the monitor before the branch. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs Receive

/-- Copy of the private `followed` (`Census/Prov/ClockExecution.lean`). -/
theorem view_trans {s t u : KernelState} (a : SameProcessView s t) (b : SameProcessView t u) :
    SameProcessView s u := by
  refine ⟨?_,b.current.trans a.current,b.tasks.trans a.tasks,b.processes.trans a.processes,
    b.spaces.trans a.spaces,b.backing.trans a.backing⟩
  calc
    u = {t with external := u.external} := b.cpu
    _ = {s with external := u.external} := by rw [a.cpu]

/-- Passive edges after a solo state keep the process view and are silent to the monitor. -/
theorem passive_path {s tail t} (path : DispatcherPath s tail t) (solo : Solo pid1 s)
    (idle : ∀ x ∈ tail, parentInstruction x = none) :
    Solo pid1 t ∧ SameProcessView s t ∧
      ∀ x ∈ tail, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests := by
  induction path with
  | nil => exact ⟨solo, SameProcessView.refl _, by simp⟩
  | @cons s d u es rest t step _ _ ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨task,found,user⟩ := solo.user
    have sel : Control.selected s := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
    have none := idle e List.mem_cons_self
    have other : ∀ i, d ≠ .run i := by intro i eq; simp [e,parentInstruction,eq,sel.1,sel.2] at none
    obtain ⟨view,noCall,requests⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
      ProvableZdr.Gate.Proof.Launch.nonrun_solo_silent) solo other step
    obtain ⟨soloT,viewT,quiet⟩ := ih (view.solo solo) (fun x mem => idle x (List.mem_cons_of_mem _ mem))
    refine ⟨soloT,view_trans view viewT,?_⟩
    intro x mem
    exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ ⟨noCall,requests⟩) (quiet x)

/-- A PID-1 instruction edge reports no call. -/
theorem run_call {e : Edge} {i : StepInputs} (run : e.decision = .run i) : e.call = none := by
  change (Edge.mk e.before e.decision e.after e.events).call = none
  rw [run]; rfl

/-- The monitor after a PID-1 instruction `e` that keeps the NSM log, followed by passive edges
from a solo state, is the monitor before `e`. -/
theorem session_after_jump {h s w pre e idle} (inv : Invariant installed h s w)
    (split : h = pre ++ e :: idle) {i : StepInputs} (run : e.decision = .run i)
    (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (solo : Solo pid1 e.after) (passive : ∀ x ∈ idle, parentInstruction x = none) :
    (monAt installed h).session = (monAt installed pre).session ∧
      (monAt installed h).attempts = (monAt installed pre).attempts ∧
      (monAt installed h).active = (monAt installed pre).active := by
  have path := (last_segment (e := e) (split ▸ inv.reached)).2
  obtain ⟨_,_,quiet⟩ := passive_path path solo passive
  have valid : (monAt installed (pre ++ e :: idle)).valid = true := split ▸ inv.endpoint.monitor
  rw [split]
  exact Pid1Prov.quietMonitor valid (fun x mem => (List.mem_cons.mp mem).elim
    (fun eq => eq ▸ ⟨run_call run,nsm⟩) (quiet x))

/-- The last PID-1 instruction before the no-child join is one of its two conditional branches.
The branch keeps the kernel data and PID 1 stays selected at the join. -/
theorem noChild_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x403a61) :
    ∃ pre e idle v i, h = pre ++ e :: idle ∧ Invariant installed pre e.before v ∧ e.decision = .run i ∧
      Control.selected e.before ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      e.after.external = e.before.external ∧ e.after.RIP = 0x403a61 ∧ (∀ x ∈ idle, idleAt x 0x403a61) ∧
      (e.before.RIP = 0x40379f ∨ e.before.RIP = 0x4037ad) := by
  obtain ⟨pre,e,idle,v,i,split,before,run,on,step,arrived,quiet,origin⟩ :=
    lastBranch (target := 0x403a61) inv src.extra.transfers src.prefixMachine (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have m := before.endpoint.refined.machine
  have sources : e.before.RIP.toNat = 0x403a5f ∨ e.before.RIP.toNat = 0x40379f ∨
      e.before.RIP.toNat = 0x4037ad := by
    rcases origin with adj | listed
    · have prev : previousStart (0x403a61 : BitVec 64).toNat = some 0x403a5f := by decide +kernel
      rw [prev] at adj
      exact .inl (Option.some.inj adj).symm
    · have list : gateDirectSources (0x403a61 : BitVec 64).toNat = [0x40379f,0x4037ad] := by decide +kernel
      rw [list] at listed
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      exact .inr listed
  have landed (ext : e.after.external = e.before.external) : e.after.RIP = 0x403a61 := by
    have selA : Control.selected e.after := by simpa only [Control.selected,ext] using on
    exact (parentAt_selected_eq selA arrived).symm
  rcases sources with adj | jne | js
  · have ip : e.before.RIP = 0x403a5f := BitVec.eq_of_toNat_eq (by rw [adj]; rfl)
    let form : JumpForm := .jmp8 0xb6
    obtain ⟨_,ext,_,toPC⟩ := jumpForm_step_exact form m on (by rw [ip]; decide) (by rw [ip]; decide)
      (by rw [ip]; decide +kernel) step
    have dest := landed ext
    change e.after.RIP = form.target e.before.RIP at toPC
    rw [ip,dest] at toPC
    exact absurd toPC (by decide)
  · have ip : e.before.RIP = 0x40379f := BitVec.eq_of_toNat_eq (by rw [jne]; rfl)
    obtain ⟨_,ext,_,_⟩ := jumpForm_step_exact (.jcc32 5 0x2bc) m on (by rw [ip]; decide) (by rw [ip]; decide)
      (by rw [ip]; decide +kernel) step
    exact ⟨pre,e,idle,v,i,split,before,run,on,step,ext,landed ext,quiet,.inl ip⟩
  · have ip : e.before.RIP = 0x4037ad := BitVec.eq_of_toNat_eq (by rw [js]; rfl)
    obtain ⟨_,ext,_,_⟩ := jumpForm_step_exact (.jcc32 8 0x2ae) m on (by rw [ip]; decide) (by rw [ip]; decide)
      (by rw [ip]; decide +kernel) step
    exact ⟨pre,e,idle,v,i,split,before,run,on,step,ext,landed ext,quiet,.inr ip⟩

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild

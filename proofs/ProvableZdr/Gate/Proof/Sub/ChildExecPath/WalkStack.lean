import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkBody
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkChild

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

def setupSp (pc : Nat) : BitVec 64 := if pc < 0x401000 then 0x4479c8 else 0x4479d0

def setupReturns : List Nat :=
  [0x4037aa,0x40446c,0x40448f,0x4044b2,0x4044d2,0x4044f2,0x404525,0x404558,
    0x40458b,0x4045c0,0x4045f5,0x4046b3]

/-- A RET cannot enter the middle of the CONFIG loads. At every wrapper
the concrete word on the child's stack is a measured caller continuation. -/
def StackRows (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r → r.ctx.get .rsp = setupSp r.pc ∧
    (r.pc < 0x401000 → ∃ ret ∈ setupReturns, taskBytes s tid 0x4479c8 (leBytes 8 ret))

theorem StackRows.born {pre f tid p w} (inv : Invariant installed pre f.before w) (src : SourceFacts pre f.before)
    (birth : Birth pre f tid p) (step : Engine.step P f.before f.decision = .next f.after f.events) :
    StackRows f.after tid := by
  obtain ⟨a,seen⟩ := birth.2.2.1
  obtain ⟨call,pending,num,child,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have facts := src.extra.pendingFork _ _ row phase num
  have pc := facts.2.1
  have stack := pending_fork_stack inv src.machine src.extra.transfers src.prefixMachine call num
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  constructor
  · change (call.entry.complete 0).get .rsp = setupSp call.entry.returnPoint.rip.toNat
    rw [Census.syscallComplete_rsp,pc]
    exact BitVec.toNat_inj.mp stack
  · intro _
    refine ⟨0x4037aa,by decide,?_⟩
    rcases fork_observation_origin seen rfl rfl with ⟨answers,decision,_⟩ | ⟨_,t,en,wait,_,hit,blocked,_⟩
    · rcases f with ⟨s,d,u,es⟩
      change d = .reply answers at decision
      subst d
      have word := facts.2.2.1
      rw [stack] at word
      intro j hj
      exact (KernelFrame.fork_child_bytes inv src step seen birth.2.1 0x4479c8 8 (by decide)
        j (by simpa [leBytes] using hj)).trans (word j hj)
    · cases Option.some.inj (row.symm.trans hit)
      rw [phase] at blocked
      contradiction

theorem StackRows.transport {s u tid} (old : StackRows s tid)
    (resume : ∀ r, taskResume? u tid = some r → taskResume? s tid = some r)
    (read : ∀ r, taskResume? u tid = some r → ∀ j : Fin 8, taskByte u tid (0x4479c8+j.val) = taskByte s tid (0x4479c8+j.val)) :
    StackRows u tid := by
  intro r shown
  obtain ⟨rsp,word⟩ := old r (resume r shown)
  refine ⟨rsp,?_⟩
  intro inside
  obtain ⟨ret,loc,bytes⟩ := word inside
  exact ⟨ret,loc,fun j hj => (read r shown ⟨j,by simpa [leBytes] using hj⟩).trans (bytes j hj)⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

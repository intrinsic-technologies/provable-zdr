import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkStack
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.LiveArchive
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ArgumentFrames
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ArgumentBody
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

/-- The machine facts used at the next setup instruction or saved call. -/
structure PathState (s : KernelState) (tid : Tid) : Prop where
  storage : WalkStorage s tid
  cpu : ChildProcessor s tid
  stack : StackRows s tid
  regs : ResumeRegs s tid
  limits : LimitRegs s tid
  args : ArgRows s tid

namespace PathState

theorem born {pre f tid p w v} (inv : Invariant installed pre f.before w) (src : SourceFacts pre f.before)
    (after_ : Invariant installed (pre ++ [f]) f.after v) (birth : Birth pre f tid p)
    (step : Engine.step P f.before f.decision = .next f.after f.events) (bytes : ChildBytes f.after tid) :
    PathState f.after tid :=
  ⟨.born inv src birth step bytes,.born inv src after_ birth step,.born inv src birth step,
    .born birth src.extra.pendingFork,.born birth src.extra.pendingFork,.born birth src.extra.pendingFork⟩

theorem saved {s tid} (old : PathState s tid) (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 59) :
    SavedPath s tid :=
  saved_of_rows mi other call number old.regs (old.storage.bytes _ (TaskAt.lookup call.toTaskAt))

/-- The stack pointer specifies the callee slot inside the wrappers and
the caller frame throughout the body. -/
theorem stack_at {s tid} (old : PathState s tid) (ref : KernelData.UserExecution s.external tid) :
    stackPtr s = setupSp s.RIP.toNat :=
  (old.stack _ (resume_live ref)).1

theorem body {s u : KernelState} {tid p addr site i es} (found : postBody? addr = some site)
    (old : PathState s tid) (mi : MachineInv s) (row : Holds rules tid p (.setup 3) s)
    (owner : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = addr)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  have base : 0x401000 ≤ addr := by
    unfold postBody? at found
    split at found <;> cases found <;> decide
  have sp : s.regValue .rsp = 0x4479d0 := by
    have start := old.stack_at owner
    rw [pc,setupSp,ite_eq_right (Nat.not_lt.mpr base)] at start
    exact start
  obtain ⟨store,cpu,regs,rsp⟩ := walk_body found old.storage old.cpu old.regs mi row owner pc sp step
  have image := (old.storage.memory owner.task (TaskAt.lookup owner.toTaskAt)).1
  have access := body_access found sp (fun use => (old.regs.live owner).1 (pc ▸ use))
    ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkBody ProvableZdr.Gate.Proof.Sub.ChildExecPath.inside_read) old.storage.memory owner)
  obtain ⟨v,ran,_,rip,effect,write,_⟩ := post_body_step site row owner (user_execution_lookup owner) image i (old.cpu.ready owner i) pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have next := live_frame owner (write.trans (CallSetup.applyWrites_byteStores _ _))
  refine ⟨store,cpu,?_,regs,?_,?_⟩
  · intro r shown
    cases Option.some.inj (next.symm.trans shown)
    have outer : 0x401000 ≤ u.RIP.toNat := by
      rw [rip]
      exact (by decide +kernel : ∀ a ∈ postPcs, 0x401000 ≤ a) _ site.member
    exact ⟨by change u.regValue .rsp = setupSp u.RIP.toNat; rw [setupSp,ite_eq_right (Nat.not_lt.mpr outer),rsp],
      fun inner => (Nat.not_lt.mpr outer inner).elim⟩

  · intro r shown
    cases Option.some.inj (next.symm.trans shown)
    exact (old.limits _ (resume_live owner)).body found i pc sp rip effect

  · intro r shown
    cases Option.some.inj (next.symm.trans shown)
    have frame := write.trans (CallSetup.applyWrites_byteStores _ _)
    have ref : KernelData.UserExecution u.external tid := by
      rw [frame]; exact ⟨⟨owner.present⟩,owner.selected,owner.user,owner.spacePresent⟩
    exact (old.args _ (resume_live owner)).body found i ref store.memory pc sp rip effect write

end PathState
end ProvableZdr.Gate.Proof.Sub.ChildExecPath

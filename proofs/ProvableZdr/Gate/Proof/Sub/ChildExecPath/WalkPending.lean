import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.LimitRegisters
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentProcessor
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Saved

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Extra Extra.ChildTrack

theorem setup_pending_site {s tid p j} (held : Holds rules tid p (.setup j) s)
    {r : Extra.Resume} (saved : taskResume? s tid = some r) (pending : r.pending = true) :
    r.pc = 0x400192 ∨ ∃ w ∈ postWrappers, r.pc = w.sys + 2 ∧ ((r.ctx.get .rax).setWidth 32).toNat = w.nr := by
  rcases held.1.1 r saved with ⟨bad,_⟩ | ⟨_,_,_,pc,_⟩ | ⟨_,region⟩
  · rw [pending] at bad; contradiction
  · exact .inl pc
  · rcases region with ⟨bad,_⟩ | ⟨w,mem,_,_,_,⟨bad,_⟩ | ⟨_,pc,nr⟩⟩
    · rw [pending] at bad; contradiction
    · rw [pending] at bad; contradiction
    · exact .inr ⟨w,mem,pc,nr⟩

/-- A pending setup call belongs to the dup2, credential, prlimit64 or execve wrapper. -/
theorem setup_call_numbers {s tid p j} (mi : MachineInv s) (other : tid ≠ pid1)
    (held : Holds rules tid p (.setup j) s) (gate : childExecutable s tid ≠ some 4)
    (call : KernelData.PendingSyscall s.external tid) :
    (Engine.syscallNumber call.entry.context).toNat ∈ [33,117,119,302,59] := by
  let r : Extra.Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  rcases setup_pending_site held saved rfl with pc | ⟨w,mem,_,nr⟩
  · by_cases isDup : (Engine.syscallNumber call.entry.context).toNat = 33
    · simp [isDup]
    · exact ((return_ne_dup (mi.childCalls.gate.pending tid other call gate) isDup) pc).elim
  · have n : (Engine.syscallNumber call.entry.context).toNat = w.nr := by
      unfold Engine.syscallNumber
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2^32 < 2^64))]
      exact nr
    exact n ▸ (by decide +kernel : ∀ w ∈ postWrappers, w.nr ∈ ([33,117,119,302,59] : List Nat)) _ mem

/-- The only two pre-exec waits are formed in reporter wrappers. A child
still in setup cannot be the actor of a resume decision. -/
theorem setup_no_resume {s u : KernelState} {tid p j answers es} (mi : MachineInv s)
    (held : Holds rules tid p (.setup j) s) (gate : childExecutable s tid ≠ some 4)
    (step : Engine.step P s (.resume tid answers) = .next u es) : False := by
  obtain ⟨_,_,t,e,w,_,_,found,blocked,_⟩ := (KernelFrame.resume mi step).trace
  let r : Extra.Resume := ⟨true,e.returnPoint.rip.toNat,e.context⟩
  have saved : taskResume? s tid = some r := by simp [taskResume?,found,blocked,r]
  have bad : r.pc = 0x4001b6 ∨ r.pc = 0x400170 := by
    rcases held.1.2 gate _ _ _ found blocked with ⟨pc,_⟩ | ⟨pc,_⟩
    · exact .inl (congrArg BitVec.toNat pc)
    · exact .inr (congrArg BitVec.toNat pc)
  rcases setup_pending_site held saved rfl with pc | ⟨wrap,mem,pc,_⟩
  · rw [pc] at bad; rcases bad with h | h <;> contradiction
  · rw [pc] at bad
    exact (by decide +kernel : ∀ w ∈ postWrappers, ¬ (w.sys + 2 = 0x4001b6 ∨ w.sys + 2 = 0x400170)) _ mem bad

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

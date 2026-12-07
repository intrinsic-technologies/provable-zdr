import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkStack
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRun

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs
open Sub.ChildExecPath CallSetup

private def reporterLivePcs := failPcs ++ failWrappers.flatMap (·.pcs)

private theorem live_reporter_pc {s : KernelState} {tid p j}
    (row : Holds rules tid p (.reporter j) s) (owner : KernelData.UserExecution s.external tid) :
    s.RIP.toNat ∈ reporterLivePcs := by
  simp only [reporterLivePcs, List.mem_append, List.mem_flatMap]
  rcases row.1.1.1 _ (resume_live owner) with ⟨_, body⟩ | ⟨w, member, _, _, _, ⟨_, loc⟩ | ⟨bad, _⟩⟩
  · exact .inl body
  · exact .inr ⟨w, member, loc⟩
  · cases bad

private theorem reporter_tables : ∀ pc ∈ reporterLivePcs, pc ≠ 0x404444 ∧
    (∀ k ∈ [DupCall.input, .stdout, .stderr], pc ≠ k.pc.toNat ∧ pc ≠ k.signPc.toNat) ∧
    (postBody? pc).isSome = false ∧ (postCall? (BitVec.ofNat 64 pc)).isSome = false ∧
    pc ≠ 0x4046b6 ∧ ((reporterCall? (BitVec.ofNat 64 pc)).isSome = true → 0x401000 ≤ pc) := by
  decide +kernel

/-- The physical guards for every running reporter row. Only the seven instructions leading
into the descriptor load require the saved base and status word. The marker store and all
three wrapper calls access the child's writable fork stack. -/
theorem reporter_run_facts {s : KernelState} {tid p j}
    (row : Holds rules tid p (.reporter j) s) (owner : KernelData.UserExecution s.external tid)
    (mem : ForkMemory s tid) (setup : VM.SyscallSetup s)
    (stack : stackPtr s = setupSp s.RIP.toNat) (saved : SavedOperands s tid p)
    (status : s.RIP.toNat ∈ statusLoadPredecessors →
      (s.regValue .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd)) :
    PreExecRunFacts s tid p := by
  obtain ⟨flag, dup, body, push, jump, call⟩ := reporter_tables _ (live_reporter_pc row owner)
  have ip : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (by simp)
  rw [ip] at push call
  have outer (pc : 0x401000 ≤ s.RIP.toNat) : stackPtr s = 0x4479d0 := by
    simpa only [setupSp, ite_eq_right (Nat.not_lt.mpr pc)] using stack
  refine ⟨fun _ _ _ => setup, fun _ => saved.dupNumber, saved.serviceNumbers, saved.reporterFd,
    saved.reporterReturn, saved.markerArgs, saved.markerByte, fun eq => (flag (congrArg BitVec.toNat eq)).elim,
    ?_, ?_, ⟨?_, fun hit => by rw [push] at hit; contradiction, fun hit => (jump (congrArg BitVec.toNat hit)).elim⟩,
    ⟨status, ?_, ?_⟩⟩
  · intro k eq
    exact ((dup k (by cases k <;> simp)).1 (congrArg BitVec.toNat eq)).elim
  · intro k eq
    exact ((dup k (by cases k <;> simp)).2 (congrArg BitVec.toNat eq)).elim
  · intro site hit
    rw [hit] at body
    contradiction
  · intro pc
    have sp : s.regValue .rsp = 0x4479d0 := outer (by rw [pc]; decide)
    rw [sp]
    refine ⟨by decide, mem.access owner _ (.inr rfl) ?_⟩
    exact fun j hj => (by decide +kernel : ∀ k : Fin 1, Pid1BssAddress (0x447bb0 + k.val)) ⟨j, hj⟩
  · intro hit
    rw [pushAddr, outer (call hit)]
    refine ⟨by decide, mem.access owner _ (.inr rfl) ?_⟩
    exact fun j hj => (by decide +kernel : ∀ k : Fin 8, Pid1BssAddress (0x4479c8 + k.val)) ⟨j, hj⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack

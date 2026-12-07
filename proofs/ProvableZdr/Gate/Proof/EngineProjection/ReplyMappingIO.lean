import ProvableZdr.Gate.Proof.EngineProjection.ReplyMappingSteps

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame
open Sub.PhaseWindows Sub.PhaseWindows.ChildReadsIO

private structure IoMappings (base k : KernelData) : Prop where
  steps : ParentVmSteps base k
  plain : Space0Plain k

private theorem IoMappings.space {base k u} (old : IoMappings base k)
    (same : u.space? ⟨0⟩ = k.space? ⟨0⟩) : IoMappings base u :=
  ⟨old.steps.space same,old.plain.of_eq same⟩

private instance {base} : ExactWalk.BodyCore (IoMappings base) where
  tables h _ spaces _ _ _ _ _ _ := h.space (by simp only [KernelData.space?,spaces])
  task h _ _ _ _ _ := h.space rfl
  stores h edits := h.space (stores_space0 h.plain edits)
  queue _ _ h := h.space rfl
  fatal {k} pid proc status h _ _ _ := h.space (by
    have stored := Stored.groupExit k pid proc status (k.threadsInOrder pid)
    simp only [KernelData.space?,stored.spaces])

private instance {base} : ExactIO.RegularEdits (IoMappings base) where
  tables h _ spaces _ _ _ _ := h.space (by simp only [KernelData.space?,spaces])
  sync f h := h.space (sync_reads h.plain f).2
  written f pos bytes h := h.space (writeFile_reads h.plain f pos bytes).2

/-- Scalar and vectored I/O retain the parent's earlier mappings through every short copy,
file synchronization and certified stack retry. -/
theorem ioMappingSteps {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (peer : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentVmSteps s.external r.kernel := by
  have start : IoMappings s.external s.external := ⟨.refl,.of_prefix pk⟩
  exact (ExactIO.dispatch_with mi pk start call peer member
    (fun pre valid upper old => ⟨old.steps.grow valid upper,.of_prefix (prefix_at_growth pre valid upper)⟩) ran).steps

end ProvableZdr.Gate.Proof.EngineProjectionCases

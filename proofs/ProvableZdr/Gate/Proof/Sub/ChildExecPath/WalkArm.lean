import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkArmMemory
import ProvableZdr.Gate.Proof.Machine.Extra.ChildArm

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs Census Extra Extra.ChildTrack CallSetup

private theorem arm_ret {s u : KernelState} {tid i es addr} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr)
    (site : addr = 0x400216 ∨ addr = 0x400192) (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  apply wrapper_ret old ref pc _ _ step
  · rcases site with rfl | rfl <;> decide +kernel
  · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
      (addr.toNat-0x400000) 1
    all_goals rcases site with rfl | rfl <;> decide +kernel

private theorem arm_call {s u : KernelState} {tid i es} (old : PathState s tid) (mi : MachineInv s)
    (ref : KernelData.UserExecution s.external tid) (k : DupCall) (pc : s.RIP = k.pc)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  apply call_rel32 old mi ref pc step (dest := 0x400180) (disp := k.disp) _ _ _
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildCall ProvableZdr.Gate.Proof.Extra.ChildTrack.text) k)
  all_goals cases k <;> decide +kernel

private theorem compare_jump {s u : KernelState} {tid i es} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (k : DupCall) (pc : s.RIP = k.jump)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  let disp := ((0x405db1 : BitVec 64) - (k.jump + (6 : BitVec 64))).setWidth 32
  apply jump (.jcc32 4 disp) old ref pc _ _ _ step
  · cases k <;> decide +kernel
  · cases k <;> decide +kernel
  · intro taken; cases taken <;> cases k <;> unfold outerNonload <;> decide +kernel

private theorem sign_jump {s u : KernelState} {tid i es} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (k : DupCall) (pc : s.RIP = k.signPc)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  let disp := ((0x405db1 : BitVec 64) - (k.signPc + (6 : BitVec 64))).setWidth 32
  apply jump (.jcc32 8 disp) old ref pc _ _ _ step
  · cases k <;> decide +kernel
  · cases k <;> decide +kernel
  · intro taken; cases taken <;> cases k <;> unfold outerNonload <;> decide +kernel

/-- Every instruction of the fork return and three dup2 rounds preserves the
pathname state, including the fork flag store and each push of a return address. -/
theorem arm_run {s u : KernelState} {tid p j i es} (old : PathState s tid) (mi : MachineInv s)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (atPc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) (step : Engine.step P s (.run i) = .next u es) :
    PathState u tid := by
  obtain ⟨row,member,site⟩ := atPc
  obtain ⟨op,addr⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildArm
    ProvableZdr.Gate.Proof.Extra.ChildTrack.classified) member
  have pc := BitVec.toNat_inj.mp (addr.trans site).symm
  cases op with
  | forkRet => exact arm_ret old ref pc (.inl rfl) step
  | forkBranch b =>
    cases b with
    | test => exact arm_linear none old ref pc step
    | sign =>
      apply jump (addr := 0x4037ad) (.jcc32 8 0x2ae) old ref pc _ _ _ step
      · decide +kernel
      · decide
      · intro t; cases t <;> unfold outerNonload <;> decide +kernel
    | zero =>
      apply jump (addr := 0x4037b3) (.jcc32 4 0xc8b) old ref pc _ _ _ step
      · decide +kernel
      · decide
      · intro t; cases t <;> unfold outerNonload <;> decide +kernel
  | flag => exact arm_flag old mi ref pc step
  | input => exact arm_load old held ref (.inl pc) step
  | output => exact arm_load old held ref (.inr pc) step
  | mark k => exact arm_linear (some (.mark k)) old ref pc step
  | compare k => exact arm_linear (some (.compare k)) old ref pc step
  | jump k => exact compare_jump old ref k pc step
  | target k => exact arm_linear (some (.target k)) old ref pc step
  | stdoutSource => exact arm_linear (some .stdoutSource) old ref pc step
  | stderrSource => exact arm_linear (some .stderrSource) old ref pc step
  | call k => exact arm_call old mi ref k pc step
  | wrapper d => exact arm_linear (some (.wrapper d)) old ref pc step
  | issue =>
    apply issue old ref _ step
    rw [pc]; decide +kernel
  | ret => exact arm_ret old ref pc (.inr rfl) step
  | testResult k => exact arm_linear (some (.testResult k)) old ref pc step
  | sign k => exact sign_jump old ref k pc step

/-- A run by the selected child at any setup row, from the fork return through execve. -/
theorem child_run {s u : KernelState} {tid p j i es} (old : PathState s tid) (mi : MachineInv s)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,member,atRow,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · exact arm_run old mi held ref ⟨row,member,atRow⟩ step
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    exact post_run old mi held ref region step

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState

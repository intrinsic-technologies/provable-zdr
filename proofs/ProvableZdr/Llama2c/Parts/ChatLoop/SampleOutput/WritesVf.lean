import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
import ProvableZdr.Llama2c.Musl.Fmt.X87Eval

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

open X86 X86Proofs X86Proofs.CFG X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUserProofs Llama2c.Main.BuildTokenizerSampler

private theorem fstpKeeps {p q len} {am : AddrMode} {rs} : OpKeeps (.exec p (X87Guard true
    (ForAllInputs (DataStorePre p (fun s => am.addr s (q + BitVec.ofNat 64 len)) 8)))
    (fstp64Effect q len am) rs) := by
  intro args m v k ev start files
  rw [Musl.Fmt.exec_fstp64_kernel] at ev
  split at ev
  · rename_i h
    cases ev
    rw [Musl.Fmt.fstp64Effect_external, Op.state_external_kernel]
    exact files.store h.2
  · contradiction

local macro_rules
  | `(tactic| check_file_body $b:ident) => `(tactic|
    (unfold $b
     simp only [cutBlock, BodyKeeps, and_true]
     repeat' apply And.intro
     all_goals
       first
       | exact True.intro
       | exact fstpKeeps
       | (apply OpKeeps.noMemory; intro t; rfl)
       | (apply OpKeeps.store; intro t; rfl)
       | check_file_write_cm))

certify_file_blocks vfscanf 288 as writes_vfscanf

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput

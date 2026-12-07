import ProvableZdr.Gate.Proof.Crypto.KeyWatchedCalls
import ProvableZdr.Gate.Proof.Crypto.KeySchedule

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Prelude CryptoBridge
local instance keyRunnerBindings : Bindings := Platform.Profile.bindings 0

/-- All six releases admit the restricted bare-machine runner on the actual call arguments. -/
theorem keyRunnerValid (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm)
    {s r args} {v : EntryView s r} (fp : Footprint v (operation w).2.image)
    (machine : MachineReady r) (valid : (operation w).2.valid r args) :
    (operation w).2.valid (runnerRAM v) args := by
  cases w with
  | secretKey | publicKey | sec1 | ecdh =>
    obtain ⟨xs, old⟩ := valid
    exact ⟨xs, runnerRAM_p256 fp machine old⟩
  | extract =>
    obtain ⟨p, old⟩ := valid
    exact ⟨p, runnerRAM_extract fp old⟩
  | expand =>
    obtain ⟨p, old⟩ := valid
    exact ⟨p, runnerRAM_expand fp old⟩
  | openGcm | sealGcm => exact False.elim (key rfl)

private theorem keyRuns (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm) : Runs (operation w).2 := by
  cases w with
  | secretKey => exact secretKeyFromBytes.1
  | publicKey => exact publicKey.1
  | sec1 => exact sec1Decode.1
  | ecdh => exact ecdh.1
  | extract => exact labeledExtract.1
  | expand => exact labeledExpand.1
  | openGcm | sealGcm => exact False.elim (key rfl)

/-- The cursor keeps the exact number of raw steps still to execute. A nonreturning
machine step consumes one instruction, whether it stays in its block or crosses to another. -/
theorem remainingAfterStep {b n r t f} (path : Path b n r f) (step : X86.Machine.step r = some (.next t))
    (inside : ¬ (t.RIP = b.rip ∧ t.regValue .rsp = b.rsp)) :
    ∃ j, n = j+1 ∧ Path b j t f := by
  change ¬ (t.RIP = b.rip ∧ t.GPR[Syntax.Reg.rsp.fin.val] = b.rsp) at inside
  cases path with
  | last ended => simp [Runner.step, step, inside] at ended
  | next first tail =>
    simp [Runner.step, step, inside] at first
    cases first
    exact ⟨_, rfl, tail⟩

/-- The original and filtered runs have the same entry boundary. Their lengths are
kept separately until a transition has been checked on both bare states. -/
theorem keyRunnerPaths {e ret r fuel f} (w : Wrapper) (args : (operation w).1)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after r)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady r)
    (valid : (operation w).2.valid r args) (fp : Footprint v (operation w).2.image)
    (run : UniqueExecution r fuel f) :
    let b := returnBoundary r
    b.rip.toNat = ret ∧ b.rsp = e.before.regValue .rsp ∧ Path b fuel r f ∧
      ∃ n g, UniqueExecution (runnerRAM v) n g ∧ Path b n (runnerRAM v) g := by
  intro b
  obtain ⟨near, retPC, retSP, orig⟩ := entryPath call v w args machine valid fp run
  obtain ⟨n, g, filtered⟩ := keyRuns w key (runnerRAM v) args (runnerRAM_ready v machine) (keyRunnerValid w key fp machine valid)
  obtain ⟨b', same, suffix⟩ := path_of_unique filtered
  rw [runnerRAM_boundary fp machine (stackOfValid w valid), near] at same
  cases Except.ok.inj same
  exact ⟨retPC, retSP, orig, n, g, filtered, suffix⟩

end ProvableZdr.Gate.Proof.Crypto

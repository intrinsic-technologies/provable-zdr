import ProvableZdr.Gate.Proof.Crypto.KeyRunner
import ProvableZdr.Gate.Proof.Crypto.BodyDeployment
import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorCertificate

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Prelude CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A common cursor for the full RAM, restricted RAM, and the selected process. After
each instruction both raw paths have consumed one step from their own remaining fuel. -/
structure KeyCursor (b : ReturnBoundary) (watch : BitVec 64 → Prop) (f g : RamState)
    (n m : Nat) (r small : RamState) (k : KernelState) : Prop where
  fullPath : Path b n r f
  smallPath : Path b m small g
  fullCPU : Ascon.AtCPU watch r k
  smallCPU : Ascon.AtCPU watch small k
  solo : Solo pid1 k

theorem KeyCursor.peer {b watch f g n m r small k d u es}
    (cur : KeyCursor b watch f g n m r small k)
    (other : ∀ i, d = .run i → k.external.current ≠ some pid1)
    (step : LinuxUser.Engine.step LinuxUser.Machine.Profile.platform k d = .next u es) :
    KeyCursor b watch f g n m r small u := by
  obtain view | no := cur.solo.interleaving (fun _ _ => False) other step
  · exact {cur with
      fullCPU := view.active cur.fullCPU, smallCPU := view.active cur.smallCPU,
      solo := view.solo cur.solo}
  · exact no.elim

/-- Transfer both bare suffixes to a common observed process state with framed kernel tables.
The two CPU observations identify the same first-return test, including the caller's RSP. -/
theorem KeyCursor.advance {b watch f g n m r small k t small' u}
    (cur : KeyCursor b watch f g n m r small k) (bare : X86.Machine.step r = some (.next t))
    (bareSmall : X86.Machine.step small = some (.next small'))
    (fullCPU : Ascon.AtCPU watch t u) (smallCPU : Ascon.AtCPU watch small' u)
    (tables : KernelTables k u)
    (inside : ¬ (t.RIP = b.rip ∧ t.regValue .rsp = b.rsp)) :
    ∃ n' m', n = n'+1 ∧ m = m'+1 ∧ KeyCursor b watch f g n' m' t small' u := by
  have sp : t.regValue .rsp = small'.regValue .rsp :=
    congrArg (fun regs => regs[Syntax.Reg.rsp.fin.val]) (fullCPU.regs.trans smallCPU.regs.symm)
  have away : ¬ (small'.RIP = b.rip ∧ small'.regValue .rsp = b.rsp) := fun h =>
    inside ⟨fullCPU.rip.trans (smallCPU.rip.symm.trans h.1), sp.trans h.2⟩
  obtain ⟨j, fullLen, next⟩ := remainingAfterStep cur.fullPath bare inside
  obtain ⟨l, smallLen, sub⟩ := remainingAfterStep cur.smallPath bareSmall away
  exact ⟨j, l, fullLen, smallLen, next, sub, fullCPU, smallCPU, cur.solo.of_tables tables⟩

/-- Initialize the two suffixes from the measured external CALL. Both executions are
derived from the primitive's validity contract on their respective RAMs. -/
theorem keyCursorAtCall {h e ret cursor r fuel f} (w : Wrapper) (args : (operation w).1)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after r)
    (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before cursor)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady r)
    (valid : (operation w).2.valid r args) (fp : Footprint v (operation w).2.image)
    (run : UniqueExecution r fuel f) :
    ∃ m g, KeyCursor (returnBoundary r) v.watch f g fuel m r (runnerRAM v) e.after := by
  obtain ⟨_, _, original, m, g, _, filtered⟩ := keyRunnerPaths w args key v call machine valid fp run
  have solo := (deploymentAtCall reached endpoint call).solo
  have obs {ram} (view : EntryView e.after ram) : Ascon.AtCPU view.watch ram e.after := by
    refine ⟨view.rip, view.gpr, view.direction, ?_⟩
    simpa [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
      solo.current, view.pid, view.vm] using view.bytes
  exact ⟨m, g, original, filtered, obs v, obs (runnerView v), solo⟩

end ProvableZdr.Gate.Proof.Crypto

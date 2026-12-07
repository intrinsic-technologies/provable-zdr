import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Frame
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Read
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Write
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Socket
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Connect
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Close
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Mmap
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Open
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Nsm

/-! # Boot ledger: the walk through the raw syscall wrappers

A selected PID-1 instruction at a `wrapperRow` position (`callers h` in `markerChains` or
`socketChains`). Each wrapper loads the call number and arguments, issues `SYSCALL` (the issue
puts PID 1 in `.syscall entry`, whose saved context is the `SYSCALL` position in call mode) and
returns to its caller's row with RET. Per-wrapper proofs are in `WrapperWalks/` (`Common`, `Cases`, and one
module per wrapper). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- Step lemma for `bootLedger_step`. -/
theorem walk_wrap {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (target : MachineInv u) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (enterU : enterSite u = none)
    (chain : callers h ∈ markerChains ∨ callers h ∈ socketChains)
    (row : bootRow h s .running (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  rw [bootRow_wrap chain] at row
  have c := chain
  simp only [markerChains, socketChains, List.mem_cons, List.not_mem_nil, or_false] at c
  rcases c with (c | c | c | c | c | c) | (c | c | c | c | c | c | c)
  · exact walk_open inv parts active step c row
  · exact walk_read inv parts active step (.inl c) row
  · exact walk_read inv parts active step (.inr (.inl c)) row
  · exact walk_close inv parts active step (.inl c) row
  · exact walk_mmap inv parts active step c row
  · exact walk_nsm inv parts active step c row
  · exact walk_socket inv parts active step (.inl c) row
  · exact walk_socket inv parts active step (.inr c) row
  · exact walk_connect inv parts active step (.inl c) row
  · exact walk_connect inv parts active step (.inr c) row
  · exact walk_write inv parts active step c row
  · exact walk_read inv parts active step (.inr (.inr c)) row
  · exact walk_close inv parts active step (.inr c) row

end ProvableZdr.Gate.Proof.Boot

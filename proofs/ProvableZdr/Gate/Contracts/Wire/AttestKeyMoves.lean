import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyHistory

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs CryptoBridge

/-- In execution order, the outer save, the two structure copies, the
dispatcher reload and the two byte-string copies into the CBOR request. -/
inductive AttestMove where
  | save | intoRecord | record | reload | nonce | key

def AttestMove.source : AttestMove → Nat
  | .save => 0x447bb8
  | .intoRecord | .key => 0x447ac8
  | .record => 0x447bb0
  | .reload => 0x447b50
  | .nonce => 0x4510c0

def AttestMove.dest : AttestMove → Nat
  | .save | .reload => 0x447ac8
  | .intoRecord => 0x447bd0
  | .record => 0x447b30
  | .nonce => 0x447bd1
  | .key => 0x447bfe

def AttestMove.count : AttestMove → Nat
  | .record => 97
  | .nonce => 32
  | _ => 65

private def entryRow (site : AttestMove) (ax cx r8 : BitVec 64) : Memcpy.Row :=
  ⟨.plain .save,⟨ax,cx,BitVec.ofNat 64 site.count,BitVec.ofNat 64 site.source,
    BitVec.ofNat 64 site.dest,r8⟩,false⟩

private theorem entry_safe (site : AttestMove) (ax cx r8 : BitVec 64) :
    Memcpy.checked 40 (entryRow site ax cx r8) = true := by
  change Memcpy.checked 40 (entryRow site 0 0 0) = true
  cases site <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem entry_origin (site : AttestMove) (ax cx r8 : BitVec 64) (j : Fin site.count) :
    Memcpy.origin 40 (entryRow site ax cx r8) (site.dest+j.val) = site.source+j.val := by
  change Memcpy.origin 40 (entryRow site 0 0 0) (site.dest+j.val) = site.source+j.val
  revert j
  cases site <;> decide +kernel

/-- The measured memcpy returns each byte at its specified destination, from
the exact source index, for all six invocations in the attestation path. -/
theorem attest_move_history {steps s t} (site : AttestMove) (path : DispatcherPath s steps t)
    (solo : Solo pid1 s) (machine : ∀ e ∈ steps, ∃ h, Control.MachineControl h e.before)
    (start : s.RIP = 0x4067f0) (finish : t.RIP = 0x40681e)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x40681e)
    (si : s.regValue .rsi = BitVec.ofNat 64 site.source)
    (di : s.regValue .rdi = BitVec.ofNat 64 site.dest)
    (dx : s.regValue .rdx = BitVec.ofNat 64 site.count)
    (j : Fin site.count) {v : UInt8} (read : Control.gateByte s (site.source+j.val) = some v) :
    Control.gateByte t (site.dest+j.val) = some v := by
  let row := entryRow site (s.regValue .rax) (s.regValue .rcx) (s.regValue .r8)
  have mat : row.Matches s := ⟨start,by simp [row,entryRow,MemcpyRegs.read,si,di,dx],fun h => by cases h⟩
  apply Memcpy.history path solo machine finish first row mat 40 (entry_safe ..) _ v
  rwa [entry_origin]



end ProvableZdr.Gate.Contracts.Wire

import ProvableZdr.Gate.Proof.Sub.PhaseWindows.RetWalk

/-! # The result sites of the code half

The instances of `ResultSite`, one per use of `result_branch_of`. Their fields are checks of the
measured code (`decide +kernel`).

* The three closes after the fork: close wrapper RET 0x400234; CALLs 0x4037d9, 0x4037fd and
  0x403821; `test rax,rax` then `js` to 0x4057d3 (taken iff the result is negative).
* The sleep: sleep wrapper RET 0x40034b; CALL 0x403849; `cmp rax,-4` then `je` back to 0x40383f
  (taken iff the result is -4).
* The fork sign: fork wrapper RET 0x400216; CALL 0x4037a5; `test rax,rax` then `js` to 0x403a61
  (taken iff the result is negative). -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Census.Prov Sub.Kept

private theorem sign_ok (k : Test) (fk : k ≠ .sleep) :
    ∀ v f, k.Flags v f → condHolds (8 : BitVec 4) f = v.msb := by
  intro v f fl
  cases k <;> first | exact absurd rfl fk | exact fl.1

private theorem minus4_ok : ∀ v f, Test.sleep.Flags v f → condHolds (4 : BitVec 4) f = (v == -4) :=
  fun _ _ fl => fl

/-- The close wrapper's RET under the CALL at `call`, with its test `k` and sign branch `b`. -/
def closeSite (call : Nat) (k : Test) (b : Br) (fk : k ≠ .sleep) (cc : b.cc = 8)
    (len : gateCallLength call = some 5) (cont : k.pc.toNat = call + 5) (pc : k.next = b.pc) :
    ResultSite where
  ret := 0x400234
  call := call
  test := k
  cc := b.cc
  target := b.target
  fall := b.fall
  take := fun v => v.msb
  retReached := by decide +kernel
  retKind := by decide +kernel
  retRegs := ⟨(regsAt (0x400234 : BitVec 64).toNat).getD [], by decide +kernel, by decide +kernel⟩
  callLen := len
  cont := cont
  run := pc ▸ br_run b
  take_ok := cc ▸ sign_ok k fk

def close1Site : ResultSite :=
  closeSite 0x4037d9 .close1 .close1 (by decide) rfl (by decide +kernel) rfl rfl
def close2Site : ResultSite :=
  closeSite 0x4037fd .close2 .close2 (by decide) rfl (by decide +kernel) rfl rfl
def close3Site : ResultSite :=
  closeSite 0x403821 .close3 .close3 (by decide) rfl (by decide +kernel) rfl rfl

/-- The sleep wrapper's RET under the CALL at 0x403849, its `cmp rax,-4` and the `je` back. -/
def sleepSite : ResultSite where
  ret := 0x40034b
  call := 0x403849
  test := .sleep
  cc := 4
  target := 0x40383f
  fall := 0x403854
  take := fun v => v == -4
  retReached := by decide +kernel
  retKind := by decide +kernel
  retRegs := ⟨(regsAt (0x40034b : BitVec 64).toNat).getD [], by decide +kernel, by decide +kernel⟩
  callLen := by decide +kernel
  cont := rfl
  run := loop_run
  take_ok := minus4_ok

/-- The fork wrapper's RET under the CALL at 0x4037a5, its test and the sign branch. -/
def forkSite : ResultSite :=
  { ret := 0x400216
    call := 0x4037a5
    test := .fork
    cc := Br.forkSign.cc
    target := Br.forkSign.target
    fall := Br.forkSign.fall
    take := fun v => v.msb
    retReached := by decide +kernel
    retKind := kind_400216
    retRegs := ⟨(regsAt (0x400216 : BitVec 64).toNat).getD [], by decide +kernel, by decide +kernel⟩
    callLen := call_len_4037a5
    cont := rfl
    run := br_run .forkSign
    take_ok := sign_ok .fork (by decide) }

end ProvableZdr.Gate.Proof.Sub.PhaseWindows

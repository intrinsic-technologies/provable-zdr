import ProvableZdr.Gate.CryptoBridge.AesGcm.ScalarStep
import ProvableZdr.Gate.CryptoBridge.AesGcm.GuardRows

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

inductive DirectBranch where
  | jump
  | conditional (cc : BitVec 4)

def DirectBranch.effect {σ : Type} (op : DirectBranch) (pc : BitVec 64) (len : Nat) (off : BitVec 64) :
    X86.State σ → Effect := match op with
  | .jump => fun _ => jmpEffect pc len off
  | .conditional cc => jccEffect pc len cc off

def DirectBranch.guard {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    (op : DirectBranch) (pc : BitVec 64) (len : Nat) (off : BitVec 64) (s : X86.State σ) : Prop :=
  match op with
  | .jump => s.RIP = pc
  | .conditional cc => s.RIP = pc ∧
    (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true → (branchTarget pc len off).toNat < memoryLimit σ)

/-- The four projected checks refer to the same frozen row; the raw-guard
lookup also checks its ordinary step and exact-step evidence. -/
def BranchLink (pc : BitVec 64) (ib : List UInt8) (op : DirectBranch) (len : Nat) (off : BitVec 64) : Prop :=
  ((AesGcmBody.table.lookup pc.toNat).map (·.bytes), rawGuard? pc, processGuard? pc,
    (AesGcmBody.table.lookup pc.toNat).map (·.ramEffect), processEffect? pc) =
  (some ib, some (op.guard pc len off), some (ForAllInputs (op.guard pc len off)),
    some (op.effect pc len off), some (op.effect pc len off))

structure CheckedBranch (pc : BitVec 64) (ib : List UInt8) (op : DirectBranch) (len : Nat) (off : BitVec 64) : Prop where
  linked : BranchLink pc ib op len off
  target : (branchTarget pc len off).toNat < 2^32

/-- Direct branch guards follow from the actual instruction pointer and the
linked target bound. The decision inputs may select any time or fault policy. -/
theorem DirectBranch.pre {pc len off} (op : DirectBranch) {r : RamState} {k : KernelState}
    (ip : r.RIP = pc) (ipK : k.RIP = pc) (target : (branchTarget pc len off).toNat < 2^32) (i : StepInputs) :
    op.guard pc len off r ∧ ForAllInputs (op.guard pc len off) (attemptState k i.bits) := by
  cases op with
  | jump => exact ⟨ip, fun _ _ => ipK⟩
  | conditional cc =>
    refine ⟨⟨ip, fun _ => target⟩, fun _ _ => ⟨ipK, fun _ => ?_⟩⟩
    change _ < 2^47
    omega

def DirectBranch.flags : DirectBranch → List StatusFlag
  | .jump => []
  | .conditional cc => condFlags cc

theorem DirectBranch.projected (op : DirectBranch) (pc : BitVec 64) (len : Nat) (off : BitVec 64)
    {r : RamState} {k : KernelState} {live : StatusFlag → Prop}
    (reads : SameFlags (· ∈ op.flags) r k) (after : SameFlags live r k) (i : StepInputs) :
    ProjectedEffects live r k (op.effect pc len off r) (op.effect pc len off (attemptState k i.bits)) := by
  refine ⟨?_, by cases op <;> rfl, fun f hf => ?_⟩
  · cases op with
    | jump => rfl
    | conditional cc =>
      have branch := condHolds_congr cc (b := StatusFlags.ofRFLAGS k.RFLAGS) reads
      change (if condHolds cc (StatusFlags.ofRFLAGS r.RFLAGS) then _ else _) =
        (if condHolds cc (StatusFlags.ofRFLAGS k.RFLAGS) then _ else _)
      rw [branch]
  · refine ⟨(StatusFlags.ofRFLAGS r.RFLAGS).get f, ?_, ?_⟩
    · cases op <;> rfl
    · cases op <;> exact congrArg some (after f hf).symm

end ProvableZdr.Gate.CryptoBridge.AesGcm

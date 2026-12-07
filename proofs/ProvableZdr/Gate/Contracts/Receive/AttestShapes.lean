import ProvableZdr.Gate.Contracts.CallSetup.WrapperRows

/-! The requested history shape for ATTEST's getrandom draw.

`WrapperContinuation p callPC` is the backward split of a history that ends with PID 1 at the
continuation of a measured direct CALL to the wrapper of `p`, in the shape consumed by
the forward `call_to_reply_ret` / `call_to_return`: the CALL edge, the wrapper body up
to its first SYSCALL issue, the pending interval with no reply, the first (returning) reply, the
idle suffix, the wrapper's RET at `issue + 2`, and idle edges. `AttestDrawReturn` is to be
derived from `WrapperContinuation getrandomPrelude 0x401453`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CallSetup

/-- Requested premise: the wrapper-continuation history decomposition. -/
def WrapperContinuation (p : SyscallPrelude) (callPC : BitVec 64) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = callPC + (5 : BitVec 64) →
    ∃ (pre : List Edge) (cs : KernelState) (ci : StepInputs) (cu : KernelState) (body : List Edge)
      (t : KernelState) (j : StepInputs) (v : KernelState) (issueEvents : List Event) (delay : List Edge)
      (r : KernelState) (answers : List Syscalls.Answer) (z : KernelState) (replyEvents : List Event)
      (rest : List Edge) (ret : Edge) (idle : List Edge),
      h = ((((pre ++ ⟨cs,.run ci,cu,[]⟩ :: body) ++ ⟨t,.run j,v,issueEvents⟩ :: delay) ++
        ⟨r,.reply answers,z,replyEvents⟩ :: rest) ++ ret :: idle) ∧
      cs.RIP = callPC ∧ Ordinary pid1 cs ci cu ∧
      (∀ e ∈ body, parentInstruction e ≠ some p.issue) ∧
      Control.selected t ∧ t.RIP = p.issue ∧
      (∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) ∧
      (∀ e ∈ rest, parentInstruction e = none) ∧
      parentInstruction ret = some (p.issue + (2 : BitVec 64)) ∧
      (∀ e ∈ idle, parentInstruction e = none)

/-- ATTEST's getrandom CALL at 0x401453 and its continuation 0x401458. -/
abbrev GetrandomContinuation : Prop := WrapperContinuation getrandomPrelude 0x401453

end ProvableZdr.Gate.Proof.Receive

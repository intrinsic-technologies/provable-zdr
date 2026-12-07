import ProvableZdr.Gate.Proof.EngineProjection.TransferPacket
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFatal

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop VM

/-- A write completes with a calm caller, installs a pipe wait, or starts group exit on SIGPIPE. -/
inductive WriteResult (tid : Tid) (e : SyscallEntry) : Outcome → KernelData → Prop where
  | caller {out k t} : t.phase = .syscall e → t.signalPending = false → t.rseqNotify = false →
      ReadResult tid t e out k → WriteResult tid e out k
  | fatal {k} : k.current = none → (k.task? tid).any (·.exitWork.isNone) = false → WriteResult tid e .exits k

theorem WriteResult.pipe {file tid t e out k} (h : PipeReadDone file tid t e out k)
    (phase : t.phase = .syscall e) (quiet : t.signalPending = false) (refresh : t.rseqNotify = false) :
    WriteResult tid e out k := by
  apply caller phase quiet refresh
  refine ⟨h.cur,h.files.clean,?_⟩
  cases out <;> exact h.phase

theorem WriteResult.ret {tid t e k} (cur : k.current = some tid) (row : k.currentTask? = some t)
    (phase : t.phase = .syscall e) (quiet : t.signalPending = false) (refresh : t.rseqNotify = false)
    (no : NoKvm k) (v : BitVec 64) (normal : Errno.restartCode? v = none) :
    WriteResult tid e (.returns v) k := .caller phase quiet refresh ⟨cur,no,row,normal⟩

/-- A fatal SIGPIPE skips the return-value release sweep and completes with a staged exit. -/
private theorem finishWrite {s tid e ans} (body : SysM Outcome) (rseq : NoRseq s)
    (packet : match body.run ⟨s.external,ans,[],none,profileCpu⟩ with
      | .error why => Boot.QuietStop why
      | .ok (out,last) => WriteResult tid e out last.kernel) :
    Quiet.SafeResult (match runOutcome s.external ans (withDriverReleaseOnReturn body) profileCpu with
      | .error why => Step.Result.ofStop (.syscall (Engine.syscallNumber e.context).toNat) why
      | .ok r => Engine.completeSyscall P s tid r) := by
  let ctx : Context := ⟨s.external,ans,[],none,profileCpu⟩
  change (match body.run ctx with | .error why => _ | .ok (out,last) => _) at packet
  cases ran : body.run ctx with
  | error why =>
    rw [ran] at packet
    rw [runOutcome_release_error _ _ _ _ ran]
    cases packet <;> first | trivial | rfl
  | ok pair =>
    obtain ⟨out,last⟩ := pair
    rw [ran] at packet
    cases packet with
    | caller phase quiet refresh good =>
      apply finishPacketSafe body rseq phase quiet refresh
      change (match body.run ctx with | .error why => _ | .ok (out,last) => _)
      rw [ran]; exact good
    | fatal off staged =>
      have released : (withDriverReleaseOnReturn body).run ctx = .ok (.exits,last) := by
        unfold withDriverReleaseOnReturn
        rw [StateT.run_bind,ran]; rfl
      unfold runOutcome
      change Quiet.SafeResult (match ((withDriverReleaseOnReturn body).run ctx >>= _) with
        | .error why => Step.Result.ofStop _ why | .ok r => Engine.completeSyscall P s tid r)
      rw [released]
      cases rem : last.answers.isEmpty with
      | false => simp [rem,Bind.bind,Except.bind]; trivial
      | true =>
        simp only [Bind.bind,Except.bind,rem,Bool.not_true,Bool.false_eq_true,ite_false]
        apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe) rseq
        change (_ || last.kernel.current.isSome) = false
        rw [off,staged]; rfl

theorem writePacketSafe {s tid e ans} (body : SysM Outcome) (rseq : NoRseq s)
    (attempt : ∀ (c : Context), KernelFrame.Grows s.external c.kernel → c.failedGrowths ≠ none →
      match body.run c with
      | .error why => ReadStop c.kernel c why
      | .ok (out,last) => WriteResult tid e out last.kernel) :
    Quiet.SafeResult (match runOutcome s.external ans (withDriverReleaseOnReturn (growingStacks body)) profileCpu with
      | .error why => Step.Result.ofStop (.syscall (Engine.syscallNumber e.context).toNat) why
      | .ok r => Engine.completeSyscall P s tid r) := by
  let ctx : Context := ⟨s.external,ans,[],none,profileCpu⟩
  have packet := growingPacket (ctx := ctx) (body := body) (Q := WriteResult tid e) (by
    intro c grown scope
    have classified := attempt c grown scope
    generalize ran : body.run c = result at *
    cases result <;> exact classified)
  apply finishWrite _ rseq
  change (match (growingStacks body).run ctx with | .error why => _ | .ok (out,last) => _)
  generalize ran : (growingStacks body).run ctx = result at *
  cases result <;> exact packet

end ProvableZdr.Gate.Proof.EngineProjectionCases

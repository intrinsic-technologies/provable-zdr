import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageAtExec
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitProjected

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.ChildTrack Sub.ExecIsolation Sub.KfFields.ExecLimits

/-- On a setup walk ending at exec, the five measured prlimit packets and returns
occur in deployment order. The kernel effects of these calls are supplied by ExecLimits. -/
def LimitRowsAtExec (h : List Edge) (s : KernelState) (tid : Tid) : Prop :=
  ∀ {pre f tail p}, h = pre ++ f :: tail → Birth pre f tid p →
    (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid) →
    Walk rules tid p f.after tail (.setup 3) s → SiteRows tid (tail.filter (isSetter tid)) siteValues

/-- The first successful exec in the projection commits the deployment once its
credential and prlimit call sites have been identified on the recorded child path. -/
theorem committedImage_at_projection {tr : Trace} {q : Spec.Gate.Attempt} {idx : Nat}
    {run : ChildRun} {joint} {e : Edge} {w last v b} {r : Syscalls.Result} {l : Loader.Launch}
    {body sys user : List UInt8}
    (whole : Invariant installed tr.edges last v)
    (origin : Extra.EngineReplay.Origin tr.edges last b)
    (index : (monAt installed tr.edges).attempts[idx]? = some q)
    (projection : childProjection tr q = some run) (start : run.jointStart = some joint)
    (pos : tr.edges[projectionExecIndex tr q run.tid]? = some e)
    (inv : Invariant installed (tr.edges.take (projectionExecIndex tr q run.tid)) e.before w)
    (hit : executed e run.tid = true) (handler : ExecHandler e run.tid r)
    (deployment : l = Llama2c.deployment b.limits (Llama2c.Deploy.Admitted.root gateElf b.minor body) sys user)
    (creds : ∀ (c : KernelData.PendingSyscall e.before.external run.tid),
      Engine.syscallNumber c.entry.context = 59 → execCredentials c.task.credentials = l.credentials)
    (measured : LimitRowsAtExec (tr.edges.take (projectionExecIndex tr q run.tid)) e.before run.tid) :
    ∃ ch prior t proc, CommittedImage r run.tid l ch prior t proc := by
  obtain ⟨s,d,u,es⟩ := e
  cases d <;> try { contradiction }
  case reply answers =>
    have src := inv.sourceFacts
    obtain ⟨_,_,_,other,_⟩ := pending_at_exec src.machine hit
    obtain ⟨pre,f,tail,p,cut,birth,live,walk⟩ := record_at_exec inv src.machine src.extra.childTrack hit
    let j := projectionExecIndex tr q run.tid
    have initial : Extra.EngineReplay.Origin (tr.edges.take j) s b := by
      refine ⟨origin.1,?_⟩
      have eq := origin.2
      have split : tr.edges = (pre ++ f :: tail) ++ tr.edges.drop j := by
        rw [←cut,List.take_append_drop]
      change sBoot installed gateElf b = some (((tr.edges.take j).head?.map Edge.before).getD s)
      rw [show tr.edges.take j = pre ++ f :: tail from cut]
      rw [split] at eq
      cases pre <;> simpa using eq
    refine committedImage_of_read inv src.machine other handler deployment creds ?_
    intro read raw ip sp kernel holds fresh
    exact (at_projection whole.endpoint.monitor (fun k lt => Launch.send82Quiet_of_invariant whole k (Nat.le_of_lt lt))
      index projection start pos inv src.machine src.prefixMachine
      initial cut birth live walk (measured cut birth live walk) (kernel.symm ▸ KernelFrame.Grows.refl)
      holds deployment fresh).1
  all_goals simp [executed,Id.run,pure] at hit

end ProvableZdr.Gate.Proof.Sub.ChildExec

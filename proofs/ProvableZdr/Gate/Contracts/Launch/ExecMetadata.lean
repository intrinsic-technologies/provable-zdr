import ProvableZdr.Gate.Contracts.Launch.ModelMetadata
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls.Files

/-- Compare exactly the three inode lookups used by the deployed engine. -/
def launchMetadataAgrees (a b : KernelData) : Prop :=
  ∀ id : FileId, id = 0 ∨ id = 5 ∨ id = 7 →
    a.fileSystem.metadata.get? id = b.fileSystem.metadata.get? id

/-- The actual PID-1 reply, including the raw arguments and decision answers. Driver
release and completion may still update kernel bookkeeping after the file operation. -/
structure MetadataReply (e : Edge) (nr : Nat) (result : Syscalls.Result) : Prop where
  observed : ∃ c answers, e.call = some c ∧ c.tid = pid1 ∧ c.nr = nr ∧ e.decision = .reply answers ∧
    Syscalls.execute e.before.external (BitVec.ofNat 64 nr) c.args answers (Engine.cpuInfo P) = .ok result
  returned : launchMetadataAgrees e.after.external result.kernel

/-- Classify the three tracked lookups. The inner kernel may have grown a user
stack before `Open.effect` or `Write.effect` runs. -/
inductive LaunchMetadataEdge (e : Edge) : Prop
  | unchanged (same : launchMetadataAgrees e.after.external e.before.external)
  | opened (k : KernelData) (result : Syscalls.Result) (reply : MetadataReply e 2 result)
      (enter : launchMetadataAgrees k e.before.external)
      (rs : Open.Resources) (req : Open.Request) (choice : Open.Choice k rs req)
      (effect : launchMetadataAgrees result.kernel (Open.effect k rs req choice).kernel)
  | written (k : KernelData) (result : Syscalls.Result) (reply : MetadataReply e 1 result)
      (enter : launchMetadataAgrees k e.before.external)
      (table : FileTable) (ctx : Write.Context k table) (choice : Write.Choice k ctx)
      (effect : launchMetadataAgrees result.kernel (Write.effect k ctx choice).kernel)

/-- Absolute position of the first child exec inside the monitor's deadline-bounded attempt. -/
def projectionExecIndex (tr : Trace) (q : Attempt) (tid : Tid) : Nat :=
  let es := attemptEdges tr q
  let cut := (deadlinePrefix tid es).getD es
  q.beginAt + 1 + (cut.takeWhile (fun e => !executed e tid)).length

/-- Identify the child exec used by a monitored attempt, with the chronological
boot prefix up to and including that exec edge. -/
structure SelectedExec (pre : List Edge) (exec : Edge) (tid : Tid) : Prop where
  trace : ∃ (tr : Trace) (q : Attempt) (run : ChildRun) (i : Nat),
    (monitor installed tr).attempts[i]? = some q ∧ childProjection tr q = some run ∧ run.tid = tid ∧
    run.jointStart = some exec.after ∧ pre = tr.edges.take (projectionExecIndex tr q tid) ∧
    tr.edges[projectionExecIndex tr q tid]? = some exec
  launched : executed exec tid = true

namespace Files

private theorem transfer_model {a b : KernelData} (same : launchMetadataAgrees a b)
    (good : modelFeatures b) : modelFeatures a :=
  fun md found => good md ((same 7 (.inr (.inr rfl))).symm.trans found)

private theorem keep_model {e : Edge} (step : LaunchMetadataEdge e) (known : modelFeatures e.before.external) :
    modelFeatures e.after.external := by
  cases step with
  | unchanged same => exact transfer_model same known
  | opened _ _ reply enter _ _ choice effect =>
    exact transfer_model reply.returned (transfer_model effect (open_model_features (transfer_model enter known) choice))
  | written _ _ reply enter _ ctx choice effect =>
    exact transfer_model reply.returned (transfer_model effect (write_effect_model_features (transfer_model enter known) ctx choice))

theorem model_features_history {h s} (reach : Reached installed h s) (edges : ∀ e ∈ h, LaunchMetadataEdge e) :
    modelFeatures s.external := by
  induction reach with
  | boot _ loaded => exact boot_model_features loaded
  | @snoc prior before d after es _ _ ih =>
    let edge : Edge := ⟨before, d, after, es⟩
    exact keep_model (edges edge (by simp [edge])) (ih fun e mem => edges e (List.mem_append_left _ mem))

end Files
end ProvableZdr.Gate.Proof

import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsImageReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsWalk
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsOperands

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack
open Sub.ChildExecPath Sub.ExecIsolation Sub.SealSite.ChildGate CredentialConfig

/-- A surviving setup task has a saved context. The phase facts come from the
source and its archived prefix at the same edge. -/
private theorem setupResume {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (inside : ¬ Outside s tid) : ∃ r, taskResume? s tid = some r := by
  obtain ⟨t,row,alive⟩ : ∃ t, s.external.task? tid = some t ∧ ∀ work, t.phase ≠ .exiting work := by
    apply Classical.byContradiction
    intro missing
    apply inside
    intro t row
    right
    apply Classical.byContradiction
    intro gone
    exact missing ⟨t,row,fun work phase => gone ⟨work,phase⟩⟩
  have phases := Sub.KfFields.TaskPhases.of_source inv src
  simp only [taskResume?,row,Option.bind_eq_bind,Option.bind_some]
  cases ph : t.phase with
  | user => simp [phases.user tid t row ph]
  | trapped trap => exact (phases.untrapped tid t row trap ph).elim
  | exiting work => exact (alive work ph).elim
  | exec => exact (KernelFrame.noExecPhase src.machine row ph).elim
  | _ => simp

private theorem bornOperands {pre f tid p} (facts : SourceFacts pre f.before) (birth : Birth pre f tid p) :
    OperandRows f.after tid := by
  obtain ⟨call,_,nr,t,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have pc := (facts.extra.pendingFork _ _ row phase nr).2.1
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  apply OperandRow.inactive
  change call.entry.returnPoint.rip.toNat ∉ _
  rw [pc]; decide +kernel

private structure Trace (tid : Tid) (xs : List Edge) (s : KernelState) : Prop where
  operands : OperandRows s tid
  words : ∀ r, taskResume? s tid = some r → ∀ kind, taskBytes s tid (slot kind).toNat (leBytes 8 65534)
  packets : ∀ e ∈ xs, ∀ kind, ZeroSetter tid kind e → DropSite tid kind e
  ordinary : ∀ e ∈ xs, ∀ a, e.decision = .reply a → OrdinaryCredentialCalls tid e →
    Kernel.KeptAt tid e.before.external e.after.external

private theorem traceAlong {h s w pre f tail tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ n ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take n) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (inside : ¬ Outside s tid)
    (copied : ∀ kind, taskBytes f.after tid (slot kind).toNat (leBytes 8 65534)) :
    Trace tid tail s := by
  obtain ⟨_,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  apply setup_history inv src other forkSpill forkEngine cut birth live walk inside (Trace tid)
    ⟨bornOperands facts birth,fun _ _ => copied,by simp,by simp⟩
  intro xs k n v e before source tracked prior next frame plain held _ ran old
  obtain ⟨r,shown⟩ := setupResume before source prior
  refine ⟨step_args before source other tracked prior next frame held plain old.operands (old.words r shown) ran,?_,?_,?_⟩
  · intro q fresh kind i hi
    have bytes := step_ids before source other tracked prior next ⟨q,fresh⟩ frame held ran
    exact (bytes kind ⟨i,by simpa [leBytes] using hi⟩).trans (old.words r shown kind i hi)
  · intro x mem kind zero
    rcases List.mem_append.mp mem with earlier | last
    · exact old.packets x earlier kind zero
    obtain rfl := List.mem_singleton.mp last
    obtain ⟨a,raw,decision,hit⟩ := zero
    refine ⟨a,raw,decision,hit,?_⟩
    obtain ⟨call,_,nr,args,_⟩ := Contracts.Attempt.call_reply decision hit
    change raw = Engine.syscallArguments call.entry.context at args
    rw [args]
    exact old.operands.pending kind source.machine other held
      (setup_gate source.machine other held.2 shown) call (BitVec.eq_of_toNat_eq nr.symm)
  · intro x mem a dec allowed
    rcases List.mem_append.mp mem with earlier | last
    · exact old.ordinary x earlier a dec allowed
    obtain rfl := List.mem_singleton.mp last
    obtain ⟨s,d,u,es⟩ := x
    change d = .reply a at dec
    subst d
    exact credentialReply_of_calls before source tracked ⟨r,shown⟩ allowed ran

theorem dropSequence {h s w pre f tail tid p} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ n ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take n) = some tid)
    (walk : Walk rules tid p f.after tail (.setup 3) s) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (copied : ∀ kind, taskBytes f.after tid (slot kind).toNat (leBytes 8 65534)) : DropSequence tid tail := by
  have trace := traceAlong inv src other cut birth live walk (OutsideFrame.pending_inside src.machine other call nr) copied
  obtain ⟨early,g,middle,u,late,parts,group,user,ordinary⟩ :=
    (ImageHistory.seen_at_exec inv src forkSpill forkEngine call nr cut birth live walk).drops
  refine ⟨early,g,middle,u,late,parts,trace.packets g (by simp [parts]) _ group,
    trace.packets u (by simp [parts]) _ user,?_⟩
  intro e mem a dec
  apply trace.ordinary e _ a dec (ordinary e mem a dec)
  rw [parts]
  simp only [List.mem_append,List.mem_cons] at mem ⊢
  rcases mem with (m | m) | m <;> simp [m]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds

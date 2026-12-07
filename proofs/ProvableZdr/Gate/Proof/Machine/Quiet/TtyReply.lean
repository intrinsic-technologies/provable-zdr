import ProvableZdr.Gate.Proof.Machine.Quiet.TtyControl
import ProvableZdr.Gate.Proof.Machine.Quiet.HandlerDispatch
import ProvableZdr.Gate.Proof.Machine.Quiet.RestoreFp
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Every return path following the syscall body keeps its tty table, including sigreturn. -/
theorem complete_ttys (fatal : FatalTtys) {p : Machine.Platform} {s u : KernelState} {tid r es}
    (step : Engine.completeSyscall p s tid r = .next u es) : u.external.ttys = r.kernel.ttys := by
  unfold Engine.completeSyscall Rseq.guardTransition at step
  dsimp +zetaHave only at step
  split at step <;> try cases step
  cases out : r.outcome with
  | returns val =>
    simp only [out] at step
    split at step
    · first
        | exact absurd step ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
        | (split at step <;> cases step)
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at step
    | some c =>
      simp only [caller] at step
      exact deliver_ttys fatal step
  | executes entry sp =>
    simp only [out] at step
    split at step <;> try cases step
    split at step <;> try cases step
    exact deliver_ttys fatal step
  | restores context addr =>
    simp only [out] at step
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at step
    | some c =>
      simp only [caller] at step
      split at step <;> try cases step
      rename_i restored saved
      have same := congrArg KernelData.ttys (restoreFp_external saved)
      exact (deliver_ttys fatal step).trans same
  | blocked =>
    simp only [out] at step
    split at step
    · cases step; rfl
    · split at step <;> try cases step
      split at step <;> cases step
      rfl
  | exits =>
    simp only [out] at step
    split at step <;> cases step
    rfl

private theorem killed_ttys (fatal : FatalTtys) {s u : KernelState} {pid status es forced out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced = .next u out) :
    u.external.ttys = s.external.ttys := by
  have h := fatal s.external s pid status es forced rfl
  rw [ran] at h
  exact h

/-- Fault-style delivery for a seccomp trap handles a user disposition and nested signals. -/
private theorem seccomp_entry_ttys (fatal : FatalTtys) {p : Machine.Platform} (s : KernelState)
    (tid : Tid) (act : Signal.Action) (info : Signal.Info) {u : KernelState} {out}
    (ran : (match Engine.enterHandler p s tid Signal.SIGSYS act info [] with
      | .next entered events => Engine.deliverSignals p entered tid events
      | r => r) = .next u out) : u.external.ttys = s.external.ttys := by
  cases entered : Engine.enterHandler p s tid Signal.SIGSYS act info [] with
  | next v es =>
    rw [entered] at ran
    exact (deliver_ttys fatal ran).trans (enterHandler_ttys fatal entered)
  | _ => rw [entered] at ran; contradiction

theorem replySyscall_tty (all : CatalogHandlerFrames) (fatal : FatalTtys) {p : Machine.Platform}
    {s u : KernelState} {tid answers es} (call : KernelData.PendingSyscall s.external tid)
    (mem : (Engine.syscallNumber call.entry.context).toNat ∈ gateReplyNumbers)
    (safe : RawNoTtyWrite (Engine.syscallNumber call.entry.context).toNat
      (Engine.syscallArguments call.entry.context) s.external)
    (ran : Engine.replySyscall p s call answers = .next u es) : TtyKept s.external u.external := by
  unfold Engine.replySyscall at ran
  dsimp +zetaHave only at ran
  cases verdict : Engine.seccompVerdict s.external call <;> simp only [verdict] at ran
  case allow =>
    split at ran
    · rename_i stop _
      cases stop <;> contradiction
    · rename_i result executed
      have body := (all.execute executed).tty mem safe
      exact body.trans (.of_ttys (complete_ttys fatal ran))
  case returns =>
    split at ran <;> try cases ran
    split at ran <;> try cases ran
    have same := deliver_ttys fatal ran
    exact .of_ttys same
  case trap =>
    split at ran <;> try cases ran
    split at ran <;> try cases ran
    split at ran
    · exact .of_ttys (killed_ttys fatal ran)
    · let rax := call.entry.context.get .rax
      cases restart : Syscalls.Errno.restartCode? rax <;>
        simp only [rax] at restart <;> simp only [restart] at ran <;>
        (have same := seccomp_entry_ttys fatal _ _ _ _ ran; exact .of_ttys same)
  case killProcess =>
    split at ran <;> try cases ran
    exact .of_ttys (killed_ttys fatal ran)
  case killThread =>
    split at ran <;> cases ran
    have same := beginThread_ttys s.external tid call.task (.killed Signal.SIGSYS false) true
    exact .of_ttys same

/-- A pending reply uses the caller and descriptor named by the edge's write exclusion. -/
theorem rawNoTtyWrite_of_reply {s u : KernelState} {tid answers es}
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (safe : NoTtyWrite ⟨s,.reply answers,u,es⟩) :
    RawNoTtyWrite (Engine.syscallNumber call.entry.context).toNat (Engine.syscallArguments call.entry.context) s.external := by
  let edge : Edge := ⟨s,.reply answers,u,es⟩
  have found : ∃ result, edge.call = some ⟨tid, (Engine.syscallNumber call.entry.context).toNat,
      Engine.syscallArguments call.entry.context, result⟩ := by
    simp [edge, Edge.call, call.selected, pending]
  obtain ⟨result, nr⟩ := found
  intro write f fd tty
  exact safe _ nr write f ((rawFile_eq call.selected _).symm.trans fd) tty

/-- A pending reply's number is the number of the edge's call, which the census covers. -/
theorem census_of_reply {s u : KernelState} {tid answers es}
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (census : CensusCall ⟨s,.reply answers,u,es⟩) :
    (Engine.syscallNumber call.entry.context).toNat ∈ gateReplyNumbers := by
  let edge : Edge := ⟨s,.reply answers,u,es⟩
  have found : ∃ result, edge.call = some ⟨tid, (Engine.syscallNumber call.entry.context).toNat,
      Engine.syscallArguments call.entry.context, result⟩ := by
    simp [edge, Edge.call, call.selected, pending]
  obtain ⟨result, nr⟩ := found
  exact census _ nr

end ProvableZdr.Gate.Proof.Quiet

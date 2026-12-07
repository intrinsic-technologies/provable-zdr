import ProvableZdr.Gate.Proof.Machine.Extra.IoReply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import LinuxUserProofs.VM.KvmRelease

/-! From a catalog handler's run to the reply's `Syscalls.execute` result. With no KVM object
after the handler, the return-path driver sweep (`withDriverReleaseOnReturn`) changes nothing,
so the result kernel is the handler's own. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A successful reply is the handler's run when the handler leaves no KVM object. -/
theorem execute_handler {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (clean : ∀ {last out}, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      VM.NoKvm last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    ∃ last, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (result.outcome, last) ∧
      result.kernel = last.kernel := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
    have noKvm := clean bodyRan
    dsimp only at rest
    split at rest
    · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
      obtain ⟨same, _⟩ := run_getCurrentTask got
      subst same
      obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
      have still : (Driver.releaseUnheld caller.space).run c1 = .ok ((), c1) :=
        VM.releaseUnheld_run_of_allKvmReferenced caller.space c1 noKvm.allKvmReferenced
      rw [still] at sweep
      cases sweep
      cases tail
      exact ⟨_, bodyRan, rfl⟩
    · cases rest
      exact ⟨ctx, bodyRan, rfl⟩


/-- The apartness needed for raw calls at a single induction state. -/
def IoConnectApartAt (s : KernelState) : Prop :=
  ∀ {tid} (call : KernelData.PendingSyscall s.external tid),
    s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) →
    ∀ id t e f x sid, s.external.task? id = some t → t.phase = .blocked e (.socket (.vsock (.connect f))) →
      s.external.openFiles.openFiles.get? f = some x → x.target = .socket sid →
      ∀ g, Quiet.rawFile? s.external (Engine.syscallArguments call.entry.context) = some g →
        g.target ≠ .socket sid

/-- A connect wait's socket is not the call's, so the handler leaves its reset rule. -/
theorem io_resets {h s k raw} (stop : KernelStop h s)
    (descs : IoDescriptions s.external k) (socks : IoSockets raw s.external k)
    (apart : ∀ id t e f x sid, s.external.task? id = some t →
      t.phase = .blocked e (.socket (.vsock (.connect f))) →
      s.external.openFiles.openFiles.get? f = some x → x.target = .socket sid →
      ∀ g, Quiet.rawFile? s.external raw = some g → g.target ≠ .socket sid) :
    ∀ id t e w, s.external.task? id = some t → t.phase = .blocked e w →
      (id = pid1 ∨ childExecutable s id ≠ some 4) → resetError k w := by
  -- `resetError` is `True` on the lean-x86 socket model (see KernelStop).
  intro _ _ _ _ _ _ _
  trivial

/-- A blocked peer's mapped rows read the file system only away from the model inode when PID 1
is the caller, since PID 1 is then not the peer. -/
theorem io_peer_files_at {h s w tid answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (sites : IoSites h s) (fs : IoFileSystem) (pre : PreExecUnmapped7At s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (listed : (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ∀ id (old : Task) e wait sp, s.external.task? id = some old → old.phase = .blocked e wait →
      (id = pid1 ∨ childExecutable s id ≠ some 4) → s.external.space? old.space = some sp →
      ∀ pair ∈ sp.mappings.toList, r.kernel.pastEndMayBeMapped pair.2 = s.external.pastEndMayBeMapped pair.2 := by
  intro id old e wait sp found phase scope space pair mem
  apply pastEnd_of_files
  intro page fp
  apply fs call inv mi sites pending listed ran page.file
  by_cases init : tid = pid1
  · subst init
    right
    have other : id ≠ pid1 := by
      rintro rfl
      obtain ⟨_, lookup, ph⟩ := pendingSyscall_lookup call
      have eq := Option.some.inj (lookup.symm.trans found)
      rw [← eq, ph] at phase
      cases phase
    exact pre id old sp other found (scope.resolve_left other) space pair mem page fp
  · exact .inl init

/-- A returning read, write, open, readv or writev, from the four I/O frames. -/
theorem io_return_reply_from_source {h s u w tid r value answers es} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (sites : IoSites h s) (frames : IoReplyFrames) (fs : IoFileSystem) (pre : PreExecUnmapped7At s) (apart : IoConnectApartAt s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (listed : (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (returned : r.outcome = .returns value)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨rows, socks, descs⟩ := frames call inv mi sites pending listed ran (by simp [returned])
  have seed := io_seed stop descs socks rows.ident (io_resets stop descs socks (apart call pending listed))
  exact io_return_step inv stop mi noStart call returned rows rows.ident rows.host
    (io_peer_files_at inv mi sites fs pre call pending listed ran) seed done_

end ProvableZdr.Gate.Proof.Extra.KernelStop

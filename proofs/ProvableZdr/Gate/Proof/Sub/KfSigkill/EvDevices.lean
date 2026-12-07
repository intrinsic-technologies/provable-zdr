import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvWalk
import ProvableZdr.Gate.Contracts.Reply.IoctlEvents
import ProvableZdr.Gate.Contracts.Sink.Kill
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubWalk

/-! # `ioctl` (16) and PID 1's `kill` (62) keep the events

`ioctl`: the descriptor is the NSM device or a pipe end (`IoctlSite`, `ChildCases.ioctlSite`), as
in the parent's `ioctl_pub`; the NSM request keeps the events (the main proof's `nsmEvents`).
`kill`: `Contracts.Sink.kill_child_effect` keeps the events; the site facts as in `kill_pub`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers
open Contracts.Reply.HandlerEvents

private theorem ioctl_body (args : LinuxUser.Syscalls.Ioctl.Arguments) {ctx last : Context} {out}
    (site : IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (LinuxUser.Syscalls.Ioctl.execute args).run ctx = .ok (out,last)) : last.events = ctx.events := by
  have nsm (a b) : KeepsEvents (Nsm.ioctl a b) :=
    (privconst% ProvableZdr.Gate.Contracts.Reply.IoctlEvents ProvableZdr.Gate.Contracts.Reply.nsmEvents) a b
  have descKeeps (k t n) : KeepsEvents (LinuxUser.Syscalls.Files.descriptorContext? k t n) := by
    repeat' keep_walk
  unfold LinuxUser.Syscalls.Ioctl.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRan, tail⟩ := run_bind_ok tail
  obtain ⟨rfl, found⟩ := run_getFileTable tableRan
  obtain ⟨d, c2, dRan, tail⟩ := run_bind_ok tail
  have ev2 : c2.events = c1.events := descKeeps _ _ _ dRan
  rw [← ev2]
  cases d with
  | none => cases tail; rfl
  | some d =>
    have number := run_descriptorContext dRan
    have kind := site table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at tail
    -- lean-x86: `Ioctl.execute` goes straight to `FileOperations.ioctl`, which checks
    -- `O_PATH` per target.
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at tail
    rcases kind with ⟨node,eq⟩ | ⟨pipe,eq⟩
    · simp only [eq] at tail
      suffices action : KeepsEvents _ from action tail
      repeat' first
        | (unfold DriverFile.ioctl)
        | with_reducible apply nsm
        | keep_walk
    · simp only [eq] at tail
      suffices action : KeepsEvents _ from action tail
      repeat' keep_walk

theorem ioctl_ev {k : KernelData} {raw : RawArguments} {answers cpu r}
    (site : IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) : NoExits r.events := by
  obtain ⟨last, run, events⟩ := Cleanup.OpenEvents.dispatch_outcome_events
    (body := fun a => growingStacks (LinuxUser.Syscalls.Ioctl.execute (.decode a))) rfl ran
  rw [events]
  exact EvSafe.growingAt (fun k => IoctlSite (raw.arg1.setWidth 32).toNat k)
    (fun _ a b c d e h => h.grow a b c d e)
    (fun h r old => (ioctl_body (.decode raw) h r).symm ▸ old) site run NoExits.nil

/-- PID 1's `kill` keeps the events. Site facts from the main proof at the source, as in `kill_pub`. -/
theorem kill_ev {h s w answers r} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    NoExits r.events := by
  let args := Engine.syscallArguments p.entry.context
  obtain ⟨selected,present,phase⟩ := pendingSyscall_lookup p
  obtain ⟨active,sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry present (.inl phase) number
  obtain ⟨_,_,tid,_,_,_,_,lo,hi,idArg,groupAt,family,groupFound,_⟩ := active
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [args, idArg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have repr : 2 * (args.arg1.setWidth 32).toNat < 2^32 := by
    rw [idNat]
    change tid.val < 2^22 at hi
    omega
  have idInt := BitVec.toInt_eq_toNat_of_lt repr
  obtain ⟨parent,lookup,owner,_⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (lookup.symm.trans present)
  obtain ⟨last, body, events⟩ := Cleanup.OpenEvents.dispatch_outcome_events (body := Kill.execute) rfl ran
  obtain ⟨_, _, _, same⟩ := Contracts.Sink.kill_child_effect args
    (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩) selected present owner
    (group := tid.toProcessId) (by simpa only [decoded] using groupAt) groupFound
    (by intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega)
    (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [idInt,idNat]; omega) (by rw [idInt,idNat]; exact_mod_cast hi) body
  rw [events, same]
  exact NoExits.nil

end ProvableZdr.Gate.Proof.KfSigkill

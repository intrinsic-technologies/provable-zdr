import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Installs

/-- Descriptor replacement, socket and pipe allocation, and an architecture-specific caller edit.
The actual decoded close-on-exec flag and both endpoints of each install are retained. -/
inductive DeviceBody (a : RawArguments) : BitVec 64 → KernelData → KernelData → Prop where
  | dup {k u} : (u = k ∨ Replaced k u (LinuxUser.Syscalls.Files.Dup2.Arguments.decode a).oldDescriptor.toNat
      (LinuxUser.Syscalls.Files.Dup2.Arguments.decode a).newDescriptor.toNat false) → DeviceBody a 33 k u
  | socket {k u} : Socketed k u (Socket.Create.Arguments.decode a).closeOnExec → DeviceBody a 41 k u
  | pipe {k u} : Piped k u (a.arg2.setWidth 32 &&& LinuxUser.Syscalls.Files.OpenFlags.O_CLOEXEC != 0) → DeviceBody a 293 k u
  | arch {k u} : Rebased k u → DeviceBody a 158 k u

def Device (nr : BitVec 64) (a : RawArguments) (k u : KernelData) : Prop :=
  ∃ before after_, Grows k before ∧ DeviceBody a nr before after_ ∧ Quiet after_ u

private theorem wrapped {k nr a answers cpu r} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (foot : ∀ {last out}, (handler a).run { kernel := k, answers, cpu } = .ok (out, last) →
      Device nr a k last.kernel ∧ Walk.NoRestore out)
    (ran : Syscalls.execute k nr a answers cpu = .ok r) : Device nr a k r.kernel ∧ Walk.NoRestore r.outcome := by
  refine dispatch_rel which foot ?_ ran
  rintro _ _ ⟨v, w, grows, body, tail⟩ driver
  exact ⟨v, w, grows, body, tail.trans driver⟩

set_option maxHeartbeats 800000 in
theorem devices {k nr a answers cpu r} (member : (nr : BitVec 64).toNat ∈ fieldReplyNumbers)
    (ran : Syscalls.execute k nr a answers cpu = .ok r) : Device nr a k r.kernel ∧ Walk.NoRestore r.outcome := by
  simp only [fieldReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with d | s | arch | p
  · obtain rfl : nr = 33 := BitVec.eq_of_toNat_eq d
    apply wrapped (handler := Handler.returning fun a => LinuxUser.Syscalls.Files.Dup2.execute (.decode a)) rfl _ ran
    intro _ _ accepted
    obtain ⟨v, inner, good⟩ := returning_run accepted
    exact ⟨⟨_, _, .refl, .dup (dup2_run _ inner), .refl _⟩, good⟩
  · obtain rfl : nr = 41 := BitVec.eq_of_toNat_eq s
    apply wrapped (handler := Handler.returning fun a => Socket.Create.execute (.decode a)) rfl _ ran
    intro _ _ accepted
    obtain ⟨v, inner, good⟩ := returning_run accepted
    exact ⟨⟨_, _, .refl, .socket (socket_run _ inner), .refl _⟩, good⟩
  · obtain rfl : nr = 158 := BitVec.eq_of_toNat_eq arch
    apply wrapped (handler := Handler.returning fun a => growingStacks (ArchPrctl.execute (a.arg1.setWidth 32) a.arg2)) rfl _ ran
    intro _ _ accepted
    obtain ⟨v, inner, good⟩ := returning_run accepted
    refine ⟨stack_retries (Q := fun _ g => Device 158 a k g) ?_ inner, good⟩
    exact fun before body => ⟨_, _, before, .arch (arch_run _ _ body), .refl _⟩
  · obtain rfl : nr = 293 := BitVec.eq_of_toNat_eq p
    apply wrapped (handler := Handler.returning fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl _ ran
    intro _ _ accepted
    obtain ⟨v, inner, good⟩ := returning_run accepted
    refine ⟨stack_retries (Q := fun _ g => Device 293 a k g) ?_ inner, good⟩
    exact fun before body => ⟨_, _, before, .pipe (pipe_run _ _ body), .refl _⟩

/-- The only task edit in the device handlers is the architecture caller's saved entry.
All four preserve absence of rseq registrations. -/
theorem Device.unregistered {s : KernelState} {u nr raw}
    (frame : Device nr raw s.external u) (old : NoRseq s) (net : OnlyVsockSockets s.external) :
    NoRseq {s with external := u} := by
  obtain ⟨v, w, growth, body, tail⟩ := frame
  have q := growth.quiet
  have wait : NoRseq {s with external := v} :=
    fun id t row => old id t (by simpa only [KernelData.task?, q.tasks] using row)
  have sockets : OnlyVsockSockets v := growth.induct_state net (by
    intro k id st n region hit safe
    unfold StackGrowth.grow
    split <;> exact safe)
  have atBody : NoRseq {s with external := w} := by
    have tables (same : w.tasks = v.tasks) : NoRseq {s with external := w} :=
      fun id t row => wait id t (by simpa only [KernelData.task?, same] using row)
    cases body with
    | dup edits =>
      rcases edits with rfl | ⟨table, caller, d, _, _, _, placed | ⟨fd, es, released⟩⟩
      · exact wait
      · apply tables; rw [placed]; rfl
      · exact tables (Quiet.releaseChecked (by exact fun id sock h => sockets id sock h) released).tasks
    | socket edits =>
      rcases edits with steady | ⟨mid, caller, fd, file, allocated, steady, _, placed⟩
      · exact tables steady.tasks
      · apply tables; rw [placed]; exact steady.tasks
    | pipe edits =>
      rcases edits with quiet | ⟨mid, caller, fd1, fd2, f1, f2, pipes, quiet, _, placed⟩
      · exact tables quiet.tasks
      · apply tables; rw [placed]; exact quiet.tasks
    | arch edits =>
      rcases edits with handled | ⟨tid, t, entry, _, was, rfl⟩
      · exact wait.of_replied handled.replied
      · intro id b lookup
        change (v.setTask tid _).task? id = some b at lookup
        rw [task?_setTask] at lookup
        split at lookup
        · cases lookup; exact wait tid t was
        · exact wait id b lookup
  exact fun id t row => atBody id t (by simpa only [KernelData.task?, tail.tasks] using row)

end ProvableZdr.Gate.Proof.KernelFrame

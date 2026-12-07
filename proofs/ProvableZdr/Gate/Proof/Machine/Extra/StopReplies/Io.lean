import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.IoRead
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.IoStaged
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.IoWrite
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WritevCase

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open IoFrames

private theorem raw_exit {k nr raw ans cpu r handler} (which : catalog.lookup nr = some handler)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) (exits : r.outcome = .exits) :
    ∃ last, (handler raw).run {kernel := k, answers := ans, cpu := cpu} = .ok (.exits,last) ∧ r.kernel = last.kernel := by
  obtain ⟨last,body⟩ := catalog_body_run which ran
  rw [exits] at body
  have wrapped : (withDriverReleaseOnReturn (handler raw)).run {kernel := k, answers := ans, cpu := cpu} = .ok (.exits,last) := by
    unfold withDriverReleaseOnReturn
    rw [StateT.run_bind,body]
    rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨ctx,ok,eq⟩ := Walk.runOutcome_ok ran
  rw [wrapped,exits] at ok
  cases ok
  exact ⟨last,body,eq⟩

theorem step {h s u tid answers es r} (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (listed : (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (noReturn : ∀ v, r.outcome ≠ .returns v) (noBlock : r.outcome ≠ .blocked)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨exits,choice⟩ := writes mi call listed ran noReturn noBlock done_
  obtain ⟨eq,_,idle⟩ := completeSyscall_exits exits done_
  rw [eq] at idle
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  let raw := Engine.syscallArguments call.entry.context
  have reduce {nr : BitVec 64} {body : RawArguments → SysM Outcome}
      (which : catalog.lookup nr = some (fun a => growingStacks (body a)))
      (exec : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r)
      (prove : ∀ {c last : Context}, KernelFrame.Grows s.external c.kernel →
        Files.DeliveryReady c.kernel → usableFiles c.kernel → OnlyVsockSockets c.kernel →
        c.kernel.current = some tid → last.kernel.current = none →
        (body raw).run c = .ok (.exits,last) → Staged c.kernel last.kernel) :
      ∃ g, KernelFrame.Grows s.external g ∧ Staged g r.kernel := by
    obtain ⟨last,completed,post⟩ := raw_exit which exec exits
    rw [post] at idle ⊢
    apply KernelFrame.stack_retries
      (Q := fun o k => o = .exits → k.current = none → ∃ g, KernelFrame.Grows s.external g ∧ Staged g k)
      _ completed rfl idle
    intro c next o growth ok outcome none
    subst o
    have q := growth.quiet
    have unchanged := CopyGrowth.kernel_after_growth growth
    have vs : OnlyVsockSockets c.kernel := by rw [unchanged]; exact mi.sockets
    have files : usableFiles c.kernel := by rw [unchanged]; exact stop.files
    exact ⟨c.kernel,growth,prove growth ((Handled.of_quiet q).ready ready) files vs
      (q.current.trans call.selected) none ok⟩
  have shape : ∃ g, KernelFrame.Grows s.external g ∧ Staged g r.kernel := by
    rcases choice with nr | nr
    · apply reduce (body := fun a => Files.Write.execute (.decode a)) (nr := 1) rfl (nr ▸ ran)
      intro c last growth ready usable vs sel idle body
      have fd := growth.induct_state (A := Transfers.CallerTargets) (KernelFrame.callerTargets mi call)
        (fun _ i a n m _ t => t.grow i a n m.permissions m.kind)
      exact write_body _ fd ready usable vs sel idle body
    · obtain ⟨child,engine⟩ := engine_of_writev mi call (by rw [nr]; rfl)
      have fds := engine_pipe_fd mi child engine call (.inr (by rw [nr]; rfl))
      apply reduce (body := fun a => Files.Writev.execute (.decode a)) (nr := 20) rfl (nr ▸ ran)
      intro c last growth ready usable vs sel idle body
      have fd := growth.induct_state (A := PipeFd _) fds (fun _ i a n m _ t => t.grow i a n m.permissions m.kind)
      have shape := writev_pipe_body_with
        (fun k o u => o = .exits → Files.DeliveryReady k → usableFiles k → Staged k u)
        (fun _ _ => nofun) (fun f opened id addr count c next out run outEq => by
          subst out
          exact fun ready usable => vector f opened id addr count ready usable run)
        (.decode raw) fd body
      exact shape rfl ready usable
  obtain ⟨g,growth,pid,proc,status,staged⟩ := shape
  exact after_growth stop noStart growth exits staged done_

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit

import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryMemory
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryReply
import ProvableZdr.Gate.Proof.Machine.ProcessConnect
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.ForkRows

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

private theorem initial_block (wait : Wait) : Files.WriteActions.KernelKeeps DefaultChildSignal (block wait) := by
  intro ctx last out h ran
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact h.of_processes rfl

private theorem wait_body (raw : RawArguments) : Files.WriteActions.KernelKeeps DefaultChildSignal (Wait4.execute raw) := by
  have scan (target : WaitTarget) (nohang : Bool) : Files.WriteActions.KernelKeeps DefaultChildSignal
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target raw.arg2 raw.arg4 nohang) := by
    intro ctx last out old ran
    cases Procs.WaitCall.scan ran with
    | unchanged _ same => exact same ▸ old
    | parked body => exact initial_block _ old body
    | reaped v caller id g total _ _ _ _ mem =>
      have sig := (old.reap id).update caller.process (fun p => {p with reapedUsage := p.reapedUsage.add total}) (fun _ => rfl)
      exact sig.of_processes ((fun {k u : KernelData} (m : Procs.MemoryFrame k u) =>
        show u.processes = k.processes by cases m; rfl) mem)
  change Execs.Outcomes DefaultChildSignal (fun _ k => DefaultChildSignal k) (Wait4.execute raw)
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible apply scan
    | with_reducible apply Execs.Outcomes.ret (fun _ h => h)
    | with_reducible apply Execs.Outcomes.stop_bind
    | with_reducible apply Execs.Outcomes.stop
    | split
  all_goals intro c l out old act; first | exact scan _ _ old act | cases act; exact old

private theorem sig_growing {α : Type} {op : SysM α}
    (body : Files.WriteActions.KernelKeeps DefaultChildSignal op) :
    Files.WriteActions.KernelKeeps DefaultChildSignal (growingStacks op) := by
  intro ctx last v old ran
  apply stack_retries (Q := fun _ k => DefaultChildSignal k) _ ran
  intro start last val growth step
  exact body (old.of_processes growth.quiet.processes) step

private theorem parent_calls {s : KernelState} {tid a r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [42,61,230])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) : Rows s.external r.kernel := by
  have parent : tid = pid1 := by
    apply Classical.byContradiction
    intro other
    have listed := mi.childCalls.pending_number other call
    exact (by decide : ∀ n ∈ [42,61,230], n ∉ childGateNumbers ++ Llama2c.allowedNumbers) _ member listed
  subst tid
  have finish {op} {nr : BitVec 64} (site : catalog.lookup nr = some op)
      (act : ∀ {ctx last out}, OnlyVsockSockets ctx.kernel → DefaultChildSignal ctx.kernel →
        (op (Engine.syscallArguments call.entry.context)).run ctx = .ok (out,last) → DefaultChildSignal last.kernel)
      (dispatch : Syscalls.execute s.external nr (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) :
      Rows s.external r.kernel := by
    apply Rows.dispatch site _ dispatch
    intro last out body
    exact ⟨fun off => (off call.selected).elim,fun h => act mi.sockets h body⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 42 from BitVec.eq_of_toNat_eq n] at ran
    apply finish (op := fun raw => growingStacks (Socket.Connect.execute (.decode raw))) rfl _ ran
    intro c last out sock old run
    apply stack_retries (Q := fun _ k => DefaultChildSignal k) _ run
    intro mid last val growth body
    have socks : OnlyVsockSockets mid.kernel := fun id v found => sock id v
      (by have tables : mid.kernel.sockets = c.kernel.sockets :=
            growth.induct_state (A := fun k => k.sockets = c.kernel.sockets) rfl
              (by intro k id a n m _ h; unfold StackGrowth.grow; split <;> exact h)
          simpa only [KernelData.socket?,tables] using found)
    exact Procs.ConnectCall.body_preserves (S := DefaultChildSignal) (Q := fun _ k => DefaultChildSignal k)
      (fun _ {_} h => h) (fun _ _ _ _ _ h act => by cases act; exact h.of_processes rfl)
      (fun f => initial_block (.socket (.vsock (.connect f)))) _ ⟨old.of_processes growth.quiet.processes,socks⟩ body
  · rw [show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq n] at ran
    exact finish (op := fun raw => growingStacks (Wait4.execute raw)) rfl
      (fun _ h act => sig_growing (wait_body _) h act) ran
  · rw [show Engine.syscallNumber call.entry.context = 230 from BitVec.eq_of_toNat_eq n] at ran
    apply finish (op := fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) rfl _ ran
    intro c last out _ old run
    apply sig_growing _ old run
    apply Procs.sleep_outcomes (S := DefaultChildSignal) (T := fun _ k => DefaultChildSignal k) _ (fun _ _ h => h)
    · intro ctx dst v h act
      obtain ⟨_,_,_,_,eq⟩ := run_modifyCurrentTask act
      exact eq ▸ h.of_processes rfl
    · intro clock ctx dst v h act
      obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel act
      exact eq ▸ h.of_processes rfl
    · exact fun timer => initial_block (.sleep timer)

theorem devices {s : KernelState} {tid a r} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [41,42,57,61,230,293])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) : Rows s.external r.kernel := by
  by_cases parent : (Engine.syscallNumber call.entry.context).toNat ∈ [42,61,230]
  · exact parent_calls mi call parent ran
  have remaining := (show ∀ n ∈ [41,42,57,61,230,293], n ∉ [42,61,230] → n = 41 ∨ n = 57 ∨ n = 293 by decide) _ member parent
  rcases remaining with n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq n] at ran
    exact Rows.returning (f := fun raw => Socket.Create.execute (.decode raw)) rfl
      (Installs.socket_preserves _ (fun _ _ _ h => h.tables) (fun _ _ _ _ _ _ _ h => h.tables) _) ran
  · have frame := (ForkRows.pending mi call (BitVec.eq_of_toNat_eq n) ran).1
    exact ⟨fun _ => frame.pid1_map Task.phase (fun _ => rfl),
      fun h p hit => h p (frame.initGroup ▸ hit)⟩
  · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq n] at ran
    apply Rows.returning (f := fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl _ ran
    apply Rows.growing
    refine Procs.pipe_body_preserves (S := Rows s.external) (owns := fun _ => True) _ _ (fun _ _ => trivial) ?_ ?_ ?_
    · intro ptr bytes full ctx dst val h act
      exact h.memory (.write act)
    · rintro table _ fd id status flag c _ _ h ⟨⟩; exact h.tables
    · rintro id c _ _ h ⟨⟩; exact h.tables

end ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler

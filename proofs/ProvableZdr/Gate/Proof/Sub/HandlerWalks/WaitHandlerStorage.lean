import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitCopy
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyRun

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Receive

private abbrev Packet {α : Type} (a : SysM α) :=
  (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket ProvableZdr.Gate.Proof.Extra.KernelStop.packet) a

private theorem packet_bind {α β} {c : Context} {m : SysM α} {f : α → SysM β} {post}
    (packet : Packet m) (more : ∀ v mid, mid.kernel = c.kernel → CopyRun mid (f v) post) :
    CopyRun c (m >>= f) post := by
  apply CopyRun.bind
  unfold CopyRun
  have step := packet c
  cases run : m.run c with
  | error e =>
    rw [run] at step
    rcases step with rfl | rfl <;> intros _ _ _ _ eq <;> cases eq
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [run] at step
    change mid = {c with answers := mid.answers} at step
    have same := congrArg Context.kernel step
    exact more _ _ same

private theorem choose_packet {α} (pidOf : α → ProcessId) (first : α) (others : List α) :
    Packet (selectChild pidOf first others) := by
  unfold selectChild
  repeat' first
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket ProvableZdr.Gate.Proof.Extra.KernelStop.packet_pure)
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket ProvableZdr.Gate.Proof.Extra.KernelStop.packet_invalid)
    | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket ProvableZdr.Gate.Proof.Extra.KernelStop.packet_answer)
    | with_reducible refine (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket ProvableZdr.Gate.Proof.Extra.KernelStop.packet_bind) ?_ (fun _ => ?_)
    | split

private theorem reap_ready {k : KernelData} (ready : BssSpaceReady k) {caller : Task} {entry}
    (found : k.task? pid1 = some caller) (pending : caller.phase = .syscall entry)
    (pid parent : ProcessId) (charge : Process → Process) :
    BssSpaceReady ((k.reapProcess pid).modifyProcess parent charge) := by
  obtain ⟨t,row,home⟩ := ready.task
  have space := (congrArg Task.space (Option.some.inj (found.symm.trans row))).trans home
  have keep := (Attempt.reap_frame k pid parent charge).2.2.2 pid1 caller found (by simp [pending])
  exact ⟨ready.cur,⟨caller,keep,space⟩,ready.space⟩

private theorem block_copy {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en) (w : Wait) :
    CopyRun c (block w) (fun _ last => CopyMemory c.kernel last.kernel) := by
  have cur := ready.cur
  simp [CopyRun,block,getSyscallEntry,modifyCurrentTask,getCurrentTask,getCurrent,modifyKernel,setKernel,
    KernelData.currentTask?,cur,found,pending,bind,StateT.bind,StateT.run,pure,StateT.pure,
    get,getThe,MonadStateOf.get,StateT.get,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
    Except.bind,Except.pure]
  exact CopyMemory.same rfl rfl rfl

/-- The exact-PID and stale-PID waits use the same four-byte status frame. Reaping
and charging usage precede the status copy, including when that copy reports EFAULT. -/
theorem wait_native_copy {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en)
    (target : WaitTarget) (addr : BitVec 64) (span : StatusInBss addr) :
    CopyRun c (Wait4.resume target addr 0) (fun _ last => CopyMemory c.kernel last.kernel) := by
  have caller : getCurrentTask.run c = .ok (t,c) := by
    simp [getCurrentTask,KernelData.currentTask?,ready.cur,found,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,
      StateT.get,Except.bind,pure,StateT.pure,Except.pure]
  unfold Wait4.resume
  rw [Attempt.doWait_def]
  apply CopyRun.after_ok caller
  apply CopyRun.after_ok (m := (get : SysM Context)) (show (get : SysM Context).run c = .ok (c,c) from rfl)
  dsimp only
  split
  · repeat' first
      | exact CopyMemory.same rfl rfl rfl
      | exact block_copy ready found pending _
      | split
  · apply packet_bind (choose_packet _ _ _)
    rintro ⟨pid,child,status⟩ c1 same1
    apply packet_bind (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket ProvableZdr.Gate.Proof.Extra.KernelStop.usage_packet)
    intro own c2 same2
    dsimp only
    split
    · intro _ _ _ _ eq; cases eq
    · try dsimp only
      apply CopyRun.after_ok (m := setKernel _) (c := c2) (show (setKernel _).run c2 = .ok ((),{c2 with kernel := _}) from rfl)
      try dsimp only
      split
      · apply packet_bind ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket ProvableZdr.Gate.Proof.Extra.KernelStop.status_packet) _ _)
        intro word c3 same3
        apply CopyRun.bind
        apply CopyRun.of_result
        · exact (wait_status_store word (same3 ▸ reap_ready ready found pending _ _ _) span).1
        · intro b last run
          have copied := (wait_status_store word (same3 ▸ reap_ready ready found pending _ _ _) span).2 b last run
          have before : CopyMemory c.kernel c3.kernel := by
            rw [same3]; exact CopyMemory.same rfl rfl rfl
          cases b <;> exact before.trans copied
      · exact CopyMemory.same rfl rfl rfl

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
